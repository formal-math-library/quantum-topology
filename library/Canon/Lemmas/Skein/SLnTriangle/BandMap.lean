/-
Three bands of heights over one wall.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.SLnTriangle.WebPush
import Canon.Skein.SLn.Stated
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Band maps

A surface with boundary that is embedded in the closed half-plane, its boundary off the two points
`(0, -1)` and `(0, 0)`, has the thickened surface mapped to the thickened half-plane by
`(x, h) ↦ (ι x, arctan h + g x)`: if `g` is `-π`, `0` and `π` over the three intervals of the
boundary line, the ends over the intervals lie in three bands of heights.

## Main definitions

* `Skein.SLnTriangle.IsBandModel o ι`: the embeddings.
* `Skein.SLnTriangle.bandValue`, `Skein.SLnTriangle.bandAngle`: the bands.
* `Skein.SLnTriangle.IsBandHeight ι g`, `Skein.SLnTriangle.bandMap ι g`: the maps.

## Main results

* `Skein.SLnTriangle.IsBandModel.isPushMap`, `Skein.SLnTriangle.IsBandModel.preserves_bandMap`.
* `Skein.SLnTriangle.IsBandModel.isotopic_pushWeb`: two band maps give isotopic webs.
* `Skein.SLnTriangle.IsBandModel.exists_bandHeight_eq`: a band height that is constant near a
  compact set over one interval.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.SLnTriangle

/-- The middle height of the band over the point `(0, t)` of the wall. -/
def bandValue (t : ℝ) : ℝ :=
  if t < -1 then -Real.pi else if t < 0 then 0 else Real.pi

/-- The sum of the angles of a point of the half-plane seen from `(0, 0)` and from `(0, -1)`. -/
def bandAngle (p : EuclideanHalfSpace 2) : ℝ :=
  Complex.arg ⟨p.1 0, p.1 1⟩ + Complex.arg ⟨p.1 0, p.1 1 + 1⟩

/-- The angle of a point on the imaginary axis. -/
theorem arg_of_re_eq_zero {t : ℝ} (ht : t ≠ 0) :
    Complex.arg ⟨0, t⟩ = if t < 0 then -(Real.pi / 2) else Real.pi / 2 := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [if_pos h, Complex.arg_eq_neg_pi_div_two_iff]
    exact ⟨rfl, h⟩
  · rw [if_neg h.not_gt, Complex.arg_eq_pi_div_two_iff]
    exact ⟨rfl, h⟩

/-- Over the wall the angle is the band. -/
theorem bandAngle_eq {p : EuclideanHalfSpace 2} (h : p.1 0 = 0) (h0 : p.1 1 ≠ 0)
    (h1 : p.1 1 ≠ -1) : bandAngle p = bandValue (p.1 1) := by
  have h1' : p.1 1 + 1 ≠ 0 := fun e => h1 (by linarith)
  rw [bandAngle, h, arg_of_re_eq_zero h0, arg_of_re_eq_zero h1', bandValue]
  rcases lt_or_gt_of_ne h1 with hm | hm
  · rw [if_pos hm, if_pos (by linarith : p.1 1 < 0), if_pos (by linarith : p.1 1 + 1 < 0)]
    ring
  · rw [if_neg hm.not_gt, if_neg (by linarith : ¬p.1 1 + 1 < 0)]
    split_ifs <;> ring

/-- A smooth function on the plane read on the half-plane. -/
theorem contMDiffAt_comp_coe {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanHalfSpace 2}
    (hf : ContDiffAt ℝ ∞ f p.1) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun q : EuclideanHalfSpace 2 => f q.1) p :=
  hf.contMDiffAt.comp p (ModelWithCorners.contMDiff (I := 𝓡∂ 2)).contMDiffAt

/-- The angle is smooth away from the two points. -/
theorem contMDiffAt_bandAngle {p : EuclideanHalfSpace 2}
    (h : p.1 0 = 0 → p.1 1 ≠ 0 ∧ p.1 1 ≠ -1) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ bandAngle p := by
  have key : ∀ c : ℝ, (p.1 0 = 0 → p.1 1 + c ≠ 0) → ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 2) => Complex.arg ⟨y 0, y 1 + c⟩) p.1 := by
    intro c hc
    have hm : (⟨p.1 0, p.1 1 + c⟩ : ℂ) ∈ Complex.slitPlane := by
      rcases (show 0 ≤ p.1 0 from p.2).eq_or_lt with e | e
      · exact Or.inr (hc e.symm)
      · exact Or.inl e
    have hl : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => (⟨y 0, y 1 + c⟩ : ℂ) := by
      have h2 : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i :=
        fun i => contDiff_piLp_apply (p := 2) (i := i)
      exact Complex.equivRealProdCLM.symm.contDiff.comp ((h2 0).prodMk ((h2 1).add contDiff_const))
    have ha : ContDiffAt ℝ ∞ Complex.arg (⟨p.1 0, p.1 1 + c⟩ : ℂ) :=
      (Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hm).restrict_scalars ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => (Complex.log_im z).symm)
    exact ha.comp p.1 hl.contDiffAt
  have h0 := key 0 fun e => by simpa using (h e).1
  simp only [add_zero] at h0
  exact contMDiffAt_comp_coe (h0.add (key 1 fun e e' => (h e).2 (by linarith)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {ι : S → EuclideanHalfSpace 2}

/-- An embedding of a surface into the half-plane with its walls over the three intervals of the
boundary line between `(0, -1)` and `(0, 0)`, one wall over each. -/
structure IsBandModel (o : Manifold.Orientation I S) (ι : S → EuclideanHalfSpace 2) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff I (𝓡∂ 2) ∞ ι
  /-- It preserves orientation. -/
  preserves : o.Preserves halfPlaneOrientation ι
  /-- It is injective. -/
  injective : Injective ι
  /-- The boundary goes to the boundary line and the interior off it. -/
  boundary_iff : ∀ x, x ∈ I.boundary S ↔ (ι x).1 0 = 0
  /-- The two points are missed. -/
  ne_puncture : ∀ x, (ι x).1 0 = 0 → (ι x).1 1 ≠ 0 ∧ (ι x).1 1 ≠ -1
  /-- The boundary points over one interval lie on one wall. -/
  connected : ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
    bandValue ((ι x).1 1) = bandValue ((ι y).1 1) →
      connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y

/-- A height function that is the band on every wall. -/
structure IsBandHeight (I : ModelWithCorners ℝ E H) (ι : S → EuclideanHalfSpace 2) (g : S → ℝ) :
    Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ g
  /-- It is the band on the walls. -/
  eq_bandValue : ∀ x ∈ I.boundary S, g x = bandValue ((ι x).1 1)

/-- The map of the thickened surface. -/
def bandMap (ι : S → EuclideanHalfSpace 2) (g : S → ℝ) (p : S × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (ι p.1, Real.arctan p.2 + g p.1)

/-- The wall of the half-plane. -/
theorem mem_boundary_iff (p : EuclideanHalfSpace 2) :
    p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p.1 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_self_eq, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- Heights in two bands are equal only in one band and at one height. -/
theorem eq_of_arctan_add_bandValue {h h' s t : ℝ}
    (e : Real.arctan h + bandValue s = Real.arctan h' + bandValue t) :
    bandValue s = bandValue t ∧ h = h' := by
  have hp := Real.pi_pos
  have h1 := Real.arctan_lt_pi_div_two h
  have h2 := Real.neg_pi_div_two_lt_arctan h
  have h3 := Real.arctan_lt_pi_div_two h'
  have h4 := Real.neg_pi_div_two_lt_arctan h'
  have : bandValue s = bandValue t := by
    revert e
    unfold bandValue
    split_ifs <;> intro e <;> first | rfl | linarith
  exact ⟨this, Real.arctan_injective (by linarith)⟩

namespace IsBandModel

variable (hι : IsBandModel o ι)

omit [FiniteDimensional ℝ E] in
include hι in
/-- The differential of the embedding is injective. -/
theorem injective_mfderiv (x : S) : Injective (mfderiv I (𝓡∂ 2) ι x) := by
  obtain ⟨A, hA, -⟩ := hι.preserves x
  intro a b hab
  exact A.injective (by rw [hA, hA, hab])

omit [FiniteDimensional ℝ E] in
include hι in
/-- The angle is a band height. -/
theorem isBandHeight_bandAngle : IsBandHeight I ι fun x => bandAngle (ι x) where
  contMDiff x := (contMDiffAt_bandAngle (hι.ne_puncture x)).comp x (hι.contMDiff x)
  eq_bandValue x hx :=
    bandAngle_eq ((hι.boundary_iff x).1 hx) (hι.ne_puncture x ((hι.boundary_iff x).1 hx)).1
      (hι.ne_puncture x ((hι.boundary_iff x).1 hx)).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The map of the thickened surface is smooth. -/
theorem contMDiff_bandMap (hs : ContMDiff I (𝓡∂ 2) ∞ ι) {g : S → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (bandMap ι g) :=
  (hs.comp contMDiff_fst).prodMk
    ((Real.contDiff_arctan.contMDiff.comp contMDiff_snd).add (hg.comp contMDiff_fst))

/-- The map lifting the heights into the bands, before the embedding. -/
def lift (g : S → ℝ) (p : S × ℝ) : S × ℝ := (p.1, Real.arctan p.2 + g p.1)

/-- The differential of a function on the surface, as a map of the model. -/
def slope (g : S → ℝ) (x : S) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) g x

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- The differential of the lift. -/
theorem hasMFDerivAt_lift {g : S → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (p : S × ℝ) :
    HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (lift g) p
      ((ContinuousLinearMap.fst ℝ E ℝ).prod
        ((1 / (1 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ E ℝ +
          (slope (I := I) g p.1).comp (ContinuousLinearMap.fst ℝ E ℝ))) := by
  have ha : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.arctan p.2
      ((1 / (1 + p.2 ^ 2)) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [hasMFDerivAt_iff_hasFDerivAt]
    refine (Real.hasDerivAt_arctan p.2).hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x => ?_
    show x • (1 / (1 + p.2 ^ 2)) = (1 / (1 + p.2 ^ 2)) • x
    simp [mul_comm]
  have h1 : HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => Real.arctan q.2) p
      ((1 / (1 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ E ℝ : E × ℝ →L[ℝ] ℝ) :=
    ha.comp p (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) p)
  have h2 : HasMFDerivAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => g q.1) p
      ((slope (I := I) g p.1).comp (ContinuousLinearMap.fst ℝ E ℝ) : E × ℝ →L[ℝ] ℝ) :=
    ((hg p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) p)
  exact (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) p).prodMk (h1.add h2)

/-- The lift preserves orientation. -/
theorem preserves_lift {g : S → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    (thickenedOrientation o).Preserves (thickenedOrientation o) (lift g) := by
  intro p
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos 
    (o := thickenedOrientation o) rfl rfl (hasMFDerivAt_lift hg p).mfderiv ?_
  have hdec : (((ContinuousLinearMap.fst ℝ E ℝ).prod
      ((1 / (1 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ E ℝ +
        (slope (I := I) g p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) :
          E × ℝ →L[ℝ] E × ℝ) : E × ℝ →ₗ[ℝ] E × ℝ) =
      LinearMap.transvection
        (((slope (I := I) g p.1) : E →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ E ℝ) (0, 1) ∘ₗ
      LinearMap.prodMap LinearMap.id ((1 / (1 + p.2 ^ 2)) • LinearMap.id) := by
    refine LinearMap.ext fun q => ?_
    ext <;> simp [LinearMap.transvection]
  rw [hdec, LinearMap.det_comp, LinearMap.transvection.det, LinearMap.det_prodMap,
    LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  simp
  positivity

include hι in
/-- **A band map preserves orientation.** -/
theorem preserves_bandMap {g : S → ℝ} (hg : IsBandHeight I ι g) :
    (thickenedOrientation o).Preserves (thickenedOrientation halfPlaneOrientation)
      (bandMap ι g) := fun p =>
  Manifold.Orientation.PreservesAt.comp (f := lift g) (g := Prod.map ι id)
    (preserves_prodMap_id_of_contMDiff hι.contMDiff hι.preserves (lift g p))
    (preserves_lift hg.contMDiff p)
    (((hι.contMDiff _).mdifferentiableAt (by simp)).prodMap' mdifferentiableAt_id)
    (hasMFDerivAt_lift hg.contMDiff p).mdifferentiableAt

include hι in
/-- **A band map carries webs.** -/
theorem isPushMap {g : S → ℝ} (hg : IsBandHeight I ι g) :
    IsPushMap I (𝓡∂ 2) (bandMap ι g) := by
  have hinj : ∀ p, Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (bandMap ι g) p) := fun p => by
    obtain ⟨A, hA, -⟩ := hι.preserves_bandMap hg p
    intro a b hab
    exact A.injective (by rw [hA, hA, hab])
  refine ⟨contMDiff_bandMap hι.contMDiff hg.contMDiff, fun p q h => ?_, hinj,
    fun p => (mem_boundary_iff _).trans (hι.boundary_iff p.1).symm, fun p hp r hr => ?_,
    fun p q hp hq _ h => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain h1 : p.1 = q.1 := hι.injective h1
    refine Prod.ext h1 (Real.arctan_injective ?_)
    simp only [bandMap, h1] at h2
    linarith
  · have hd := ((hι.contMDiff (lift g p).1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (lift g p).2)
    have hc := (hd.comp p (hasMFDerivAt_lift hg.contMDiff p)).mfderiv
    refine ⟨1 / (1 + p.2 ^ 2) * r, by positivity, ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ι id ∘ lift g) p ((0 : E), r) = _
    rw [hc]
    refine Prod.ext (map_zero (mfderiv I (𝓡∂ 2) ι (lift g p).1)) ?_
    rw [mfderiv_id]
    show (1 / (1 + p.2 ^ 2)) • r + slope (I := I) g p.1 (0 : E) = _
    simp
  · simp only [bandMap, hg.eq_bandValue _ hp, hg.eq_bandValue _ hq] at h
    obtain ⟨hb, hh⟩ := eq_of_arctan_add_bandValue h
    exact ⟨hι.connected _ hp _ hq hb, hh⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Convex combinations of band heights. -/
theorem isBandHeight_combination {g g' : S → ℝ} (hg : IsBandHeight I ι g)
    (hg' : IsBandHeight I ι g') (u : ℝ) : IsBandHeight I ι fun x => (1 - u) * g x + u * g' x where
  contMDiff := (contMDiff_const.mul hg.contMDiff).add (contMDiff_const.mul hg'.contMDiff)
  eq_bandValue x hx := by rw [hg.eq_bandValue x hx, hg'.eq_bandValue x hx]; ring

include hι in
/-- **Two band maps give isotopic webs.** -/
theorem isotopic_pushWeb {n : ℕ} {g g' : S → ℝ} (hg : IsBandHeight I ι g)
    (hg' : IsBandHeight I ι g') (W : FramedWeb I S n) :
    ((hι.isPushMap hg).pushWeb W).Isotopic ((hι.isPushMap hg').pushWeb W) := by
  have h := isotopic_pushWeb_of_family
    (Ψ := fun u => bandMap ι fun x => (1 - u) * g x + u * g' x)
    ((hι.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      ((Real.contDiff_arctan.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)).add
        (((contMDiff_const.sub contMDiff_fst).mul (hg.contMDiff.comp
          (contMDiff_fst.comp contMDiff_snd))).add
            (contMDiff_fst.mul (hg'.contMDiff.comp (contMDiff_fst.comp contMDiff_snd))))))
    (fun u _ => hι.isPushMap (isBandHeight_combination hg hg' u)) W
  convert h using 2 <;> simp

omit [FiniteDimensional ℝ E] in
include hι in
/-- **A band height that is constant near a compact set.**  The set `K` meets the boundary line
only over the band of value `c`. -/
theorem exists_bandHeight_eq {K : Set (EuclideanHalfSpace 2)} (hK : IsCompact K) {c : ℝ}
    (hc : ∀ y ∈ K, y.1 0 = 0 → y.1 1 ≠ 0 ∧ y.1 1 ≠ -1 ∧ bandValue (y.1 1) = c) :
    ∃ g, IsBandHeight I ι g ∧ ∀ x, ι x ∈ K → ∀ᶠ z in 𝓝 x, g z = c := by
  let F : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 = 0} \ {y | y 1 ≠ 0 ∧ y 1 ≠ -1 ∧ bandValue (y 1) = c}
  have hF : IsClosed F := by
    have hband : IsOpen {t : ℝ | t ≠ 0 ∧ t ≠ -1 ∧ bandValue t = c} := by
      rw [isOpen_iff_mem_nhds]
      rintro t ⟨h0, h1, rfl⟩
      have hev : ∀ᶠ s in 𝓝 t, (s < -1 ↔ t < -1) ∧ (s < 0 ↔ t < 0) := by
        have key : ∀ a : ℝ, t ≠ a → ∀ᶠ s in 𝓝 t, (s < a ↔ t < a) := fun a ha => by
          rcases lt_or_gt_of_ne ha with h | h
          · filter_upwards [Iio_mem_nhds h] with s hs using ⟨fun _ => h, fun _ => hs⟩
          · filter_upwards [Ioi_mem_nhds h] with s hs using
              ⟨fun e => absurd e (lt_asymm hs), fun e => absurd e (lt_asymm h)⟩
        exact (key (-1) h1).and (key 0 h0)
      filter_upwards [hev, isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with s hs hs0 hs1
      refine ⟨hs0, hs1, ?_⟩
      simp only [bandValue, hs.1, hs.2]
    exact (isClosed_eq (by fun_prop) continuous_const).sdiff
      (hband.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 1))
  have hd : Disjoint F (Subtype.val '' K) := by
    rw [Set.disjoint_left]
    rintro _ ⟨h0, h1⟩ ⟨y, hy, rfl⟩
    exact h1 (hc y hy h0)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (n := ⊤) hF (hK.image continuous_subtype_val).isClosed hd
  refine ⟨fun x => c + (1 - χ (ι x).1) * (bandAngle (ι x) - c), ⟨?_, fun x hx => ?_⟩,
    fun x hx => ?_⟩
  · exact contMDiff_const.add ((contMDiff_const.sub ((ContMDiffMap.contMDiff χ).comp
      ((ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := (∞ : ℕ∞ω))).comp hι.contMDiff))).mul
        (hι.isBandHeight_bandAngle.contMDiff.sub contMDiff_const))
  · have hb : bandAngle (ι x) = _ := hι.isBandHeight_bandAngle.eq_bandValue x hx
    rw [hb]
    by_cases hv : bandValue ((ι x).1 1) = c
    · rw [hv]; ring
    · have : χ (ι x).1 = 0 :=
        hχ0.self_of_nhdsSet _ ⟨(hι.boundary_iff x).1 hx, fun h => hv h.2.2⟩
      rw [this]; ring
  · have h1 : ∀ᶠ y in 𝓝 (ι x).1, χ y = 1 :=
      hχ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem Subtype.val hx))
    filter_upwards [(continuous_subtype_val.comp hι.contMDiff.continuous).continuousAt.eventually
      h1] with z hz
    simp only [Function.comp_apply] at hz
    rw [hz]
    ring

end IsBandModel

end Skein.SLnTriangle
