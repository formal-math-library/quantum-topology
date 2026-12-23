/-
The double of the region where a function is nonnegative, as the square-root cover.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Square-root doubles

Let `0` be a regular value of the smooth function `f` on the manifold `M` without boundary.  The
points `(p, t)` of `M × ℝ` with `t ^ 2 = f p` form a manifold of the dimension of `M`, the double
of the region `f ≥ 0` along `f = 0`: it is compact when the region is, the projection to `M` is a
local diffeomorphism where `t ≠ 0`, and each of its two sheets `0 < t`, `t < 0` is diffeomorphic
to the region `0 < f`.

## Main definitions and results

* `Manifold.RegularZero f`: the hypotheses on `f`.
* `Manifold.RegularZero.Double`: the double, with `proj`, `height` and the manifold structure.
* `Manifold.RegularZero.reflection`: the exchange of the sheets.
* `Manifold.RegularZero.sheet`, `Manifold.RegularZero.upperDiffeomorph`: the sheets.
* `Manifold.RegularZero.isLocalDiffeomorphAt_proj`: the projection off `t = 0`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {f : M → ℝ}

variable (n) in
/-- The function `f` is smooth and `0` is a regular value of it. -/
structure RegularZero (f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
  /-- The differential does not vanish at the zeros. -/
  mvfderiv_ne_zero : ∀ p, f p = 0 → mvfderiv (𝓡 n) f p ≠ 0

/-- The function `(p, t) ↦ t ^ 2 - f p`, as a family with one member. -/
def squareRootFun (f : M → ℝ) : Fin 1 → M × ℝ → ℝ := fun _ q => q.2 ^ 2 - f q.1

namespace RegularZero

variable (h : RegularZero n f)
include h

/-- The differential of `t ^ 2 - f p`. -/
theorem mfderiv_squareRootFun (q : M × ℝ) (v : EuclideanSpace ℝ (Fin n) × ℝ) :
    mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (squareRootFun f 0) q v =
      2 * q.2 * v.2 - mvfderiv (𝓡 n) f q.1 v.1 := by
  have h1 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : M × ℝ => f q.1) q _ :=
    ((h.contMDiff q.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hasMFDerivAt_fst q)
  have h2 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : M × ℝ => q.2 ^ 2) q _ :=
    (hasDerivAt_pow 2 q.2).hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_snd q)
  have h3 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (squareRootFun f 0) q _ := h2.sub h1
  rw [h3.mfderiv]
  change ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * q.2 ^ (2 - 1) : ℝ) v.2 -
    mvfderiv (𝓡 n) f q.1 v.1 = _
  simp
  ring

/-- The double is cut out regularly. -/
theorem isRegularZeroSet :
    IsRegularZeroSet ((𝓡 n).prod 𝓘(ℝ, ℝ)) n (squareRootFun f) where
  contMDiff _ := ((contDiff_fst.pow 2).sub contDiff_snd).contMDiff.comp
    (contMDiff_snd.prodMk_space (h.contMDiff.comp contMDiff_fst))
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := by simp
  surjective := by
    rintro ⟨p, t⟩ hq w
    suffices ∃ v : EuclideanSpace ℝ (Fin n) × ℝ, 2 * t * v.2 - mvfderiv (𝓡 n) f p v.1 = w 0 by
      obtain ⟨v, hv⟩ := this
      refine ⟨v, fun l => ?_⟩
      obtain rfl : l = 0 := Subsingleton.elim _ _
      exact (h.mfderiv_squareRootFun (p, t) v).trans hv
    by_cases ht : t = 0
    · have hp : f p = 0 := by simpa [squareRootFun, zeroSet, ht] using hq 0
      let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mvfderiv (𝓡 n) f p
      obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero
        (show φ ≠ 0 from h.mvfderiv_ne_zero p hp)
      refine ⟨((-w 0 / φ v) • v, 0), ?_⟩
      show _ - φ ((-w 0 / φ v) • v) = _
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
      ring
    · refine ⟨(0, w 0 / (2 * t)), ?_⟩
      show 2 * t * (w 0 / (2 * t)) - (mvfderiv (𝓡 n) f p) 0 = w 0
      rw [map_zero, sub_zero]
      field_simp

/-- The double of the region `f ≥ 0`: the points `(p, t)` with `t ^ 2 = f p`. -/
def Double (_h : RegularZero n f) : Type _ := zeroSet (squareRootFun f)

instance : TopologicalSpace h.Double := inferInstanceAs (TopologicalSpace (zeroSet _))

/-- The point `(p, t)` of the double. -/
def point (p : M) (t : ℝ) (ht : t ^ 2 = f p) : h.Double :=
  ⟨(p, t), fun _ => sub_eq_zero.2 ht⟩

/-- The inclusion of the double in `M × ℝ`. -/
def incl (y : h.Double) : M × ℝ := y.1

/-- The projection of the double to `M`. -/
def proj (y : h.Double) : M := (h.incl y).1

/-- The coordinate `t` on the double. -/
def height (y : h.Double) : ℝ := (h.incl y).2

@[simp] theorem proj_point {p : M} {t : ℝ} (ht : t ^ 2 = f p) : h.proj (h.point p t ht) = p := rfl

@[simp] theorem height_point {p : M} {t : ℝ} (ht : t ^ 2 = f p) : h.height (h.point p t ht) = t := rfl

/-- The defining equation of the double. -/
theorem height_sq (y : h.Double) : h.height y ^ 2 = f (h.proj y) := sub_eq_zero.1 (y.2 0)

/-- A point of the double is determined by its projection and its height. -/
theorem ext_double {y y' : h.Double} (hp : h.proj y = h.proj y')
    (ht : h.height y = h.height y') : y = y' :=
  Subtype.ext (Prod.ext hp ht)

variable [IsManifold (𝓡 n) ∞ M]

instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) h.Double :=
  h.isRegularZeroSet.chartedSpace

instance instIsManifold : IsManifold (𝓡 n) ∞ h.Double := h.isRegularZeroSet.isManifold

/-- The inclusion is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ h.incl :=
  h.isRegularZeroSet.contMDiff_val

/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡 n) (𝓡 n) ∞ h.proj := contMDiff_fst.comp h.contMDiff_incl

/-- The coordinate `t` is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h.height :=
  contMDiff_snd.comp h.contMDiff_incl

/-- A map into the double is smooth where its two components are. -/
theorem contMDiffOn_iff_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {g : P → h.Double} {s : Set P} :
    ContMDiffOn J (𝓡 n) ∞ g s ↔
      ContMDiffOn J (𝓡 n) ∞ (h.proj ∘ g) s ∧ ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (h.height ∘ g) s :=
  ⟨fun hg => ⟨h.contMDiff_proj.comp_contMDiffOn hg, h.contMDiff_height.comp_contMDiffOn hg⟩,
    fun hg => h.isRegularZeroSet.contMDiffOn_of_comp_val (hg.1.prodMk hg.2)⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inclusion is a closed embedding. -/
theorem isClosedEmbedding_incl : Topology.IsClosedEmbedding h.incl :=
  h.isRegularZeroSet.isClosed.isClosedEmbedding_subtypeVal

instance [T2Space M] : T2Space h.Double := h.isClosedEmbedding_incl.isEmbedding.t2Space

omit [IsManifold (𝓡 n) ∞ M] in
/-- The double is compact when the region is. -/
theorem compactSpace (hc : IsCompact {p | 0 ≤ f p}) : CompactSpace h.Double := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn h.contMDiff.continuous.continuousOn
  have hK : IsCompact ({p | 0 ≤ f p} ×ˢ Icc (-Real.sqrt C) (Real.sqrt C)) :=
    hc.prod isCompact_Icc
  refine ⟨(h.isClosedEmbedding_incl.isInducing.isCompact_iff).2 ?_⟩
  rw [image_univ]
  refine hK.of_isClosed_subset h.isClosedEmbedding_incl.isClosed_range ?_
  rintro _ ⟨y, rfl⟩
  have h0 : 0 ≤ f (h.proj y) := h.height_sq y ▸ sq_nonneg _
  have h1 : |h.height y| ≤ Real.sqrt C := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((h.height_sq y).trans_le ((le_abs_self _).trans (hC _ h0)))
  exact ⟨h0, abs_le.1 h1⟩

instance [CompactSpace M] : CompactSpace h.Double :=
  h.compactSpace (isClosed_le continuous_const h.contMDiff.continuous).isCompact

/-- The exchange of the sheets `(p, t) ↦ (p, -t)`. -/
def reflection : h.Double ≃ₘ⟮𝓡 n, 𝓡 n⟯ h.Double where
  toFun y := h.point (h.proj y) (-h.height y) (by rw [neg_sq, h.height_sq])
  invFun y := h.point (h.proj y) (-h.height y) (by rw [neg_sq, h.height_sq])
  left_inv y := h.ext_double rfl (neg_neg _)
  right_inv y := h.ext_double rfl (neg_neg _)
  contMDiff_toFun := contMDiffOn_univ.1
    (h.contMDiffOn_iff_comp.2 ⟨h.contMDiff_proj.contMDiffOn, (contDiff_neg.contMDiff.comp h.contMDiff_height).contMDiffOn⟩)
  contMDiff_invFun := contMDiffOn_univ.1
    (h.contMDiffOn_iff_comp.2 ⟨h.contMDiff_proj.contMDiffOn, (contDiff_neg.contMDiff.comp h.contMDiff_height).contMDiffOn⟩)

@[simp] theorem proj_reflection (y : h.Double) : h.proj (h.reflection y) = h.proj y := rfl

@[simp] theorem height_reflection (y : h.Double) : h.height (h.reflection y) = -h.height y := rfl

/-- The region `0 < f`. -/
def posRegion : TopologicalSpace.Opens M :=
  ⟨{p | 0 < f p}, isOpen_lt continuous_const h.contMDiff.continuous⟩

/-- The sheet `0 < t`. -/
def upperSheet : TopologicalSpace.Opens h.Double :=
  ⟨{y | 0 < h.height y}, isOpen_lt continuous_const h.contMDiff_height.continuous⟩

/-- The sheet `t < 0`. -/
def lowerSheet : TopologicalSpace.Opens h.Double :=
  ⟨{y | h.height y < 0}, isOpen_lt h.contMDiff_height.continuous continuous_const⟩

/-- The section `p ↦ (p, √(f p))` over the region `0 < f`. -/
def sheet (p : h.posRegion) : h.Double :=
  h.point p (Real.sqrt (f p)) (Real.sq_sqrt p.2.le)

/-- The section is smooth. -/
theorem contMDiff_sheet : ContMDiff (𝓡 n) (𝓡 n) ∞ h.sheet := by
  refine contMDiffOn_univ.1 (h.contMDiffOn_iff_comp.2 ⟨contMDiff_subtype_val.contMDiffOn, ?_⟩)
  exact fun p _ => ((Real.contDiffAt_sqrt p.2.ne').contMDiffAt.comp p
    ((h.contMDiff.comp contMDiff_subtype_val) p)).contMDiffWithinAt

omit [IsManifold (𝓡 n) ∞ M] in
/-- A point off `t = 0` lies over the region `0 < f`. -/
theorem proj_mem_posRegion {y : h.Double} (hy : h.height y ≠ 0) : h.proj y ∈ h.posRegion :=
  (lt_of_lt_of_eq (sq_pos_of_ne_zero hy) (h.height_sq y) :)

omit [IsManifold (𝓡 n) ∞ M] in
/-- A point of the upper sheet is the value of the section at its projection. -/
theorem sheet_proj {y : h.Double} (hy : 0 < h.height y) :
    h.sheet ⟨h.proj y, h.proj_mem_posRegion hy.ne'⟩ = y :=
  h.ext_double rfl (by
    show Real.sqrt (f (h.proj y)) = _
    rw [← h.height_sq, Real.sqrt_sq hy.le])

/-- The upper sheet is diffeomorphic to the region `0 < f`. -/
def upperDiffeomorph : h.upperSheet ≃ₘ⟮𝓡 n, 𝓡 n⟯ h.posRegion where
  toFun y := ⟨h.proj y, h.proj_mem_posRegion y.2.ne'⟩
  invFun p := ⟨h.sheet p, Real.sqrt_pos.2 p.2⟩
  left_inv y := Subtype.ext (h.sheet_proj y.2)
  right_inv _ := rfl
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff h.posRegion _).1 (h.contMDiff_proj.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff h.upperSheet _).1 h.contMDiff_sheet

/-- On the upper sheet the projection is injective. -/
theorem injOn_proj_upperSheet : InjOn h.proj h.upperSheet := fun y hy y' hy' he =>
  h.ext_double he ((sq_eq_sq₀ hy.le hy'.le).1 (by rw [h.height_sq, h.height_sq, he]))

/-- The projection maps the upper sheet onto the region `0 < f`. -/
theorem image_proj_upperSheet : h.proj '' h.upperSheet = h.posRegion :=
  subset_antisymm (fun _ ⟨_, hy, he⟩ => he ▸ h.proj_mem_posRegion (ne_of_gt hy))
    fun p hp => ⟨h.sheet ⟨p, hp⟩, Real.sqrt_pos.2 hp, rfl⟩

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_incl (y : h.Double) :
    Injective (mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y) := by
  let d := Classical.choice (h.isRegularZeroSet.nonempty_zeroSetChart y)
  let G : M × ℝ → EuclideanSpace ℝ (Fin n) := fun x => (d.toFlat x).2
  have hy : h.incl y ∈ d.toFlat.source := d.mem_source
  have hG : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) G (h.incl y) :=
    (contDiff_snd.contMDiff.contMDiffAt.comp _ ((d.toFlat.contMDiffOn _ hy).contMDiffAt
      (d.toFlat.open_source.mem_nhds hy))).mdifferentiableAt (by simp)
  have he : mfderiv (𝓡 n) (𝓡 n) (G ∘ h.incl) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have := mfderiv_extChartAt_self (I := 𝓡 n) (x := y)
    exact this
  intro v w hvw
  have h2 : ∀ u, mfderiv (𝓡 n) (𝓡 n) (G ∘ h.incl) y u = u := fun u => by rw [he]; rfl
  rw [← h2 v, ← h2 w, mfderiv_comp y hG (h.contMDiff_incl.mdifferentiableAt (by simp))]
  exact congrArg (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) G (h.incl y)) hvw

/-- Off `t = 0` the differential of the projection is injective. -/
theorem injective_mfderiv_proj {y : h.Double} (hy : h.height y ≠ 0) :
    Injective (mfderiv (𝓡 n) (𝓡 n) h.proj y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => h.injective_mfderiv_incl y ?_
  rw [map_zero]
  obtain ⟨a, b, hab⟩ : ∃ a : EuclideanSpace ℝ (Fin n), ∃ b : ℝ,
      mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y v = (a, b) := ⟨_, _, rfl⟩
  have ha : a = 0 := by
    have h1 : HasMFDerivAt (𝓡 n) (𝓡 n) h.proj y _ := (hasMFDerivAt_fst (h.incl y)).comp y
      (h.contMDiff_incl.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ y).hasMFDerivAt
    rw [h1.mfderiv] at hv
    exact (congrArg Prod.fst hab).symm.trans hv
  subst ha
  have h2 : mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (squareRootFun f 0) (h.incl y)
      (mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y v) = 0 := by
    have hc := mvfderiv_comp y ((h.isRegularZeroSet.contMDiff 0).mdifferentiableAt (by simp))
      (h.contMDiff_incl.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ y)
    rw [show squareRootFun f 0 ∘ h.incl = fun _ => (0 : ℝ) from funext fun z => z.2 0] at hc
    simpa [mvfderiv, mfderiv_const] using (congrArg (fun L => L v) hc).symm
  rw [hab] at h2
  have h3 : 2 * (h.incl y).2 * b -
      mvfderiv (𝓡 n) f (h.incl y).1 (0 : TangentSpace (𝓡 n) (h.incl y).1) = 0 :=
    (h.mfderiv_squareRootFun (h.incl y) (0, b)).symm.trans h2
  have hb : b = 0 := by
    simpa [map_zero, show (h.incl y).2 ≠ 0 from hy] using h3
  rw [hab, hb]
  rfl

/-- **Off `t = 0` the projection is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_proj {y : h.Double} (hy : h.height y ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h.proj y :=
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun z => h.contMDiff_proj z)
    ⟨h.injective_mfderiv_proj hy,
      (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin n))
        (f := (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          mfderiv (𝓡 n) (𝓡 n) h.proj y).toLinearMap)).1
        (h.injective_mfderiv_proj hy)⟩

end RegularZero

end Manifold
