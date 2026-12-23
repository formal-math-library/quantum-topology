/-
Frames of the symmetric product at the tuples with one point in each collar.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerAnalysis.BP.GraphVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftProduct
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.OpenFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift

/-!
# Frames of collars

Collars of disjoint curves give coordinates of the symmetric product near the torus of the curves.
The complex linear frame whose vectors move one point each, in the direction of its curve, is smooth
there. On the torus its vectors are positive multiples of the velocities of the curves.

## Main definitions

* `SeibergWitten.HeegaardPlug.tupleFrame`: the frame.
* `SeibergWitten.HeegaardPlug.collarTuples`: the tuples with one point in each collar.
* `SeibergWitten.HeegaardPlug.collarCircle`: the curve of a collar with the angle as parameter.

## Main results

* `SeibergWitten.HeegaardPlug.exists_collarField`: **the frame is smooth**.
* `SeibergWitten.HeegaardPlug.tupleFrame_arg`: the frame on the torus.
-/

open Filter FloerAnalysis FloerAnalysis.BP FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily Set SymmetricProductSpace
open Topology
open scoped ContDiff Function Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Circle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {w δ : ℝ} {C : Set S} {P : ℂ → S}

/-- The curve of a collar, with the angle as parameter. -/
def collarCircle (w : ℝ) (P : ℂ → S) (s : Circle) : S :=
  P ((w * Complex.arg s / (2 * π) : ℝ) : ℂ)

namespace IsCollar

variable (h : IsCollar C w δ P) (hδ : 0 < δ)

include h hδ

/-- The curve at an angle. -/
theorem collarCircle_exp (θ : ℝ) :
    collarCircle w P (Circle.exp θ) = P ((w * θ / (2 * π) : ℝ) : ℂ) := by
  have h0 (x : ℝ) : |((x : ℝ) : ℂ).im| < δ := by rwa [Complex.ofReal_im, abs_zero]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  refine (h.eq_iff _ _ (h0 _) (h0 _)).2 ⟨-n, ?_⟩
  rw [hn]
  push_cast
  field_simp
  ring

/-- The curve is smooth. -/
theorem contMDiff_collarCircle :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => collarCircle w P (Circle.exp θ) := by
  simp only [h.collarCircle_exp hδ]
  refine h.contMDiffOn.comp_contMDiff (f := fun θ : ℝ => ((w * θ / (2 * π) : ℝ) : ℂ))
    (ContDiff.contMDiff (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul
      contDiff_id).div_const _))) fun θ => ?_
  show |((w * θ / (2 * π) : ℝ) : ℂ).im| < δ
  rwa [Complex.ofReal_im, abs_zero]

/-- The curve is simple. -/
theorem injective_collarCircle (hw : w ≠ 0) : Function.Injective (collarCircle w P) := by
  have h0 (x : ℝ) : |((x : ℝ) : ℂ).im| < δ := by rwa [Complex.ofReal_im, abs_zero]
  intro s t hst
  obtain ⟨x, rfl⟩ := Circle.exp_surjective s
  obtain ⟨y, rfl⟩ := Circle.exp_surjective t
  rw [h.collarCircle_exp hδ, h.collarCircle_exp hδ] at hst
  obtain ⟨n, hn⟩ := (h.eq_iff _ _ (h0 _) (h0 _)).1 hst
  refine Circle.exp_eq_exp.2 ⟨-n, ?_⟩
  have hπ := Real.pi_pos.ne'
  have h1 : w * y / (2 * π) = w * x / (2 * π) + n * w := by exact_mod_cast hn
  field_simp at h1
  push_cast
  linarith

/-- The points of the curve. -/
theorem range_collarCircle (hw : w ≠ 0) : range (collarCircle w P) = C := by
  have h0 (x : ℝ) : |((x : ℝ) : ℂ).im| < δ := by rwa [Complex.ofReal_im, abs_zero]
  ext q
  constructor
  · rintro ⟨s, rfl⟩
    exact (h.mem_iff _ (h0 _)).2 (Complex.ofReal_im _)
  · intro hq
    obtain ⟨z, hz, rfl⟩ := h.subset hq
    refine ⟨Circle.exp (2 * π * z.re / w), ?_⟩
    rw [h.collarCircle_exp hδ]
    congr 1
    have hπ := Real.pi_pos.ne'
    refine Complex.ext ?_ (by rw [Complex.ofReal_im, hz])
    rw [Complex.ofReal_re]
    field_simp

/-- The velocity of the curve. -/
theorem velocity_collarCircle [RiemannSurface S] (θ : ℝ) :
    velocity (collarCircle w P) (Circle.exp θ) =
      (w / (2 * π) : ℝ) * discDeriv P ((w * θ / (2 * π) : ℝ) : ℂ) 1 := by
  have h0 (x : ℝ) : |((x : ℝ) : ℂ).im| < δ := by rwa [Complex.ofReal_im, abs_zero]
  have ho : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h1 := hasDerivAt_velocity ((h.contMDiff_collarCircle hδ).of_le (by simp)) θ
  have h2 : HasFDerivAt (fun z => chartAt ℂ (P ((w * θ / (2 * π) : ℝ) : ℂ)) (P z))
      (discDeriv P ((w * θ / (2 * π) : ℝ) : ℂ)) ((w * θ / (2 * π) : ℝ) : ℂ) := by
    have h3 : HasFDerivWithinAt (𝕜 := ℝ) (fun z => chartAt ℂ (P ((w * θ / (2 * π) : ℝ) : ℂ)) (P z))
        (discDeriv P ((w * θ / (2 * π) : ℝ) : ℂ)) (range 𝓘(ℝ, ℂ)) ((w * θ / (2 * π) : ℝ) : ℂ) :=
      ((h.contMDiffOn.contMDiffAt (ho.mem_nhds (h0 (w * θ / (2 * π))))).mdifferentiableAt
        (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h3
    exact h3
  have h3 : HasDerivAt (fun θ : ℝ => ((w * θ / (2 * π) : ℝ) : ℂ)) ((w / (2 * π) : ℝ) : ℂ) θ := by
    have h4 : HasDerivAt (fun θ : ℝ => w * θ / (2 * π)) (w / (2 * π)) θ := by
      simpa using ((hasDerivAt_id θ).const_mul w).div_const (2 * π)
    exact h4.ofReal_comp
  have h4 := h2.comp_hasDerivAt θ h3
  simp only [h.collarCircle_exp hδ] at h1
  have h5 := h1.unique h4
  rw [h5]
  rw [show ((w / (2 * π) : ℝ) : ℂ) = (w / (2 * π) : ℝ) • (1 : ℂ) by simp, map_smul,
    Complex.real_smul]
  simp

end IsCollar

end Circle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ}

/-- **The derivative of an unordered tuple** of points that depend on parameters. -/
theorem hasMFDerivAt_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → Fin g → S}
    {z : E} {A : Fin g → E →L[ℝ] ℂ}
    (hp : ∀ i, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun z => p z i) z (A i)) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin g → ℂ) (fun z => (SymmetricProductSpace.mk (p z))) z
      (((quotientDeriv SymmetricProductSpace.mk (p z)).restrictScalars ℝ).comp
        (ContinuousLinearMap.pi A)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) (ModelWithCorners.pi fun _ : Fin g => 𝓘(ℝ, ℂ)) p z
      (ContinuousLinearMap.pi A) := by
    refine ⟨continuousAt_pi.2 fun i => (hp i).1, ?_⟩
    exact hasFDerivWithinAt_pi.2 fun i => (hp i).2
  have h2 := ((contMDiff_mk_real (S := S) (d := g) (p z)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 : ((quotientDeriv SymmetricProductSpace.mk (p z)).restrictScalars ℝ).comp
      (ContinuousLinearMap.pi A) = (mfderiv (ModelWithCorners.pi fun _ : Fin g => 𝓘(ℝ, ℂ))
        𝓘(ℝ, Fin g → ℂ) (SymmetricProductSpace.mk : (Fin g → S) → SymmetricProductSpace S g)
        (p z)).comp (ContinuousLinearMap.pi A) := by
    ext v : 1
    exact (ComplexStructurePath.mfderiv_mk_real (p z) fun i => A i v).symm
  exact (h2.comp z h1).congr_mfderiv h3.symm

/-- A weight for the coordinates of a collar. -/
structure IsCollarWeight (w δ : ℝ) (c : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ c {z | |z.im| < δ}
  pos (z : ℂ) (hz : |z.im| < δ) : 0 < c z
  add_period (z : ℂ) : c (z + w) = c z

/-- The complex linear frame at the tuple of the points `P i (z i)` in collars. Its vector number
`i` moves only the point number `i`, in the direction of the curve with the speed `c i (z i)`. -/
def tupleFrame (P : Fin g → ℂ → S) (c : Fin g → ℂ → ℝ) (z : Fin g → ℂ) :
    (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) :=
  (quotientDeriv SymmetricProductSpace.mk fun i => P i (z i)).comp (ContinuousLinearMap.pi fun i =>
    (c i (z i) * discDeriv (P i) (z i) 1) • ContinuousLinearMap.proj i)

/-- The tuples with one point in each collar. -/
def collarTuples (P : Fin g → ℂ → S) (δ : ℝ) : Set (SymmetricProductSpace S g) :=
  (fun z : Fin g → ℂ => SymmetricProductSpace.mk fun i => P i (z i)) '' {z | ∀ i, |(z i).im| < δ}

variable {w δ : ℝ} {P : Fin g → ℂ → S} {c : Fin g → ℂ → ℝ} {C : Fin g → Set S}

omit [RiemannSurface S] [Nonempty S] in
/-- Coordinates of one point differ by a period, and the velocities there are the same. -/
theorem IsCollar.exists_eq_add {C : Set S} {P : ℂ → S} (h : IsCollar C w δ P) {z z' : ℂ}
    (hz : |z.im| < δ) (hz' : |z'.im| < δ) (he : P z = P z') :
    ∃ n : ℤ, z' = z + n * w ∧ discDeriv P z' = discDeriv P z := by
  obtain ⟨n, rfl⟩ := (h.eq_iff z z' hz hz').1 he
  refine ⟨n, rfl, ?_⟩
  have ho : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hev : P =ᶠ[𝓝 z] P ∘ fun u => u + n * w := by
    filter_upwards [ho.mem_nhds hz] with u hu
    exact (h.eq_iff u _ hu (by simpa using! hu)).2 ⟨n, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂ => u + n * w) z (ContinuousLinearMap.id ℝ ℂ) :=
    ((hasFDerivAt_id z).add_const _).hasMFDerivAt
  have h2 := ((h.contMDiffOn.contMDiffAt (ho.mem_nhds hz')).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp z h1
  exact (h2.congr_of_eventuallyEq hev).mfderiv.symm

omit [RiemannSurface S] [Nonempty S] in
/-- The weight is periodic. -/
theorem IsCollarWeight.add_mul {c : ℂ → ℝ} (h : IsCollarWeight w δ c) (z : ℂ) (n : ℤ) :
    c (z + n * w) = c z := by
  have h1 : Function.Periodic c (w : ℂ) := h.add_period
  exact h1.int_mul n z

/-- The coordinates of a tuple with one point in each collar are given up to periods. -/
theorem tupleFrame_congr (hP : ∀ i, IsCollar (C i) w δ (P i))
    (hd : Pairwise (Disjoint on fun i => P i '' {z | |z.im| < δ}))
    (hc : ∀ i, IsCollarWeight w δ (c i)) {z z' : Fin g → ℂ} (hz : ∀ i, |(z i).im| < δ)
    (hz' : ∀ i, |(z' i).im| < δ) (he : SymmetricProductSpace.mk (fun i => P i (z i)) =
      SymmetricProductSpace.mk fun i => P i (z' i)) :
    (∀ i, P i (z i) = P i (z' i)) ∧ tupleFrame P c z = tupleFrame P c z' := by
  have h1 : ∀ i, P i (z i) = P i (z' i) := by
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 he
    intro i
    have h2 : P i (z' i) = P (σ i) (z (σ i)) := congrFun hσ i
    have h3 : σ i = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨_, hz _, rfl⟩ ⟨_, hz' i, h2⟩
    rw [h2, h3]
  refine ⟨h1, ?_⟩
  have h2 : (fun i => P i (z i)) = fun i => P i (z' i) := funext h1
  rw [tupleFrame, tupleFrame, h2]
  congr 2
  funext i
  obtain ⟨n, hn, hm⟩ := (hP i).exists_eq_add (hz i) (hz' i) (h1 i)
  rw [hm, hn, (hc i).add_mul]

/-- **Frames of the collars.** They are smooth frames of an open set. -/
theorem exists_collarField (hP : ∀ i, IsCollar (C i) w δ (P i))
    (hd : Pairwise (Disjoint on fun i => P i '' {z | |z.im| < δ}))
    (hc : ∀ i, IsCollarWeight w δ (c i)) :
    ∃ K : SymmetricProductSpace S g → (Fin g → ℂ) →L[ℂ] (Fin g → ℂ),
      IsOpen (collarTuples P δ) ∧ ExtendsLocallyAlong (collarTuples P δ) K ∧
      (∀ q ∈ collarTuples P δ, Function.Bijective (K q)) ∧
      ∀ z : Fin g → ℂ, (∀ i, |(z i).im| < δ) →
        K (SymmetricProductSpace.mk fun i => P i (z i)) = tupleFrame P c z := by
  classical
  set Q : (Fin g → ℂ) → SymmetricProductSpace S g :=
    fun z => SymmetricProductSpace.mk fun i => P i (z i) with hQ
  set U : Set (Fin g → ℂ) := {z | ∀ i, |(z i).im| < δ} with hU
  have hUo : IsOpen U := by
    simp only [hU, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have ho : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  let K : SymmetricProductSpace S g → (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := fun q =>
    if h : q ∈ Q '' U then tupleFrame P c h.choose else 1
  have hK : ∀ z ∈ U, K (Q z) = tupleFrame P c z := fun z hz => by
    have h : Q z ∈ Q '' U := mem_image_of_mem _ hz
    simp only [K, dif_pos h]
    exact (tupleFrame_congr hP hd hc h.choose_spec.1 hz h.choose_spec.2).2
  have hPd (z : Fin g → ℂ) (hz : z ∈ U) (i : Fin g) :
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P i) (z i) :=
    ((hP i).contMDiffOn.contMDiffAt (ho.mem_nhds (hz i))).mdifferentiableAt (by simp)
  have hQd (z : Fin g → ℂ) (hz : z ∈ U) : HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, Fin g → ℂ) Q z
      (((quotientDeriv SymmetricProductSpace.mk fun i => P i (z i)).restrictScalars ℝ).comp
        (ContinuousLinearMap.pi fun i => (discDeriv (P i) (z i)).comp
          (ContinuousLinearMap.proj i))) :=
    hasMFDerivAt_mk (p := fun (z : Fin g → ℂ) i => P i (z i)) fun i => HasMFDerivAt.comp (g := P i)
      (f := fun z : Fin g → ℂ => z i) z (hPd z hz i).hasMFDerivAt
        (hasFDerivAt_apply i z).hasMFDerivAt
  have hPi (z : Fin g → ℂ) (hz : z ∈ U) : Function.Injective fun i => P i (z i) := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨_, hz i, rfl⟩ ⟨_, hz j, hij.symm⟩
  have hPm (z : Fin g → ℂ) (hz : z ∈ U) : Function.Bijective
      (quotientDeriv SymmetricProductSpace.mk fun i => P i (z i)) :=
    SymmetricProductSpace.bijective_mfderiv_mk (hPi z hz)
  have hC : ContDiffOn ℝ ∞ (fun z : Fin g → ℂ => ((ContinuousLinearMap.pi fun i =>
      c i (z i) • ContinuousLinearMap.proj i : (Fin g → ℂ) →L[ℝ] Fin g → ℂ))) U := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
    have h1 : ContDiffOn ℝ ∞ (fun z : Fin g → ℂ => c i (z i)) U :=
      (hc i).contDiffOn.comp (contDiff_apply ℝ ℂ i).contDiffOn fun z (hz : z ∈ U) => hz i
    exact h1.smul contDiffOn_const
  obtain ⟨h1, h2⟩ := extendsLocallyAlong_image hUo (Q := Q) (K := K)
    (fun z hz => ContMDiffAt.contMDiffWithinAt (contMDiffAt_mk fun i => ContMDiffAt.comp (g := P i)
      (f := fun z : Fin g → ℂ => z i) z ((hP i).contMDiffOn.contMDiffAt (ho.mem_nhds (hz i)))
      (contDiff_apply ℝ ℂ i).contMDiff.contMDiffAt))
    (fun z hz => by
      rw [(hQd z hz).mfderiv]
      exact (hPm z hz).1.comp fun v v' h => funext fun i =>
        (hP i).injective_mfderiv _ (hz i) (congrFun h i))
    hC
    (fun z hz v hv => by
      rw [hK z hz, (hQd z hz).mfderiv]
      refine congrArg (quotientDeriv SymmetricProductSpace.mk fun i => P i (z i))
        (funext fun i => ?_)
      have h3 : (c i (z i) • v i : ℂ) = (c i (z i) * (v i).re) • (1 : ℂ) :=
        Complex.ext (by simp) (by simp [hv i])
      have h4 : v i = ((v i).re : ℂ) := Complex.ext (by simp) (by simp [hv i])
      show c i (z i) * discDeriv (P i) (z i) 1 * v i = discDeriv (P i) (z i) (c i (z i) • v i)
      rw [h3, map_smul, Complex.real_smul]
      conv_lhs => rw [h4]
      push_cast
      ring)
  refine ⟨K, h1, h2, ?_, hK⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hK z hz]
  have h5 (i : Fin g) : (c i (z i) * discDeriv (P i) (z i) 1 : ℂ) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast ((hc i).pos _ (hz i)).ne') fun h =>
      one_ne_zero (α := ℂ) ?_
    exact (hP i).injective_mfderiv _ (hz i) (h.trans (map_zero (discDeriv (P i) (z i))).symm)
  refine (hPm z hz).comp ⟨fun v v' h => funext fun i => mul_left_cancel₀ (h5 i) (congrFun h i),
    fun v => ⟨fun i => (c i (z i) * discDeriv (P i) (z i) 1)⁻¹ * v i, funext fun i =>
      mul_inv_cancel_left₀ (h5 i) (v i)⟩⟩

omit [Nonempty S] in
/-- **The curves** of collars of disjoint curves. -/
theorem isCurveFamily_collarCircle (hP : ∀ i, IsCollar (C i) w δ (P i))
    (hC : Pairwise (Disjoint on C)) (hw : w ≠ 0) (hδ : 0 < δ) :
    IsCurveFamily fun i => collarCircle w (P i) where
  injective i := (hP i).injective_collarCircle hδ hw
  disjoint i j hij := by
    show Disjoint (range (collarCircle w (P i))) (range (collarCircle w (P j)))
    rw [(hP i).range_collarCircle hδ hw, (hP j).range_collarCircle hδ hw]
    exact hC hij
  contMDiff i := ((hP i).contMDiff_collarCircle hδ).of_le (by simp)
  velocity_ne_zero i s := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    rw [(hP i).velocity_collarCircle hδ]
    refine mul_ne_zero (by exact_mod_cast div_ne_zero hw Real.two_pi_pos.ne') fun h =>
      one_ne_zero (α := ℂ) ?_
    exact (hP i).injective_mfderiv _ (by rwa [Complex.ofReal_im, abs_zero])
      (h.trans (map_zero (discDeriv (P i) _)).symm)

omit [Nonempty S] in
/-- Families cross if other parametrisations of the curves do. -/
theorem crosses_of_range {a b a' b' : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (ha' : IsCurveFamily a') (hb' : IsCurveFamily b')
    (hra : ∀ i, range (a' i) = range (a i)) (hrb : ∀ i, range (b' i) = range (b i))
    (h : Crosses a b) : Crosses a' b' := by
  intro i j s t hst
  obtain ⟨s', hs'⟩ : a' i s ∈ range (a i) := hra i ▸ mem_range_self s
  obtain ⟨t', ht'⟩ : b' j t ∈ range (b j) := hrb j ▸ mem_range_self t
  obtain ⟨p, hp, hp'⟩ := exists_velocity_eq_mul (ha'.contMDiff i) (ha.contMDiff i) (ha.injective i)
    hs'.symm (.of_forall fun u => hra i ▸ mem_range_self u) (ha'.velocity_ne_zero i s)
    (ha.velocity_ne_zero i s')
  obtain ⟨q, hq, hq'⟩ := exists_velocity_eq_mul (hb'.contMDiff j) (hb.contMDiff j) (hb.injective j)
    ht'.symm (.of_forall fun u => hrb j ▸ mem_range_self u) (hb'.velocity_ne_zero j t)
    (hb.velocity_ne_zero j t')
  have h1 := h i j s' t' (by rw [hs', ht', hst])
  rw [hp', hq', map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.im_ofReal_mul]
  exact mul_ne_zero (mul_ne_zero hp hq) h1

/-- The factors between the frame of the collars and the velocities of the curves. -/
def collarFactor (w : ℝ) (c : Fin g → ℂ → ℝ) (σ : Fin g → Circle) (i : Fin g) : ℝ :=
  c i ((w * Complex.arg (σ i) / (2 * π) : ℝ) : ℂ) * (2 * π / w)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The factors are positive and smooth. -/
theorem contDiff_collarFactor (hc : ∀ i, IsCollarWeight w δ (c i)) (hδ : 0 < δ) (hw : 0 < w) :
    (∀ σ i, 0 < collarFactor w c σ i) ∧
      ContDiff ℝ ∞ fun φ : Fin g → ℝ => collarFactor w c fun k => Circle.exp (φ k) := by
  have h0 (x : ℝ) : |((x : ℝ) : ℂ).im| < δ := by rwa [Complex.ofReal_im, abs_zero]
  refine ⟨fun σ i => mul_pos ((hc i).pos _ (h0 _)) (div_pos Real.two_pi_pos hw),
    contDiff_pi.2 fun i => ?_⟩
  have h1 (φ : Fin g → ℝ) : collarFactor w c (fun k => Circle.exp (φ k)) i =
      c i ((w * φ i / (2 * π) : ℝ) : ℂ) * (2 * π / w) := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (φ i)))
    rw [collarFactor, hn, ← (hc i).add_mul ((w * φ i / (2 * π) : ℝ) : ℂ) n]
    congr 2
    have hπ := Real.pi_pos.ne'
    push_cast
    field_simp
  simp only [h1]
  refine ContDiff.mul ?_ contDiff_const
  refine (hc i).contDiffOn.comp_contDiff (f := fun φ : Fin g → ℝ => ((w * φ i / (2 * π) : ℝ) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_apply ℝ ℝ i)).div_const _))
    fun φ => h0 _

/-- **The frame on the torus.** -/
theorem tupleFrame_arg (hP : ∀ i, IsCollar (C i) w δ (P i)) (hδ : 0 < δ) (hw : w ≠ 0)
    (σ : Fin g → Circle) :
    tupleFrame P c (fun i => ((w * Complex.arg (σ i) / (2 * π) : ℝ) : ℂ)) =
      torusFrame (fun i => collarCircle w (P i)) σ (Matrix.diagonal (collarFactor w c σ)) := by
  ext v : 1
  rw [torusFrame_apply]
  refine congrArg (quotientDeriv SymmetricProductSpace.mk fun i => collarCircle w (P i) (σ i))
    (funext fun i => ?_)
  have hv := (hP i).velocity_collarCircle hδ (Complex.arg (σ i))
  rw [Circle.exp_arg] at hv
  rw [hv]
  have hπ := Real.pi_pos.ne'
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  show c i _ * discDeriv (P i) _ 1 * v i = _
  simp only [Matrix.diagonal_map, Complex.ofReal_zero, Matrix.mulVec_diagonal, collarFactor]
  push_cast
  field_simp

end SeibergWitten.HeegaardPlug
