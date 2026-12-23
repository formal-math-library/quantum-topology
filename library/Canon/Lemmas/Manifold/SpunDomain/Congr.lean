/-
Diffeomorphic planar domains spin to diffeomorphic 3-manifolds.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Manifold.Orientation.TransverseMap
import Canon.Lemmas.Manifold.SpunDomain.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spun domains of diffeomorphic planar domains

An orientation-preserving diffeomorphism `φ` between open sets of the plane under which two
planar domains correspond is covered by an orientation-preserving diffeomorphism
`(p, v) ↦ (φ p, s p • v)` between the parts of the spun domains over these sets, where
`s² = g ∘ φ / f`.  For `φ` the identity this rescales the circles over the domain.

## Main results

* `Manifold.SpunDomain.exists_scale`: the factor `s`.
* `Manifold.SpunDomain.exists_partialDiffeomorph`: the diffeomorphism of the parts.
-/

open scoped Manifold ContDiff Topology
open Module Filter Set

noncomputable section

namespace Manifold.SpunDomain

/-- A function with regular zeros is nowhere zero on an open set where it is nonpositive. -/
theorem not_eq_zero_of_eventually_nonpos {f : Plane → ℝ} {p : Plane} (hp : f p = 0)
    (hd : fderiv ℝ f p ≠ 0) : ¬ ∀ᶠ x in 𝓝 p, f x ≤ 0 := fun h =>
  hd (IsLocalMax.fderiv_eq_zero (by rw [IsLocalMax, IsMaxFilter, hp]; exact h))

/-- The ambient map `(p, v) ↦ (φ p, s p • v)`. -/
def liftMap (φ : Plane → Plane) (s : Plane → ℝ) (q : Ambient) : Ambient :=
  (φ q.1, s q.1 • q.2)

/-- The differential of `liftMap`. -/
theorem hasFDerivAt_liftMap {φ : Plane → Plane} {s : Plane → ℝ} {q : Ambient} {A : Plane →L[ℝ]
    Plane}
    {B : Plane →L[ℝ] ℝ} (hφ : HasFDerivAt φ A q.1) (hs : HasFDerivAt s B q.1) :
    HasFDerivAt (liftMap φ s) ((A.comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
      (s q.1 • ContinuousLinearMap.snd ℝ Plane Plane +
        (B.comp (ContinuousLinearMap.fst ℝ Plane Plane)).smulRight q.2)) q :=
  (hφ.comp q hasFDerivAt_fst).prodMk ((hs.comp q hasFDerivAt_fst).smul hasFDerivAt_snd)

/-- The determinant of the differential of `liftMap`. -/
theorem det_liftMap (A : Plane →L[ℝ] Plane) (B : Plane →L[ℝ] ℝ) (c : ℝ) (w : Plane) :
    LinearMap.det (((A.comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
      (c • ContinuousLinearMap.snd ℝ Plane Plane +
        (B.comp (ContinuousLinearMap.fst ℝ Plane Plane)).smulRight w) : Ambient →L[ℝ] Ambient) :
            Ambient →ₗ[ℝ] Ambient) =
      LinearMap.det (A : Plane →ₗ[ℝ] Plane) * c ^ 2 := by
  classical
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hb
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b]
  set C : Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toMatrix b b ((B.smulRight w : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane)
  have hM : LinearMap.toMatrix (b.prod b) (b.prod b)
      (((A.comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
        (c • ContinuousLinearMap.snd ℝ Plane Plane +
          (B.comp (ContinuousLinearMap.fst ℝ Plane Plane)).smulRight w) : Ambient →L[ℝ] Ambient) :
            Ambient →ₗ[ℝ] Ambient) =
      Matrix.fromBlocks (LinearMap.toMatrix b b (A : Plane →ₗ[ℝ] Plane)) 0 C
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [C, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm,
        Matrix.vecMulVec_apply, mul_comm]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one]

variable {f g : Plane → ℝ}

/-- The positive scale `s` with `g (φ p) = s p ^ 2 * f p`. -/
theorem exists_scale (hf : IsDefining f) (hg : IsDefining g)
    (φ : OpenPartialHomeomorph Plane Plane) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hdet : ∀ p ∈ φ.source, 0 < LinearMap.det (fderiv ℝ φ p : Plane →ₗ[ℝ] Plane))
    (hle : ∀ p ∈ φ.source, f p ≤ 0 ↔ g (φ p) ≤ 0) :
    ∃ s : Plane → ℝ, ContDiffOn ℝ ∞ s φ.source ∧ (∀ p ∈ φ.source, 0 < s p) ∧
      ∀ p ∈ φ.source, g (φ p) = s p ^ 2 * f p := by
  have hφd : ∀ p ∈ φ.source, HasFDerivAt φ (fderiv ℝ φ p) p := fun p hp =>
    ((hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hsurj : ∀ p ∈ φ.source, Function.Surjective (fderiv ℝ φ p) := fun p hp => by
    have h := (LinearMap.equivOfDetNeZero _ (hdet p hp).ne').surjective
    intro w
    obtain ⟨v, hv⟩ := h w
    exact ⟨v, (congrArg (fun T : Plane →ₗ[ℝ] Plane => T v) (LinearEquiv.coe_ofIsUnitDet
        _)).symm.trans hv⟩
  have hdg : ∀ p ∈ φ.source, g (φ p) = 0 → fderiv ℝ (g ∘ φ) p ≠ 0 := fun p hp h0 hd => by
    refine hg.fderiv_ne_zero _ h0 (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := hsurj p hp w
    rw [(((hg.contDiff.differentiable (by simp)) _).hasFDerivAt.comp p (hφd p hp)).fderiv] at hd
    exact congrArg (fun T : Plane →L[ℝ] ℝ => T v) hd
  have hzero : ∀ p ∈ φ.source, f p = 0 ↔ g (φ p) = 0 := fun p hp => by
    constructor
    · intro h0
      by_contra hne
      have hlt : g (φ p) < 0 := lt_of_le_of_ne ((hle p hp).1 h0.le) hne
      refine not_eq_zero_of_eventually_nonpos h0 (hf.fderiv_ne_zero p h0) ?_
      filter_upwards [φ.open_source.mem_nhds hp, ((φ.continuousAt hp).eventually
        (hg.contDiff.continuous.continuousAt.eventually_lt_const hlt))] with x hx hx'
      exact (hle x hx).2 hx'.le
    · intro h0
      by_contra hne
      have hlt : f p < 0 := lt_of_le_of_ne ((hle p hp).2 h0.le) hne
      refine not_eq_zero_of_eventually_nonpos (f := g) h0 (hg.fderiv_ne_zero _ h0) ?_
      have hc := φ.continuousAt_symm (φ.map_source hp)
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hp), hc.eventually
        (by rw [φ.left_inv hp]; exact
          hf.contDiff.continuous.continuousAt.eventually_lt_const hlt)] with y hy hy'
      rw [← φ.right_inv hy]
      exact (hle _ (φ.map_target hy)).1 hy'.le
  obtain ⟨k, hk, hkpos, hkeq⟩ := DefiningQuotient.exists_contDiffOn_pos_mul φ.open_source
    hf.contDiff.contDiffOn (hg.contDiff.comp_contDiffOn hφ)
    (fun p _ h0 => hf.fderiv_ne_zero p h0) hdg
    (fun p hp => by
      simp only [Function.comp_apply, lt_iff_le_and_ne, hle p hp, Ne, hzero p hp])
    hzero
  exact ⟨fun p => Real.sqrt (k p), hk.sqrt fun p hp => (hkpos p hp).ne',
    fun p hp => Real.sqrt_pos.2 (hkpos p hp),
    fun p hp => by rw [Real.sq_sqrt (hkpos p hp).le]; exact hkeq p hp⟩

/-- **Corresponding parts of planar domains spin to diffeomorphic parts.**  An
orientation-preserving diffeomorphism `φ` between open sets of the plane under which the two
domains correspond is covered by a partial diffeomorphism of the spun domains, defined over the
source of `φ` onto the part over its target, which preserves orientation. -/
theorem exists_partialDiffeomorph (hf : IsDefining f) (hg : IsDefining g) [Nonempty hf.Carrier]
    [Nonempty hg.Carrier] (φ : OpenPartialHomeomorph Plane Plane) (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hdet : ∀ p ∈ φ.source, 0 < LinearMap.det (fderiv ℝ φ p : Plane →ₗ[ℝ] Plane))
    (hle : ∀ p ∈ φ.source, f p ≤ 0 ↔ g (φ p) ≤ 0) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) hf.Carrier hg.Carrier ∞) (s : Plane → ℝ),
      Ψ.source = {x | (hf.val x).1 ∈ φ.source} ∧ Ψ.target = {y | (hg.val y).1 ∈ φ.target} ∧
      ContDiffOn ℝ ∞ s φ.source ∧ (∀ p ∈ φ.source, 0 < s p) ∧
      (∀ x ∈ Ψ.source, hg.val (Ψ x) = liftMap φ s (hf.val x)) ∧
      ∀ x ∈ Ψ.source, hf.orientation.PreservesAt hg.orientation Ψ x := by
  classical
  obtain ⟨s, hs, hspos, hseq⟩ := exists_scale hf hg φ hφ hdet hle
  have hG : ∀ q : Ambient, q.1 ∈ φ.source →
      spinFun g (liftMap φ s q) = s q.1 ^ 2 * spinFun f q := fun q hq => by
    simp only [spinFun, liftMap, hseq _ hq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  let σ : Plane → ℝ := fun p => (s (φ.symm p))⁻¹
  have hback : ∀ q : Ambient, q.1 ∈ φ.target → liftMap φ s (liftMap φ.symm σ q) = q := fun q hq =>
      by
    simp only [liftMap, σ, φ.right_inv hq, smul_smul,
      mul_inv_cancel₀ (hspos _ (φ.map_target hq)).ne', one_smul, Prod.mk.eta]
  let F : hf.Carrier → hg.Carrier := fun x =>
    if h : (hf.val x).1 ∈ φ.source then hg.point (liftMap φ s (hf.val x))
      (by rw [hG _ h, hf.spinFun_val, mul_zero]) else Classical.arbitrary _
  let F' : hg.Carrier → hf.Carrier := fun y =>
    if h : (hg.val y).1 ∈ φ.target then hf.point (liftMap φ.symm σ (hg.val y)) (by
      have h1 := hG (liftMap φ.symm σ (hg.val y)) (φ.map_target h)
      rw [hback _ h, hg.spinFun_val] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left
        (pow_ne_zero 2 (hspos _ (φ.map_target h)).ne')) else Classical.arbitrary _
  have hF : ∀ x, (hf.val x).1 ∈ φ.source → hg.val (F x) = liftMap φ s (hf.val x) := fun x hx => by
    simp only [F, dif_pos hx, IsDefining.val_point]
  have hF' : ∀ y, (hg.val y).1 ∈ φ.target → hf.val (F' y) = liftMap φ.symm σ (hg.val y) :=
    fun y hy => by simp only [F', dif_pos hy, IsDefining.val_point]
  have hlift : ContDiffOn ℝ ∞ (liftMap φ s) (Prod.fst ⁻¹' φ.source) :=
    (hφ.comp contDiff_fst.contDiffOn fun q hq => hq).prodMk
      ((hs.comp contDiff_fst.contDiffOn fun q hq => hq).smul contDiff_snd.contDiffOn)
  have hlift' : ContDiffOn ℝ ∞ (liftMap φ.symm σ) (Prod.fst ⁻¹' φ.target) :=
    (hφ'.comp contDiff_fst.contDiffOn fun q hq => hq).prodMk
      ((((hs.comp hφ' φ.symm.mapsTo).inv fun p hp => (hspos _ (φ.map_target hp)).ne').comp
        contDiff_fst.contDiffOn fun q hq => hq).smul contDiff_snd.contDiffOn)
  have hsrc : IsOpen {x : hf.Carrier | (hf.val x).1 ∈ φ.source} :=
    φ.open_source.preimage (continuous_fst.comp hf.isEmbedding_val.continuous)
  have htgt : IsOpen {y : hg.Carrier | (hg.val y).1 ∈ φ.target} :=
    φ.open_target.preimage (continuous_fst.comp hg.isEmbedding_val.continuous)
  have hFs : ∀ x, (hf.val x).1 ∈ φ.source → ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x := fun x hx =>
    hg.contMDiffAt_of_comp_val <|
      ((contMDiffAt_iff_contDiffAt.2 (hlift.contDiffAt
        ((φ.open_source.preimage continuous_fst).mem_nhds hx))).comp x
          (hf.contMDiff_val x)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hsrc.mem_nhds hx) fun y hy => hF y hy)
  have hF's : ∀ y, (hg.val y).1 ∈ φ.target → ContMDiffAt (𝓡 3) (𝓡 3) ∞ F' y := fun y hy =>
    hf.contMDiffAt_of_comp_val <|
      ((contMDiffAt_iff_contDiffAt.2 (hlift'.contDiffAt
        ((φ.open_target.preimage continuous_fst).mem_nhds hy))).comp y
          (hg.contMDiff_val y)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (htgt.mem_nhds hy) fun z hz => hF' z hz)
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) hf.Carrier hg.Carrier ∞ :=
    { toFun := F
      invFun := F'
      source := {x | (hf.val x).1 ∈ φ.source}
      target := {y | (hg.val y).1 ∈ φ.target}
      map_source' := fun x hx => by
        change (hg.val (F x)).1 ∈ φ.target
        rw [hF x hx]
        exact φ.map_source hx
      map_target' := fun y hy => by
        change (hf.val (F' y)).1 ∈ φ.source
        rw [hF' y hy]
        exact φ.map_target hy
      left_inv' := fun x hx => hf.val_injective (by
        have hm : (hg.val (F x)).1 ∈ φ.target := by rw [hF x hx]; exact φ.map_source hx
        rw [hF' _ hm, hF x hx]
        simp only [liftMap, σ, φ.left_inv hx, smul_smul, inv_mul_cancel₀ (hspos _ hx).ne',
          one_smul, Prod.mk.eta])
      right_inv' := fun y hy => hg.val_injective (by
        have hm : (hf.val (F' y)).1 ∈ φ.source := by rw [hF' y hy]; exact φ.map_target hy
        rw [hF _ hm, hF' y hy, hback _ hy])
      open_source := hsrc
      open_target := htgt
      contMDiffOn_toFun := fun x hx => (hFs x hx).contMDiffWithinAt
      contMDiffOn_invFun := fun y hy => (hF's y hy).contMDiffWithinAt }
  refine ⟨Ψ, s, rfl, rfl, hs, hspos, fun x hx => hF x hx, fun x hq => ?_⟩
  replace hq : (hf.val x).1 ∈ φ.source := hq
  set q := hf.val x with hqdef
  have hΦ := hasFDerivAt_liftMap (q := q)
    ((hφ.contDiffAt (φ.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    ((hs.contDiffAt (φ.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  refine Manifold.Orientation.preservesAt_ofTransverse_of_fderiv IsDefining.ambientBasis
    (hf.contMDiff_val.of_le (by simp)) hf.continuous_normal hf.injective_mfderiv_val
    hf.normal_notMem_range (hg.contMDiff_val.of_le (by simp)) hg.continuous_normal
    hg.injective_mfderiv_val hg.normal_notMem_range ((hFs x hq).mdifferentiableAt (by simp))
    hΦ (Filter.eventually_of_mem (hsrc.mem_nhds hq) fun y hy => hF y hy) ?_
    (fderiv ℝ (spinFun g) (hg.val (F x)))
    (hg.fderiv_spinFun_mfderiv_val (F x)) (hg.fderiv_spinFun_normal_pos (F x)) ?_
  · rw [det_liftMap]
    exact mul_pos (hdet _ hq) (pow_pos (hspos _ hq) 2)
  · -- the composite with `spinFun g` is the multiple `s²` of `spinFun f`
    set D := (((fderiv ℝ φ q.1).comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
      (s q.1 • ContinuousLinearMap.snd ℝ Plane Plane +
        ((fderiv ℝ s q.1).comp (ContinuousLinearMap.fst ℝ Plane Plane)).smulRight q.2) : Ambient
            →L[ℝ] Ambient)
    have h1 : HasFDerivAt (fun z => spinFun g (liftMap φ s z))
        ((fderiv ℝ (spinFun g) (hg.val (F x))).comp D) q := by
      rw [hF x hq]
      exact ((hg.contDiff_spinFun.differentiable (by simp)) (liftMap φ s q)).hasFDerivAt.comp q hΦ
    have h2 : HasFDerivAt (fun z : Ambient => s z.1 ^ 2 * spinFun f z) _ q :=
      (((((hs.contDiffAt (φ.open_source.mem_nhds hq)).differentiableAt (by simp)).comp q
        differentiableAt_fst).pow 2).hasFDerivAt).mul
        ((hf.contDiff_spinFun.differentiable (by simp)) q).hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [(φ.open_source.preimage continuous_fst).mem_nhds hq] with z hz
      exact hG z hz))
    have h4 := congrArg (fun T : Ambient →L[ℝ] ℝ => T (hf.normal x)) h3
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul] at h4
    rw [hf.spinFun_val x, zero_mul, add_zero] at h4
    change 0 < fderiv ℝ (spinFun g) (hg.val (F x)) (D (hf.normal x))
    rw [h4]
    exact mul_pos (pow_pos (hspos _ hq) 2) (hf.fderiv_spinFun_normal_pos x)

end Manifold.SpunDomain
