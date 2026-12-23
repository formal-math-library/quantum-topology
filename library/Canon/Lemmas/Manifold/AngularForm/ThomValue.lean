/-
The fibre integral of a translated bump along a normal space.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The value of the Thom form

The data at a point of a manifold immersed in `ℝᴺ`: the differential `A` of the immersion, the
derivative `P'` of the projection onto its range, a vector `s` and its derivative `s'`.  For a bump
`g` on `ℝᴺ` the alternating map `thomValue g δ u` is the integral, along the orthogonal complement
of the range, of the pull-back of `g du` by `(y, u, c) ↦ u + c - s(y)`.  The complement is swept by
`x - P x` as `x` runs over `ℝᴺ`, weighted by a fixed bump of `(A† A)⁻¹ A† x`, so that no frame is
chosen.

## Main results

* `AngularForm.contDiffOn_thomValue`: smoothness in the data.
* `AngularForm.thomValue_precomp`: a change of coordinates acts by the sign of its determinant.
* `AngularForm.thomValue_ne_zero`: the support.
* `AngularForm.thomValue_vertical`, `AngularForm.integral_density`: the normalisation.
-/

open MeasureTheory Module Set Function Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

variable {d N : ℕ}

/-- The data at a point: `A`, `P'`, `s` and `s'`. -/
abbrev Jet (d N : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)) ×
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ×
    EuclideanSpace ℝ (Fin N) × (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N))

/-- The bump of total integral one on the tangent directions. -/
def fibreBump (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume

theorem contDiff_fibreBump : ContDiff ℝ ∞ (fibreBump d) :=
  ContDiffBump.contDiff_normed _

theorem integral_fibreBump : ∫ b, fibreBump d b = 1 :=
  ContDiffBump.integral_normed _

theorem norm_le_of_fibreBump_ne_zero {b : EuclideanSpace ℝ (Fin d)} (h : fibreBump d b ≠ 0) :
    ‖b‖ ≤ 2 := by
  have hb : b ∈ support (fibreBump d) := h
  rw [fibreBump, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at hb
  exact hb.le

/-- The standard basis of coordinate space. -/
abbrev stdBasis (m : ℕ) : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis

/-- The point of the normal space under `x`. -/
def normalPart (δ : Jet d N) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x - rangeProj δ.1 x

/-- The weight of `x`. -/
def weight (g : EuclideanSpace ℝ (Fin N) → ℝ) (δ : Jet d N) (u x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fibreBump d (leftInv δ.1 x) * g (u - δ.2.2.1 + normalPart δ x)

/-- The tangential coordinates of a motion `(ζ, β)` of `(y, u)` at `x`. -/
def slot (δ : Jet d N) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  leftInv δ.1 ∘L (ContinuousLinearMap.snd ℝ _ _ -
    (δ.2.1.flip (normalPart δ x) + δ.2.2.2) ∘L ContinuousLinearMap.fst ℝ _ _)

/-- The integrand of the fibre integral. -/
def integrand (g : EuclideanSpace ℝ (Fin N) → ℝ) (δ : Jet d N)
    (u x : EuclideanSpace ℝ (Fin N)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) [⋀^Fin d]→L[ℝ] ℝ :=
  weight g δ u x • (detForm (stdBasis d)).compContinuousLinearMap (slot δ x)

/-- **The value of the Thom form.** -/
def thomValue (g : EuclideanSpace ℝ (Fin N) → ℝ) (δ : Jet d N) (u : EuclideanSpace ℝ (Fin N)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) [⋀^Fin d]→L[ℝ] ℝ :=
  ∫ x, integrand g δ u x

/-- The data with invertible Gram map, and the point `u`. -/
def thomDomain (d N : ℕ) : Set (Jet d N × EuclideanSpace ℝ (Fin N)) :=
  {p | p.1.1 ∈ immersive}

theorem isOpen_thomDomain : IsOpen (thomDomain d N) :=
  isOpen_immersive.preimage (continuous_fst.comp continuous_fst)

theorem apply_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {G : EuclideanSpace ℝ (Fin N) → X [⋀^Fin m]→L[ℝ] ℝ} (hG : Integrable G) (v : Fin m → X) :
    (∫ x, G x) v = ∫ x, G x v :=
  ((ContinuousAlternatingMap.apply ℝ X ℝ v).integral_comp_comm hG).symm

variable {g : EuclideanSpace ℝ (Fin N) → ℝ} {ε : ℝ}

theorem integrand_ne_zero {δ : Jet d N} {u x : EuclideanSpace ℝ (Fin N)}
    (h : integrand g δ u x ≠ 0) : weight g δ u x ≠ 0 := fun h0 => h (by simp [integrand, h0])

theorem norm_le_of_weight_ne_zero (hg : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    {u x : EuclideanSpace ℝ (Fin N)} (h : weight g δ u x ≠ 0) :
    ‖x‖ ≤ 2 * ‖δ.1‖ + ε + ‖u - δ.2.2.1‖ := by
  obtain ⟨hb, hg'⟩ := mul_ne_zero_iff.1 h
  have h1 : ‖rangeProj δ.1 x‖ ≤ 2 * ‖δ.1‖ := by
    rw [rangeProj_apply, mul_comm]
    exact (δ.1.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_fibreBump_ne_zero hb) (norm_nonneg _))
  have h2 : ‖normalPart δ x‖ ≤ ε + ‖u - δ.2.2.1‖ := by
    calc ‖normalPart δ x‖ = ‖(u - δ.2.2.1 + normalPart δ x) - (u - δ.2.2.1)‖ := by
          rw [add_sub_cancel_left]
      _ ≤ ‖u - δ.2.2.1 + normalPart δ x‖ + ‖u - δ.2.2.1‖ := norm_sub_le _ _
      _ ≤ ε + ‖u - δ.2.2.1‖ := add_le_add (hg _ hg') le_rfl
  calc ‖x‖ = ‖rangeProj δ.1 x + normalPart δ x‖ := by rw [normalPart, add_sub_cancel]
    _ ≤ ‖rangeProj δ.1 x‖ + ‖normalPart δ x‖ := norm_add_le _ _
    _ ≤ 2 * ‖δ.1‖ + ε + ‖u - δ.2.2.1‖ := by linarith

theorem contDiffOn_integrand (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞
      (↿fun (p : Jet d N × EuclideanSpace ℝ (Fin N)) x => integrand g p.1 p.2 x)
      (thomDomain d N ×ˢ univ) := by
  have hmaps : MapsTo (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) =>
      z.1.1.1) (thomDomain d N ×ˢ univ) immersive := fun z hz => hz.1
  have hA : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => z.1.1.1) (thomDomain d N ×ˢ univ) := by fun_prop
  have hC := contDiffOn_leftInv.comp hA hmaps
  have hx : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => z.2) (thomDomain d N ×ˢ univ) := contDiff_snd.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => normalPart z.1.1 z.2) (thomDomain d N ×ˢ univ) :=
    hx.sub ((contDiffOn_rangeProj.comp hA hmaps).clm_apply hx)
  have hP : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => z.1.1.2.1.flip) (thomDomain d N ×ˢ univ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N))).contDiff.comp_contDiffOn (by fun_prop)
  have hs : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => z.1.1.2.2.2) (thomDomain d N ×ˢ univ) := by fun_prop
  have hw : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => weight g z.1.1 z.1.2 z.2) (thomDomain d N ×ˢ univ) := by
    refine (contDiff_fibreBump.comp_contDiffOn (hC.clm_apply hx)).mul
      (hg.comp_contDiffOn (ContDiffOn.add ?_ hn))
    fun_prop
  have hk : ContDiffOn ℝ ∞ (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) ×
      EuclideanSpace ℝ (Fin N) => slot z.1.1 z.2) (thomDomain d N ×ˢ univ) :=
    hC.clm_comp (contDiffOn_const.sub (((hP.clm_apply hn).add hs).clm_comp contDiffOn_const))
  exact hw.smul (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    (contDiffOn_const.prodMk hk))

theorem continuous_integrand (hg : ContDiff ℝ ∞ g) {δ : Jet d N} (hδ : δ.1 ∈ immersive)
    (u : EuclideanSpace ℝ (Fin N)) : Continuous (integrand g δ u) := by
  have h : ContinuousOn (fun z : (Jet d N × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) =>
      integrand g z.1.1 z.1.2 z.2) (thomDomain d N ×ˢ univ) :=
    (contDiffOn_integrand hg).continuousOn
  exact h.comp_continuous (f := fun x : EuclideanSpace ℝ (Fin N) => ((δ, u), x))
    (continuous_const.prodMk continuous_id) fun x => ⟨hδ, mem_univ x⟩

theorem integrable_integrand (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    (hδ : δ.1 ∈ immersive) (u : EuclideanSpace ℝ (Fin N)) : Integrable (integrand g δ u) := by
  refine (continuous_integrand hg hδ u).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 (2 * ‖δ.1‖ + ε + ‖u - δ.2.2.1‖))
      fun x hx => by_contra fun h => hx ?_)
  rw [mem_closedBall_zero_iff]
  exact norm_le_of_weight_ne_zero hε (integrand_ne_zero h)

/-- **Smoothness in the data.** -/
theorem contDiffOn_thomValue (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) :
    ContDiffOn ℝ ∞ (fun p : Jet d N × EuclideanSpace ℝ (Fin N) => thomValue g p.1 p.2)
      (thomDomain d N) :=
  contDiffOn_integral isOpen_thomDomain (contDiffOn_integrand hg)
    (R := fun p => 2 * ‖p.1.1‖ + ε + ‖p.2 - p.1.2.2.1‖) (by fun_prop)
    fun _ _ _ h => norm_le_of_weight_ne_zero hε (integrand_ne_zero h)

/-- **The support.** -/
theorem thomValue_ne_zero (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N} (hδ : δ.1 ∈ immersive)
    {u : EuclideanSpace ℝ (Fin N)} (h : thomValue g δ u ≠ 0) :
    ‖rangeProj δ.1 u - rangeProj δ.1 δ.2.2.1‖ ≤ ε := by
  obtain ⟨x, hx⟩ : ∃ x, integrand g δ u x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h (by simp [thomValue, hne])
  have h' := hε _ (right_ne_zero_of_mul (integrand_ne_zero hx))
  refine le_trans (le_of_eq ?_) ((norm_rangeProj_le hδ _).trans h')
  rw [normalPart, map_add, map_sub, map_sub, rangeProj_idem hδ, sub_self, add_zero]

theorem det_comp_stdBasis (f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : Fin d → EuclideanSpace ℝ (Fin d)) :
    detForm (stdBasis d) (fun i => f (v i)) =
      LinearMap.det f.toLinearMap * detForm (stdBasis d) v :=
  Basis.det_comp (stdBasis d) f.toLinearMap v

/-- The data in other coordinates. -/
def Jet.precomp (δ : Jet d N)
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) : Jet d N :=
  (δ.1 ∘L (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
    δ.2.1 ∘L (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)), δ.2.2.1,
    δ.2.2.2 ∘L (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))

theorem normalPart_precomp {δ : Jet d N} (hδ : δ.1 ∈ immersive)
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N)) : normalPart (δ.precomp T) x = normalPart δ x := by
  rw [normalPart, normalPart, Jet.precomp, rangeProj_comp hδ]

theorem slot_precomp {δ : Jet d N} (hδ : δ.1 ∈ immersive)
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin N))
    (ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N)) :
    slot (δ.precomp T) x ξ = T.symm (slot δ x (T ξ.1, ξ.2)) := by
  have hn := normalPart_precomp hδ T x
  have hC := leftInv_comp hδ T
  simp only [slot]
  rw [hn, show leftInv (δ.precomp T).1 = _ from hC]
  simp [Jet.precomp]

/-- **A change of coordinates acts by the sign of its determinant.** -/
theorem thomValue_precomp (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    (hδ : δ.1 ∈ immersive) (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin N)) :
    thomValue g (δ.precomp T) u =
      (|LinearMap.det (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap| /
          LinearMap.det (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap) •
        (thomValue g δ u).compContinuousLinearMap
          ((T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prodMap
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))) := by
  set A := δ.1
  set D := LinearMap.det (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap
    with hDdef
  set S := (T.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hS : LinearMap.det S.toLinearMap = D⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hDdef, ← LinearMap.det_comp, show S.toLinearMap ∘ₗ
      (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap = LinearMap.id from
        LinearMap.ext fun z => T.symm_apply_apply z, LinearMap.det_id]
  have hδT : (δ.precomp T).1 ∈ immersive :=
    mem_immersive_of_injective ((injective_of_mem_immersive hδ).comp T.injective)
  -- the substitution on `ℝᴺ`
  set M : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearMap.id + A.toLinearMap ∘ₗ (S.toLinearMap - LinearMap.id) ∘ₗ (leftInv A).toLinearMap
    with hM
  have hMdet : LinearMap.det M = D⁻¹ := by
    rw [hM, det_id_add_comp_sub (LinearMap.ext fun z => leftInv_apply_self hδ z), hS]
  have hM0 : LinearMap.det M ≠ 0 := by
    rw [hMdet]
    exact inv_ne_zero (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hMa : ∀ x, M x = x + (A (S (leftInv A x)) - A (leftInv A x)) := fun x => by simp [hM]
  have hCM : ∀ x, leftInv A (M x) = S (leftInv A x) := fun x => by
    simp [hMa, A, leftInv_apply_self hδ]
  have hnM : ∀ x, normalPart δ (M x) = normalPart δ x := fun x => by
    simp only [normalPart, rangeProj_apply]
    rw [hCM, hMa]
    abel
  ext v
  rw [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, thomValue, thomValue,
    apply_integral (integrable_integrand hg hε hδT u),
    apply_integral (integrable_integrand hg hε hδ u)]
  set T' := ((T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prodMap
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))))
  set h : EuclideanSpace ℝ (Fin N) → ℝ := fun x => integrand g δ u x (T' ∘ v) with hh
  have key : ∀ x, integrand g (δ.precomp T) u x v = D⁻¹ * h (M x) := fun x => by
    simp only [hh, integrand, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    have h1 : weight g (δ.precomp T) u x = weight g δ u (M x) := by
      rw [weight, weight, normalPart_precomp hδ, hCM, hnM,
        show leftInv (δ.precomp T).1 = _ from leftInv_comp hδ T]
      rfl
    have h2 : ⇑(slot (δ.precomp T) x) ∘ v = fun i => S (slot δ x (T' (v i))) :=
      funext fun i => slot_precomp hδ T x (v i)
    have h3 : slot δ (M x) = slot δ x := by simp only [slot, hnM]
    rw [h1, h2, h3, det_comp_stdBasis, hS]
    simp only [Function.comp_def]
    ring
  simp only [key, integral_const_mul]
  set Me := LinearEquiv.toContinuousLinearEquiv
    ((LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.2 hM0)))
  have hmap : ∫ x, h (M x) = |(LinearMap.det M)⁻¹| * ∫ y, h y := by
    have hcont : Continuous M := LinearMap.continuous_of_finiteDimensional M
    have hemb : MeasurableEmbedding M :=
      (show ⇑Me.toHomeomorph = ⇑M from funext fun x => by simp [Me]) ▸
        Me.toHomeomorph.measurableEmbedding
    rw [← hemb.integral_map, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hM0,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [hmap, hMdet, inv_inv, smul_eq_mul, ← mul_assoc, inv_mul_eq_div]

theorem slot_vertical {δ : Jet d N} (hδ : δ.1 ∈ immersive) (x : EuclideanSpace ℝ (Fin N))
    (η : EuclideanSpace ℝ (Fin d)) : slot δ x (0, δ.1 η) = η := by
  simp [slot, leftInv_apply_self hδ]

/-- On vertical tangent motions only the density matters. -/
theorem thomValue_vertical (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    (hδ : δ.1 ∈ immersive) (u : EuclideanSpace ℝ (Fin N))
    (η : Fin d → EuclideanSpace ℝ (Fin d)) :
    thomValue g δ u (fun i => (0, δ.1 (η i))) =
      (∫ x, weight g δ u x) * detForm (stdBasis d) η := by
  rw [thomValue, apply_integral (integrable_integrand hg hε hδ u), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integrand, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, Function.comp_def,
    slot_vertical hδ]

theorem integrable_weight_line (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    (hδ : δ.1 ∈ immersive) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) =>
      weight g δ (δ.1 p.1) p.2) := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) =>
      weight g δ (δ.1 p.1) p.2 := by
    have h1 := contDiff_fibreBump (d := d)
    unfold weight normalPart
    fun_prop
  set B := ε + ‖δ.2.2.1‖
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N))
      (‖leftInv δ.1‖ * B + (2 * ‖δ.1‖ + ε + (‖δ.1‖ * (‖leftInv δ.1‖ * B) + ‖δ.2.2.1‖))))
    fun p hp => by_contra fun h => hp ?_)
  obtain ⟨hb, hg'⟩ := mul_ne_zero_iff.1 h
  have hP : ‖δ.1 p.1 - rangeProj δ.1 δ.2.2.1‖ ≤ ε := by
    refine le_trans (le_of_eq ?_) ((norm_rangeProj_le hδ _).trans (hε _ hg'))
    rw [normalPart, map_add, map_sub, map_sub, rangeProj_idem hδ, sub_self, add_zero,
      rangeProj_apply_self hδ]
  have hA : ‖δ.1 p.1‖ ≤ B := by
    have := norm_le_insert' (δ.1 p.1) (rangeProj δ.1 δ.2.2.1)
    linarith [norm_rangeProj_le hδ δ.2.2.1]
  have hb1 : ‖p.1‖ ≤ ‖leftInv δ.1‖ * B := by
    calc ‖p.1‖ = ‖leftInv δ.1 (δ.1 p.1)‖ := by rw [leftInv_apply_self hδ]
      _ ≤ ‖leftInv δ.1‖ * ‖δ.1 p.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖leftInv δ.1‖ * B := mul_le_mul_of_nonneg_left hA (norm_nonneg _)
  have hb2 := norm_le_of_weight_ne_zero hε h
  have hb3 : ‖δ.1 p.1 - δ.2.2.1‖ ≤ ‖δ.1‖ * (‖leftInv δ.1‖ * B) + ‖δ.2.2.1‖ :=
    (norm_sub_le _ _).trans (add_le_add ((δ.1.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _))) le_rfl)
  rw [mem_closedBall_zero_iff]
  refine norm_prod_le_iff.2 ⟨hb1.trans ?_, hb2.trans ?_⟩
  · linarith [norm_nonneg p.2]
  · linarith [norm_nonneg p.1]

/-- **The normalisation**: the density on the tangent space has the integral of the bump. -/
theorem integral_density (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ ε) {δ : Jet d N}
    (hδ : δ.1 ∈ immersive) : ∫ b, ∫ x, weight g δ (δ.1 b) x = ∫ x, g x := by
  set A := δ.1
  set σ := δ.2.2.1
  set C := leftInv A
  have hgc : Continuous g := hg.continuous
  have hfc : Continuous (fibreBump d) := contDiff_fibreBump.continuous
  -- for a fixed `x` translate `b` by the coordinates of `x`
  have hI := integrable_weight_line hg hε hδ
  rw [integral_integral_swap hI]
  have hstep : ∀ x, ∫ b, weight g δ (A b) x =
      ∫ b, fibreBump d (C x) * g (A b + x - σ) := fun x => by
    rw [← integral_add_right_eq_self (fun b => weight g δ (A b) x) (C x)]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    simp only [weight, normalPart, rangeProj_apply, map_add]
    congr 2
    simp only [A, C, σ]
    abel
  simp only [hstep]
  have hJ : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) =>
      fibreBump d (C p.1) * g (A p.2 + p.1 - σ)) := by
    set e : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) := fun p => (p.1, p.2 + C p.1)
    have hcont : Continuous fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) =>
        fibreBump d (C p.1) * g (A p.2 + p.1 - σ) := by fun_prop
    have hsupp : HasCompactSupport fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) =>
        fibreBump d (C p.1) * g (A p.2 + p.1 - σ) := by
      set R₁ := ε + ‖σ‖
      refine HasCompactSupport.intro (isCompact_closedBall 0
        ((R₁ + ‖A‖ * (‖C‖ * R₁ + 2)) + (‖C‖ * R₁ + 2))) fun p hp => by_contra fun h => hp ?_
      obtain ⟨hb, hg'⟩ := mul_ne_zero_iff.1 h
      have h1 : ‖A p.2 + p.1‖ ≤ R₁ := by
        have := norm_le_insert' (A p.2 + p.1) σ
        linarith [hε _ hg']
      have h2 : ‖p.2‖ ≤ ‖C‖ * R₁ + 2 := by
        calc ‖p.2‖ = ‖C (A p.2 + p.1) - C p.1‖ := by
              rw [map_add, leftInv_apply_self hδ, add_sub_cancel_right]
          _ ≤ ‖C (A p.2 + p.1)‖ + ‖C p.1‖ := norm_sub_le _ _
          _ ≤ ‖C‖ * R₁ + 2 := add_le_add ((C.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_le_of_fibreBump_ne_zero hb)
      have h3 : ‖p.1‖ ≤ R₁ + ‖A‖ * (‖C‖ * R₁ + 2) := by
        calc ‖p.1‖ = ‖(A p.2 + p.1) - A p.2‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖A p.2 + p.1‖ + ‖A p.2‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add h1 ((A.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
      rw [mem_closedBall_zero_iff]
      exact norm_prod_le_iff.2 ⟨by linarith [norm_nonneg p.2], by linarith [norm_nonneg p.1]⟩
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_integral_swap hJ]
  -- for a fixed `b` translate `x`
  have hstep2 : ∀ b, ∫ x, fibreBump d (C x) * g (A b + x - σ) =
      ∫ x, fibreBump d (C (x + σ) - b) * g x := fun b => by
    rw [← integral_add_right_eq_self (fun x => fibreBump d (C x) * g (A b + x - σ)) (σ - A b)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_add, map_sub]
    congr 1
    · rw [leftInv_apply_self hδ]
      congr 1
      abel
    · congr 1
      abel
  simp only [hstep2]
  have hK : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N) =>
      fibreBump d (C (p.2 + σ) - p.1) * g p.2) := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro
      (isCompact_closedBall 0 (ε + (‖C‖ * (ε + ‖σ‖) + 2))) fun p hp => by_contra fun h => hp ?_))
    obtain ⟨hb, hg'⟩ := mul_ne_zero_iff.1 h
    have h1 := hε _ hg'
    have h2 : ‖p.1‖ ≤ ‖C‖ * (ε + ‖σ‖) + 2 := by
      have h3 : ‖C (p.2 + σ)‖ ≤ ‖C‖ * (ε + ‖σ‖) := (C.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _))
      have := norm_le_insert (C (p.2 + σ)) p.1
      linarith [norm_le_of_fibreBump_ne_zero hb, norm_sub_rev (C (p.2 + σ)) p.1]
    rw [mem_closedBall_zero_iff]
    exact norm_prod_le_iff.2 ⟨by linarith [norm_nonneg p.2], by
      linarith [norm_nonneg p.1, norm_nonneg (C (p.2 + σ))]⟩
  rw [integral_integral_swap hK]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_mul_const]
  rw [integral_sub_left_eq_self (fun b => fibreBump d b) volume (C (x + σ)), integral_fibreBump,
    one_mul]

end AngularForm
