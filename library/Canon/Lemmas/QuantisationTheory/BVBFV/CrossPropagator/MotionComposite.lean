/-
The composite over the seam of two motion forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.MotionEdge
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.RoundValue

/-!
# The composite of two forms on motions

For one normal vector at each of two points the product of the motion forms over a seam point,
contracted with the frame, is two kernels times the product of the volumes of the two directions,
the second velocity moved by the difference of the normal vectors: a horizontal motion of the seam
point removes the first.  The seam and the normal space together are the orthogonal space of the
image of the normal of the seam, where the two kernels compose.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.seamSplit`: the seam and the normal space.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.flatProduct_motionForm`
* `QuantisationTheory.BVBFV.CrossPropagator.flatValue_motionForm`: the composite.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function Module AngularForm Manifold Manifold.WedgeAlgebra
open scoped RealInnerProductSpace
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ} {A : Coord (n + 1) →L[ℝ] Coord N}

/-- The product of two motion forms over a seam point. -/
theorem flatProduct_motionForm (z z' : Coord N) (v : Coord (n + 1) × Coord (n + 1)) (α : Coord n)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1)))
    (hz : ∀ i, (ξ i).1 z 0 = 0) :
    flatProduct (motionForm A z) (motionForm A z') v α ξ =
      (‖A (seamDifference v.1 α) + z‖ ^ N)⁻¹ * (‖A (seamDifference v.2 α) + z'‖ ^ N)⁻¹ *
        ((-1) ^ (n + 1) * coneProduct (seamInclusion α - v.1) (v.2 - seamInclusion α)
          fun i => ((ξ i).2.1, (ξ i).2.2 - (ξ i).1 (z' - z))) := by
  rw [flatProduct_shift_apply v α ξ 0, coneProduct,
    secondSlot_seamFrame_shift _ _ fun i => horizontal ((ξ i).1 z), wedgeAt_apply, altSum,
    smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [motionForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, comp_def]
  set p : Fin (n + n) →
      ((Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1))) × Coord n :=
    Fin.append (fun k => (ξ k, (0 : Fin n → Coord n) k)) fun j => (0, seamFrame j)
  set q : Fin (n + n) → (Coord (n + 1) × Coord (n + 1)) × Coord n :=
    Fin.append (fun i => (((ξ i).2.1, (ξ i).2.2 - (ξ i).1 (z' - z)), horizontal ((ξ i).1 z)))
      fun j => (0, seamFrame j)
  have hk : ∀ k, (firstSlot (p k)).2 - (firstSlot (p k)).1 z = -firstVelocity (q k) ∧
      (secondPointSlot (p k)).2 - (secondPointSlot (p k)).1 z' = secondVelocity (q k) := fun k => by
    induction k using Fin.addCases with
    | left l =>
      have h := eq_height_add_horizontal ((ξ l).1 z)
      rw [hz, zero_smul, zero_add] at h
      simp only [p, q, Fin.append_left]
      refine ⟨?_, ?_⟩
      · simp [firstSlot, firstVelocity, ← h]
      · simp [secondPointSlot, secondVelocity, ← h]
        abel
    | right l =>
      simp only [p, q, Fin.append_right]
      constructor <;> simp [firstSlot, secondPointSlot, firstVelocity, secondVelocity]
  rw [show (fun i => (firstSlot (p (σ (Fin.castAdd n i)))).2 -
      (firstSlot (p (σ (Fin.castAdd n i)))).1 z) =
      fun i => -firstVelocity (q (σ (Fin.castAdd n i))) from funext fun i => (hk _).1,
    show (fun i => (secondPointSlot (p (σ (Fin.natAdd n i)))).2 -
      (secondPointSlot (p (σ (Fin.natAdd n i)))).1 z') =
      fun i => secondVelocity (q (σ (Fin.natAdd n i))) from funext fun i => (hk _).2,
    show seamDifference v.1 α = -(seamInclusion α - v.1) by simp [seamDifference],
    coneForm_neg_apply, show seamDifference v.2 α = v.2 - seamInclusion α by simp [seamDifference]]
  ring

/-- A product of two integrals of motion forms is an integral of products of motion forms. -/
theorem flatProduct_eq_integral (hA : A ∈ immersive) {k k' : ℝ}
    {F F' : Coord (n + 1) → ((Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}
    (hF : ∀ θ η, (∀ i z, rangeProj A z = 0 → (η i).1 z 0 = 0) →
      F θ η = k * ∫ z : normalVectors A, motionForm A (z : Coord N) θ η)
    (hF' : ∀ θ η, (∀ i z, rangeProj A z = 0 → (η i).1 z 0 = 0) →
      F' θ η = k' * ∫ z : normalVectors A, motionForm A (z : Coord N) θ η)
    {v : Coord (n + 1) × Coord (n + 1)} (hv : 0 < v.1 0) (hw : 0 < v.2 0) (α : Coord n)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1)))
    (hπ : ∀ i z, rangeProj A z = 0 → (ξ i).1 z 0 = 0) :
    flatProduct F F' v α ξ = k * k' * ∫ p : normalVectors A × normalVectors A,
      flatProduct (motionForm A (p.1 : Coord N)) (motionForm A (p.2 : Coord N)) v α ξ
        ∂(volume.prod volume) := by
  have hne : ∀ y : Coord (n + 1), 0 < y 0 → seamDifference y α ≠ 0 := fun y hy h => by
    have h1 := seamDifference_zero y α
    rw [h] at h1
    simp [← h1] at hy
  simp only [flatProduct_shift_apply v α ξ 0]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ]
  swap
  · exact fun σ _ => Integrable.const_mul ((integrable_motionForm hA (hne _ hv) _).mul_prod
      (integrable_motionForm hA (hne _ hw) _)) _
  rw [mul_left_comm (k * k')]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  set p : Fin (n + n) →
      ((Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1))) × Coord n :=
    Fin.append (fun j => (ξ j, (0 : Fin n → Coord n) j)) fun j => (0, seamFrame j)
  have hk : ∀ j z, rangeProj A z = 0 →
      (firstSlot (p j)).1 z 0 = 0 ∧ (secondPointSlot (p j)).1 z 0 = 0 := fun j z hz => by
    induction j using Fin.addCases with
    | left l => simp only [p, Fin.append_left]; simp [firstSlot, secondPointSlot, hπ l z hz]
    | right l => simp only [p, Fin.append_right]; simp [firstSlot, secondPointSlot]
  rw [hF _ _ fun i z hz => (hk _ z hz).1, hF' _ _ fun i z hz => (hk _ z hz).2,
    integral_const_mul, integral_prod_mul
      (fun z : normalVectors A => motionForm A (z : Coord N) (seamDifference v.1 α) _)
      (fun z : normalVectors A => motionForm A (z : Coord N) (seamDifference v.2 α) _)]
  ring

/-- The end values of the product along the seam. -/
theorem coneProduct_ends {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (c : Coord n)
    (ξ : Fin n → Coord (n + 1) × Coord (n + 1)) :
    1 / t * coneProduct ((-t) • normalVector) (s • normalVector + seamInclusion c) ξ +
        1 / s * coneProduct ((-t) • normalVector + seamInclusion c) (s • normalVector) ξ =
      (-1) ^ (n + 1) * coneForm ((t + s) • normalVector + seamInclusion c)
        fun i => (ξ i).2 - mirror (ξ i).1 := by
  rw [coneProduct_normalVector_left, coneProduct_normalVector_right]
  set a := fun i => mirror (seamInclusion (horizontal (ξ i).2) - (ξ i).1)
  set b := fun i => (ξ i).2 - seamInclusion (horizontal (ξ i).1)
  have hflip : coneForm ((-t) • normalVector + seamInclusion c)
      (fun i => seamInclusion (horizontal (ξ i).2) - (ξ i).1) =
      -coneForm (t • normalVector + seamInclusion c) a := by
    rw [eq_comm, neg_eq_iff_eq_neg, ← coneForm_mirror]
    refine congrArg₂ (fun x y => coneForm x y) ?_ rfl
    ext k
    induction k using Fin.cases <;> simp
  have hsum := coneForm_add_heights t s c a b fun i => by ext k; simp [a, b]
  rw [hflip, show (fun i => (ξ i).2 - mirror (ξ i).1) = fun i => a i + b i 0 • normalVector from
    funext fun i => by
      ext k
      induction k using Fin.cases <;> simp [a, b, add_comm, sub_eq_add_neg], ← hsum]
  field_simp
  ring

variable (hA : A ∈ immersive) (horth : ∀ a, a 0 = 0 → ⟪A a, A normalVector⟫ = 0)

/-- The seam and the normal space as the orthogonal space of the image of the normal. -/
def seamSplit : (Coord n × normalVectors A) ≃L[ℝ] ↥(ℝ ∙ A normalVector)ᗮ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ⟨A (seamInclusion p.1) + p.2,
        Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by
          have h := inner_sub_rangeProj hA (p.2 : Coord N) normalVector
          rw [mem_normalVectors.1 p.2.2, sub_zero] at h
          rw [inner_add_left, horth _ (seamInclusion_zero _), h, add_zero])⟩
      map_add' := fun p q => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel)
      map_smul' := fun r p => Subtype.ext (by simp)
      invFun := fun a => (horizontal (leftInv A (a : Coord N)),
        ⟨(a : Coord N) - rangeProj A a, mem_normalVectors.2 (by
          rw [map_sub, rangeProj_idem hA, sub_self])⟩)
      left_inv := fun p => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · ext k
          simp [leftInv_apply_self hA, leftInv_normalVectors hA]
        · simp [rangeProj_apply_self hA, mem_normalVectors.1 p.2.2]
      right_inv := fun a => Subtype.ext (by
        set y := leftInv A (a : Coord N)
        have hm : (0 : ℝ) < ‖A normalVector‖ ^ 2 := by
          refine pow_pos (norm_pos_iff.2 fun h => ?_) 2
          have h0 := injective_of_mem_immersive hA (h.trans (map_zero A).symm)
          simpa using congrArg (fun x : Coord (n + 1) => x 0) h0
        have hy : y 0 = 0 := by
          have h := inner_sub_rangeProj hA (a : Coord N) normalVector
          rw [inner_sub_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 a.2, zero_sub,
            neg_eq_zero, rangeProj_apply, show leftInv A (a : Coord N) = y from rfl,
            eq_height_add_horizontal y, map_add, map_smul, inner_add_left, real_inner_smul_left,
            horth _ (seamInclusion_zero _), add_zero, real_inner_self_eq_norm_sq] at h
          exact (mul_eq_zero.1 h).resolve_right hm.ne'
        have h := eq_height_add_horizontal y
        rw [hy, zero_smul, zero_add] at h
        show A (seamInclusion (horizontal y)) + ((a : Coord N) - rangeProj A a) = a
        rw [← h, rangeProj_apply]
        abel) }

/-- A seam point and a normal vector as a vector of the orthogonal space. -/
theorem coe_seamSplit (p : Coord n × normalVectors A) :
    (seamSplit hA horth p : Coord N) = A (seamInclusion p.1) + p.2 :=
  rfl

include hA horth

/-- The dimension of the orthogonal space. -/
theorem finrank_orthogonal_normal :
    finrank ℝ ↥(ℝ ∙ A normalVector)ᗮ = n + finrank ℝ (normalVectors A) := by
  rw [← (seamSplit hA horth).toLinearEquiv.finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin]

/-- The kernel of the orthogonal space is the weight of the motion form. -/
theorem seamKernel_seamSplit (h : ℝ) (b : Coord n) (z : normalVectors A) :
    seamKernel (‖A normalVector‖ * h) (seamSplit hA horth (b, z)) =
      (‖A (h • normalVector + seamInclusion b) + (z : Coord N)‖ ^ N)⁻¹ := by
  have hd : halfDegree ↥(ℝ ∙ A normalVector)ᗮ = (N : ℝ) / 2 := by
    rw [halfDegree, finrank_orthogonal_normal hA horth]
    have h := finrank_normalVectors hA
    have h' : (finrank ℝ (normalVectors A) : ℝ) + (n + 1) = N := by exact_mod_cast h
    push_cast
    linarith
  have hsq : ‖seamSplit hA horth (b, z)‖ ^ 2 + (‖A normalVector‖ * h) ^ 2 =
      ‖A (h • normalVector + seamInclusion b) + (z : Coord N)‖ ^ 2 := by
    rw [Submodule.coe_norm, coe_seamSplit, norm_sq_add_normal hA, norm_sq_add_normal hA,
      map_add, map_smul, norm_add_sq_real, real_inner_smul_left,
      real_inner_comm (A (seamInclusion b)), horth _ (seamInclusion_zero _), norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  rw [seamKernel, hd, hsq, Real.rpow_neg (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = ((N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

omit hA horth in
/-- A vector less a seam point, by its height and horizontal part. -/
theorem height_add_seam (v : Coord (n + 1)) (b : Coord n) :
    v 0 • normalVector + seamInclusion (horizontal v - b) = v - seamInclusion b := by
  rw [map_sub, ← add_sub_assoc, ← eq_height_add_horizontal]

/-- The product over a seam point on the orthogonal space. -/
theorem flatProduct_motionForm_seamSplit (v : Coord (n + 1) × Coord (n + 1)) (α : Coord n)
    (z Z : normalVectors A)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1)))
    (hz : ∀ i, (ξ i).1 (z : Coord N) 0 = 0) :
    flatProduct (motionForm A (z : Coord N)) (motionForm A ((z + Z : normalVectors A) : Coord N))
        v α ξ =
      (-1) ^ (n + 1) *
        (seamKernel (‖A normalVector‖ * v.1 0) (seamSplit hA horth (horizontal v.1 - α, z)) *
          seamKernel (‖A normalVector‖ * v.2 0)
            (seamSplit hA horth (horizontal v.2 - α, z + Z)) *
          coneProduct (seamInclusion α - v.1) (v.2 - seamInclusion α)
            fun i => ((ξ i).2.1, (ξ i).2.2 - (ξ i).1 (Z : Coord N))) := by
  rw [flatProduct_motionForm _ _ v α ξ hz, seamKernel_seamSplit hA horth,
    seamKernel_seamSplit hA horth, height_add_seam, height_add_seam]
  simp only [Submodule.coe_add, add_sub_cancel_left, seamDifference]
  ring

/-- The integral over the orthogonal space at a parameter. -/
theorem integral_seamKernel_coneProduct {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {c : Coord n}
    {Φ : Coord n →ᴬ[ℝ] (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}
    (hΦ : ∀ a, Φ a = coneProduct ((-t) • normalVector + seamInclusion a)
      (s • normalVector + seamInclusion (c - a)))
    {L : ↥(ℝ ∙ A normalVector)ᗮ →L[ℝ] Coord n}
    (hL : ∀ b z, L (seamSplit hA horth (b, z)) = -b) (Z : normalVectors A)
    (η : Fin n → Coord (n + 1) × Coord (n + 1)) :
    ∫ a : ↥(ℝ ∙ A normalVector)ᗮ, seamKernel (‖A normalVector‖ * t) a *
        seamKernel (‖A normalVector‖ * s) (-seamSplit hA horth (c, Z) - a) * Φ (L a) η =
      compositionConstant ↥(ℝ ∙ A normalVector)ᗮ / ‖A normalVector‖ *
        ((‖A ((t + s) • normalVector + seamInclusion c) + (Z : Coord N)‖ ^ N)⁻¹ *
          ((-1) ^ (n + 1) * coneForm ((t + s) • normalVector + seamInclusion c)
            fun i => (η i).2 - mirror (η i).1)) := by
  have hm : 0 < ‖A normalVector‖ := norm_pos_iff.2 fun h => by
    have h0 := injective_of_mem_immersive hA (h.trans (map_zero A).symm)
    simpa using congrArg (fun x : Coord (n + 1) => x 0) h0
  set Ψ : ↥(ℝ ∙ A normalVector)ᗮ →ᴬ[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ
    (Coord (n + 1) × Coord (n + 1)) ℝ η).toContinuousAffineMap.comp
      (Φ.comp L.toContinuousAffineMap)
  refine ((integral_seamKernel_mul_affine (mul_pos hm ht) (mul_pos hm hs)
    (-seamSplit hA horth (c, Z)) Ψ).2).trans ?_
  have h0 : Ψ 0 = coneProduct ((-t) • normalVector) (s • normalVector + seamInclusion c) η := by
    show Φ (L 0) η = _
    simp [hΦ]
  have hc : Ψ (-seamSplit hA horth (c, Z)) =
      coneProduct ((-t) • normalVector + seamInclusion c) (s • normalVector) η := by
    show Φ (L (-seamSplit hA horth (c, Z))) η = _
    simp [hL, hΦ]
  rw [h0, hc, ← coneProduct_ends ht.ne' hs.ne' c η, ← mul_add, ← seamKernel_seamSplit hA horth]
  simp only [seamKernel, norm_neg, smul_eq_mul]
  ring

/-- **The composite of two integrals of motion forms**: the motion form of the second point less
the mirror image of the first, integrated, times the mass of the weight over a hemisphere. -/
theorem flatValue_motionForm {k k' : ℝ}
    {F F' : Coord (n + 1) → ((Coord N →L[ℝ] Coord (n + 1)) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ}
    (hF : ∀ θ η, (∀ i z, rangeProj A z = 0 → (η i).1 z 0 = 0) →
      F θ η = k * ∫ z : normalVectors A, motionForm A (z : Coord N) θ η)
    (hF' : ∀ θ η, (∀ i z, rangeProj A z = 0 → (η i).1 z 0 = 0) →
      F' θ η = k' * ∫ z : normalVectors A, motionForm A (z : Coord N) θ η)
    {v : Coord (n + 1) × Coord (n + 1)} (hv : 0 < v.1 0) (hw : 0 < v.2 0)
    (ξ : Fin n → (Coord N →L[ℝ] Coord (n + 1)) × (Coord (n + 1) × Coord (n + 1)))
    (hπ : ∀ i z, rangeProj A z = 0 → (ξ i).1 z 0 = 0) :
    flatValue F F' v ξ = k * k' *
      (∫ b : Coord n, ∫ z : normalVectors A,
        (‖A (normalVector + seamInclusion b) + (z : Coord N)‖ ^ N)⁻¹) *
        ∫ z : normalVectors A, motionForm A (z : Coord N) (v.2 - mirror v.1)
          fun i => ((ξ i).1, (ξ i).2.2 - mirror (ξ i).2.1) := by
  set V := ↥(ℝ ∙ A normalVector)ᗮ
  set T := seamSplit hA horth
  set m := ‖A normalVector‖
  set t := v.1 0
  set s := v.2 0
  set u := horizontal v.1
  set c := horizontal v.2 - u
  have hm : 0 < m := norm_pos_iff.2 fun h => by
    have h0 := injective_of_mem_immersive hA (h.trans (map_zero A).symm)
    simpa using congrArg (fun x : Coord (n + 1) => x 0) h0
  obtain ⟨c₂, hint₂, hval₂⟩ := exists_integral_comp_linearEquiv
    ((volume : Measure (Coord n)).prod (volume : Measure (normalVectors A))) (volume : Measure V) T
  -- the mass of the weight
  have hmass : (∫ b : Coord n, ∫ z : normalVectors A,
      (‖A (normalVector + seamInclusion b) + (z : Coord N)‖ ^ N)⁻¹) =
        c₂ * (compositionConstant V / m) := by
    rw [← integral_seamKernel (V := V) hm, ← hval₂,
      integral_prod _ (hint₂ _ (integrable_seamKernel hm))]
    refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun z => ?_))
    simpa using (seamKernel_seamSplit hA horth 1 b z).symm
  obtain ⟨Φ, hΦ⟩ := exists_affine_coneProduct t s c
  set L : V →L[ℝ] Coord n :=
    -(horizontal ∘L leftInv A ∘L (ℝ ∙ A normalVector)ᗮ.subtypeL)
  have hL : ∀ b (z : normalVectors A), L (T (b, z)) = -b := fun b z => by
    show -horizontal (leftInv A (A (seamInclusion b) + (z : Coord N))) = -b
    rw [map_add, leftInv_apply_self hA, leftInv_normalVectors hA, add_zero]
    ext j
    simp
  set η : normalVectors A → Fin n → Coord (n + 1) × Coord (n + 1) := fun Z i =>
    ((ξ i).2.1, (ξ i).2.2 - (ξ i).1 (Z : Coord N))
  set G : V × normalVectors A → ℝ := fun p =>
    seamKernel (m * t) p.1 * seamKernel (m * s) (-T (c, p.2) - p.1) * Φ (L p.1) (η p.2)
  have hG : Integrable G ((volume : Measure V).prod volume) := by
    refine integrable_kernelProduct_affine (mul_pos hm hv) (mul_pos hm hw)
      (ψ := fun Z => -T (c, Z)) (by fun_prop) (fun Z => ?_)
      (by rw [finrank_orthogonal_normal hA horth, add_comm]) Φ L (c := c)
      (fun Z => by simp [hL]) (by fun_prop)
      (C := fun i => 1 + ‖(ξ i).2.1‖ + ‖(ξ i).2.2‖ + ‖(ξ i).1‖) fun Z i => ?_
    · rw [norm_neg, Submodule.coe_norm, Submodule.coe_norm, coe_seamSplit]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sq_add_normal hA]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · have hB := (ξ i).1.le_opNorm (Z : Coord N)
      rw [← Submodule.coe_norm] at hB
      refine norm_prod_le_iff.2 ⟨?_, (norm_sub_le _ _).trans ((add_le_add le_rfl hB).trans ?_)⟩ <;>
        nlinarith [norm_nonneg (ξ i).2.1, norm_nonneg (ξ i).2.2, norm_nonneg (ξ i).1,
          norm_nonneg Z]
  -- over a seam point, with the difference of the normal vectors as a parameter
  have hpt : ∀ α (p : normalVectors A × normalVectors A),
      flatProduct (motionForm A (p.1 : Coord N)) (motionForm A ((p.1 + p.2 : normalVectors A) :
          Coord N)) v α ξ =
        (-1) ^ (n + 1) * G (T (u - α, p.1), p.2) := fun α p => by
    have h3 : -T (c, p.2) - T (u - α, p.1) = -T (horizontal v.2 - α, p.1 + p.2) := by
      rw [← neg_add', ← map_add]
      refine congrArg (fun x => -T x) (Prod.ext ?_ (add_comm _ _))
      simp [c]
    have h4 : Φ (L (T (u - α, p.1))) =
        coneProduct (seamInclusion α - v.1) (v.2 - seamInclusion α) := by
      rw [hL, neg_sub, hΦ]
      congr 1
      · conv_rhs => rw [eq_height_add_horizontal v.1]
        rw [map_sub]
        module
      · conv_rhs => rw [eq_height_add_horizontal v.2]
        simp only [c, u, map_sub]
        module
    rw [flatProduct_motionForm_seamSplit hA horth v α p.1 p.2 ξ fun i => hπ i _ p.1.2]
    simp only [G, h3, h4, η, seamKernel, norm_neg]
    rfl
  set H : Coord n × (normalVectors A × normalVectors A) → ℝ := fun x => G (T (x.1, x.2.1), x.2.2)
  have hshear : ∀ α, flatProduct F F' v α ξ =
      k * k' * (-1) ^ (n + 1) * ∫ p, H (u - α, p) ∂(volume.prod volume) := fun α => by
    rw [flatProduct_eq_integral hA hF hF' hv hw α ξ hπ,
      ← (measurePreserving_prod_add (volume : Measure (normalVectors A)) volume).integral_comp
        (MeasurableEquiv.shearAddRight _).measurableEmbedding]
    simp only [hpt, H]
    rw [integral_const_mul]
    ring
  have : ((volume : Measure (Coord n)).prod
      (volume : Measure (normalVectors A))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : ((volume : Measure V).prod (volume : Measure (normalVectors A))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (((volume : Measure (Coord n)).prod (volume : Measure (normalVectors A))).prod
      (volume : Measure (normalVectors A))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨-, hint₃, -⟩ := exists_integral_comp_linearEquiv
    (((volume : Measure (Coord n)).prod (volume : Measure (normalVectors A))).prod
      (volume : Measure (normalVectors A))) ((volume : Measure V).prod volume)
    (T.prodCongr (ContinuousLinearEquiv.refl ℝ (normalVectors A)))
  have hH₀ : Integrable (fun x : (Coord n × normalVectors A) × normalVectors A => G (T x.1, x.2))
      ((volume.prod volume).prod volume) := hint₃ G hG
  have hassoc := measurePreserving_prodAssoc (volume : Measure (Coord n))
    (volume : Measure (normalVectors A)) (volume : Measure (normalVectors A))
  have hH : Integrable H (volume.prod (volume.prod volume)) :=
    (hassoc.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1 hH₀
  have hend : ∀ Z, ∫ a, G (a, Z) = compositionConstant V / m * ((-1) ^ (n + 1) *
      motionForm A (Z : Coord N) (v.2 - mirror v.1)
        fun i => ((ξ i).1, (ξ i).2.2 - mirror (ξ i).2.1)) := fun Z => by
    refine (integral_seamKernel_coneProduct hA horth hv hw hΦ hL Z (η Z)).trans ?_
    have hz : v.2 - mirror v.1 = (t + s) • normalVector + seamInclusion c := by
      ext i
      induction i using Fin.cases <;> simp [c, u, t, s, add_comm]
    rw [hz, motionForm_apply, show (fun i => (η Z i).2 - mirror (η Z i).1) =
      fun i => (ξ i).2.2 - mirror (ξ i).2.1 - (ξ i).1 (Z : Coord N) from
        funext fun i => by simp only [η]; abel]
    ring
  rw [flatValue, integral_congr_ae (ae_of_all _ hshear), integral_const_mul,
    integral_sub_left_eq_self (fun b => ∫ p, H (b, p) ∂(volume.prod volume)),
    ← integral_prod _ hH, ← hassoc.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding]
  rw [show (fun x => H (MeasurableEquiv.prodAssoc x)) =
      fun x : (Coord n × normalVectors A) × normalVectors A => G (T x.1, x.2) from rfl,
    integral_prod_symm _ hH₀, integral_congr_ae (ae_of_all _ fun Z =>
      (hval₂ fun a => G (a, Z)).trans (congrArg _ (hend Z))), hmass, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have hs : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (k * k' * c₂ * (compositionConstant V / m) *
    ∫ z : normalVectors A, motionForm A (z : Coord N) (v.2 - mirror v.1)
      fun i => ((ξ i).1, (ξ i).2.2 - mirror (ξ i).2.1)) * hs

end QuantisationTheory.BVBFV.CrossPropagator

end
