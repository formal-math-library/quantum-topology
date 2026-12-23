/-
The integrals of a 3-2 move, reduced to the local five-term identity.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Slice
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shaped 3-2 moves

If the weights are multiplied by a function of the variables of the faces off the new edge, a
local five-term identity with constant `c` gives the two integrals of a shaped 3-2 move the ratio
`c`, by Fubini in the coordinate of the inner face left free.

## Main results

* `QuantumTeichmuller.ThreeTwoData.integral_integrand_eq`
* `QuantumTeichmuller.OrderedTriangulation.Shape.IsThreeTwoMove.exists_data`
-/

noncomputable section

open MeasureTheory Complex
open scoped Real SchwartzMap

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

namespace ThreeTwoData

variable (D : ThreeTwoData X Y B)

/-- The weight of the tetrahedron of `X` omitting `r`, at values of the five-point
configuration. -/
def weightThree (α : X.Shape) (b : ℂ) (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q})
    (Z : Fin 5 → Fin 5 → ℝ) : ℂ :=
  tetrahedralFactor b (X.sign (D.u (.inl r))) (α.angle (D.u (.inl r)) 0 / π)
    (α.angle (D.u (.inl r)) 2 / π) fun k => Z r.1 (r.1.succAbove k)

/-- The weight of the tetrahedron of `Y` omitting `r`. -/
def weightTwo (β : Y.Shape) (b : ℂ) (r : {r : Fin 5 // r = D.p ∨ r = D.q})
    (Z : Fin 5 → Fin 5 → ℝ) : ℂ :=
  tetrahedralFactor b (Y.sign (D.v (.inl r))) (β.angle (D.v (.inl r)) 0 / π)
    (β.angle (D.v (.inl r)) 2 / π) fun k => Z r.1 (r.1.succAbove k)

/-- The product of the weights of the other tetrahedra. -/
def weightRest (α : X.Shape) (b : ℂ) (x : X.Face → ℝ) : ℂ :=
  ∏ o : D.Rest, tetrahedralFactor b (X.sign (D.u (.inr o))) (α.angle (D.u (.inr o)) 0 / π)
    (α.angle (D.u (.inr o)) 2 / π) fun i => x (X.face (D.u (.inr o)) i)

/-- The local five-term identity with constant `c`. -/
def IsFiveTerm (α : X.Shape) (β : Y.Shape) (b c : ℂ) : Prop :=
  ∀ (Z : Fin 5 → Fin 5 → ℝ) (Z' : ℝ → Fin 5 → Fin 5 → ℝ),
    (∀ i j, Z i j = Z j i) → (∀ t i j, Z' t i j = Z' t j i) →
    (∀ t, ∀ r ∈ [D.a, D.a', D.a''], ∀ s ∈ [D.p, D.q], Z' t r s = Z r s) →
    (∀ t, Z' t D.a' D.a'' = t) → (∀ r ∈ [D.p, D.q], fiveForm r Z = 0) →
    (∀ t, ∀ r ∈ [D.a, D.a', D.a''], fiveForm r (Z' t) = 0) →
    ∫ t, D.weightThree α b ⟨D.a, D.mem_a⟩ (Z' t) * D.weightThree α b ⟨D.a', D.mem_a'⟩ (Z' t) *
        D.weightThree α b ⟨D.a'', D.mem_a''⟩ (Z' t) =
      c * (D.weightTwo β b ⟨D.p, Or.inl rfl⟩ Z * D.weightTwo β b ⟨D.q, Or.inr rfl⟩ Z)

/-- A product over the three tetrahedra. -/
theorem prod_three (g : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} → ℂ) :
    ∏ r, g r = g ⟨D.a, D.mem_a⟩ * g ⟨D.a', D.mem_a'⟩ * g ⟨D.a'', D.mem_a''⟩ := by
  have hu : (Finset.univ : Finset {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}) =
      {⟨D.a, D.mem_a⟩, ⟨D.a', D.mem_a'⟩, ⟨D.a'', D.mem_a''⟩} := by
    ext r
    rcases (D.mem_iff r.1).1 r.2 with h | h | h <;> simp [Subtype.ext_iff, h]
  rw [hu, Finset.prod_insert (by
      simp [D.a_lt.ne, (D.a_lt.trans D.a'_lt).ne]),
    Finset.prod_pair (by simp [D.a'_lt.ne]), mul_assoc]

theorem prod_two (g : {r : Fin 5 // r = D.p ∨ r = D.q} → ℂ) :
    ∏ r, g r = g ⟨D.p, Or.inl rfl⟩ * g ⟨D.q, Or.inr rfl⟩ := by
  have hu : (Finset.univ : Finset {r : Fin 5 // r = D.p ∨ r = D.q}) =
      {⟨D.p, Or.inl rfl⟩, ⟨D.q, Or.inr rfl⟩} := by
    ext r
    rcases r.2 with h | h <;> simp [Subtype.ext_iff, h]
  rw [hu, Finset.prod_pair (by simp [D.pq_lt.ne])]

/-- A sum over the three tetrahedra. -/
theorem sum_three (g : Fin 5 → ℝ) :
    ∑ r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}, g r.1 = g D.a + g D.a' + g D.a'' := by
  rw [← Finset.sum_subtype {D.a, D.a', D.a''} (fun r => by simp [D.mem_iff]) g,
    Finset.sum_insert (by simp [D.a_lt.ne, (D.a_lt.trans D.a'_lt).ne]),
    Finset.sum_pair D.a'_lt.ne, add_assoc]

/-- A sum over the two tetrahedra. -/
theorem sum_two (g : Fin 5 → ℝ) :
    ∑ r : {r : Fin 5 // r = D.p ∨ r = D.q}, g r.1 = g D.p + g D.q := by
  rw [← Finset.sum_subtype {D.p, D.q} (fun r => by simp) g, Finset.sum_pair D.pq_lt.ne]

theorem integrand_three (α : X.Shape) (b : ℂ) (x : X.Face → ℝ) :
    α.integrand b x = D.weightThree α b ⟨D.a, D.mem_a⟩ (D.valueThree x) *
      D.weightThree α b ⟨D.a', D.mem_a'⟩ (D.valueThree x) *
      D.weightThree α b ⟨D.a'', D.mem_a''⟩ (D.valueThree x) * D.weightRest α b x := by
  rw [Shape.integrand, ← D.u.prod_comp, Fintype.prod_sum_type, weightRest,
    ← D.prod_three fun r => D.weightThree α b r (D.valueThree x)]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [weightThree, D.valueThree_of_mem x r.2, sidePos_succAbove]

theorem integrand_two {α : X.Shape} {β : Y.Shape}
    (hang : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o))) (b : ℂ) {x : X.Face → ℝ}
    {y : Y.Face → ℝ} (h : D.Agree x y) :
    β.integrand b y = D.weightTwo β b ⟨D.p, Or.inl rfl⟩ (D.valueTwo y) *
      D.weightTwo β b ⟨D.q, Or.inr rfl⟩ (D.valueTwo y) * D.weightRest α b x := by
  rw [Shape.integrand, ← D.v.prod_comp, Fintype.prod_sum_type, weightRest,
    ← D.prod_two fun r => D.weightTwo β b r (D.valueTwo y)]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    simp only [weightTwo, D.valueTwo_of_mem y r.2, sidePos_succAbove]
  · refine Finset.prod_congr rfl fun o _ => ?_
    simp only [D.sign_rest, hang, h.rest D]

/-- The weights of the other tetrahedra depend on the outer values only. -/
theorem weightRest_congr (α : X.Shape) (b : ℂ) {x x' : X.Face → ℝ} {y : Y.Face → ℝ}
    (h : D.Agree x y) (h' : D.Agree x' y) : D.weightRest α b x = D.weightRest α b x' := by
  simp only [weightRest, h.rest D, h'.rest D]

/-- **The 3-2 move off the edge `34`**, for weights times a function of the outer faces. -/
theorem integral_integrand_eq (h34 : ¬(D.p = 3 ∧ D.q = 4)) {α : X.Shape} {β : Y.Shape} {b c : ℂ}
    (hang : ∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o)))
    (hfive : D.IsFiveTerm α β b c) (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) (F : (D.Outer → ℝ) → ℂ)
    (hα : Integrable (fun x => α.integrand b x * F fun o => x o.1) X.constraintMeasure)
    (hβ : Integrable (fun y => β.integrand b y * F fun o => y (D.outerTwo o))
      Y.constraintMeasure) :
    ∫ x, α.integrand b x * F (fun o => x o.1) ∂X.constraintMeasure =
      c * ∫ y, β.integrand b y * F (fun o => y (D.outerTwo o)) ∂Y.constraintMeasure := by
  obtain ⟨μ', hμ'⟩ := exists_isSliceMeasure (D.sharedForms_surjective hX)
  have := hμ'.sfinite
  obtain ⟨j, j1, j2, j3, jμ⟩ := D.exists_sliceThree hX hμ'
  obtain ⟨i, i1, i2, iμ⟩ := D.exists_sliceTwo h34 hX hY hμ'
  have hj : AEMeasurable j (μ'.prod volume) :=
    j.continuous_of_finiteDimensional.measurable.aemeasurable
  have hi : AEMeasurable i μ' := i.continuous_of_finiteDimensional.measurable.aemeasurable
  rw [jμ] at hα ⊢
  rw [iμ] at hβ ⊢
  have hint : Integrable (fun z => α.integrand b (j z) * F fun o => j z o.1) (μ'.prod volume) :=
    (integrable_map_measure hα.aestronglyMeasurable hj).1 hα
  rw [integral_map hj hα.aestronglyMeasurable, integral_map hi hβ.aestronglyMeasurable,
    ← integral_const_mul, integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hμ'.ae_eq_zero] with o ho
  have hag : ∀ t, D.Agree (j (o, t)) (i o) := fun t k => by rw [j1, i1]
  have hrest : ∀ t, D.weightRest α b (j (o, t)) = D.weightRest α b (j (o, 0)) := fun t =>
    D.weightRest_congr α b (hag t) (hag 0)
  refine ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
    (fun t => α.integrand b (j (o, t)) * F fun k => j (o, t) k.1)).symm.trans ?_
  set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have key := hfive (D.value (j (o, 0)) (i o)) (fun t => D.value (j (o, e t)) (i o))
    ((hag 0).value_symm D) (fun t => (hag (e t)).value_symm D) ?_ ?_ ?_ ?_
  · simp only [j1, i1, D.integrand_three, D.integrand_two hang b (hag 0), hrest]
    rw [integral_mul_const, integral_mul_const]
    have e3 : ∀ t (r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q}),
        D.weightThree α b r (D.valueThree (j (o, e t))) =
          D.weightThree α b r (D.value (j (o, e t)) (i o)) := fun t r => by
      simp only [weightThree, ThreeTwoData.value, if_pos r.2]
    have e2 : ∀ (r : {r : Fin 5 // r = D.p ∨ r = D.q}),
        D.weightTwo β b r (D.valueTwo (i o)) =
          D.weightTwo β b r (D.value (j (o, 0)) (i o)) := fun r => by
      simp only [weightTwo, ThreeTwoData.value,
        if_neg (show ¬(r.1 ≠ D.p ∧ r.1 ≠ D.q) by have := r.2; tauto)]
    simp only [e3, e2, key]
    ring
  · intro t r hr s hs
    have hr' : r ≠ D.p ∧ r ≠ D.q := (D.mem_iff r).2 (by simpa using hr)
    have hs' : s = D.p ∨ s = D.q := by simpa using hs
    simp only [ThreeTwoData.value, if_pos hr']
    rw [(hag (e t)).value D hr' hs', (hag 0).value D hr' hs']
  · intro t
    simp only [ThreeTwoData.value, if_pos D.mem_a', j2]
    rfl
  · intro r hr
    have hr' : r = D.p ∨ r = D.q := by simpa using hr
    rw [D.fiveForm_value_two _ _ hr', ← D.faceForms_two _ hr', i2 o ho]
    rfl
  · intro t r hr
    have hr' : r ≠ D.p ∧ r ≠ D.q := (D.mem_iff r).2 (by simpa using hr)
    rw [D.fiveForm_value_three _ _ hr', ← D.faceForms_three _ hr', j3 o _ ho]
    rfl

end ThreeTwoData

/-- The combinatorics of a 3-2 move. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMove.exists_data {α : X.Shape} {β : Y.Shape}
    {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMove β ℓ ℓ' B) :
    ∃ (D : ThreeTwoData X Y B) (σ : ℤˣ),
      (∀ r, X.sign (D.u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ)) ∧
      (∀ r, Y.sign (D.v (.inl r)) = σ * (-1) ^ (r.1 : ℕ)) ∧
      (∀ o, β.angle (D.v (.inr o)) = α.angle (D.u (.inr o))) ∧
      ∑ r, fiveAngle r.1 D.p D.q (α.angle (D.u (.inl r))) = 2 * π ∧
      (∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {D.p, D.q} →
        ∑ r, fiveAngle r.1 i j (α.angle (D.u (.inl r))) =
          ∑ r, fiveAngle r.1 i j (β.angle (D.v (.inl r)))) ∧
      ℓ' = ℓ - (6 * π)⁻¹ * ∑ r,
        fiveAngle r.1 D.p D.q (X.cyclicDiff (D.u (.inl r)) (α.angle (D.u (.inl r)))) := by
  obtain ⟨Rest, p, q, σ, u, v, hpq, hsX, hsY, hrest, hgX, hgY, hcorr, hB, h2π, hedge, hlev⟩ := h
  obtain ⟨a, a', a'', ha, ha', hmem⟩ := exists_three_of_two hpq
  exact ⟨⟨Rest, p, q, a, a', a'', u, v, hpq, ha, ha', hmem, fun o => (hrest o).1, hgX, hgY,
    hcorr, hB⟩, σ, hsX, hsY, fun o => (hrest o).2, h2π, hedge, hlev⟩

end QuantumTeichmuller

end
