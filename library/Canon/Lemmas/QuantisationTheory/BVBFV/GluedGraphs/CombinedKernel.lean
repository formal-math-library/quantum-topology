/-
Forms on the complex of a space, combined along a reduction.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Space
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorFacts

/-!
# Combined forms on the complex of a reduced space

Along a reduction with a kernel, forms on the complex of a space of residual fields give forms on
the complex of the reduced space: the combinations of the representatives, and the propagator with
the sum of the products at neighbouring coordinates added.

## Main results

* `QuantisationTheory.BVBFV.IsComplexForms.combined`: such forms are forms on the reduced complex.
* `QuantisationTheory.BVBFV.IsComplexForms.exists_combined`: they exist.
-/

open Set
open scoped Manifold ContDiff Classical
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {K : W.Res → W.Res → ℝ}

/-- A product of one factor, read on vectors of a renamed index. -/
theorem wedgeValue_singleton_eq_dite {p q : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨p, a⟩] v = if h : p = q then a (v ∘ Fin.cast h) else 0 := by
  split
  next h =>
    subst h
    exact wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) a v
  next h => exact wedgeValue_singleton_of_ne h a v

/-- The combinations of the forms of the `A`-fields as sums of products of one factor. -/
theorem sum_dite_eq_sum_wedgeValue {κ : Type} [Fintype κ] {d : κ → ℕ} {p : ℕ} (v : κ → ℝ)
    (ζ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (d r)]→L[ℝ] ℝ) (x : P.M)
    (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ r, if h : d r = p then v r * ζ r x (w ∘ Fin.cast h) else 0) =
      ∑ r, v r * wedgeValue [⟨d r, ζ r x⟩] w :=
  Finset.sum_congr rfl fun r _ => by
    refine Eq.trans ?_ (congrArg (v r * ·) (wedgeValue_singleton_eq_dite (ζ r x) w)).symm
    by_cases h : d r = p
    · rw [dif_pos h, dif_pos h]
      rfl
    · rw [dif_neg h, dif_neg h, mul_zero]

/-- The combinations of the forms of the `B`-fields as sums of products of one factor. -/
theorem sum_dite_eq_sum_wedgeValue_dual {v : W.Res → ℝ} {p : ℕ} (hp : p ≤ n + 1)
    (ζ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)
    (x : P.M) (w : Fin (n + 1 - p) → EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ r, if h : W.deg r = p then v r * ζ r x (w ∘ Fin.cast (by rw [h])) else 0) =
      ∑ r, v r * wedgeValue [⟨n + 1 - W.deg r, ζ r x⟩] w :=
  Finset.sum_congr rfl fun r _ => by
    have := W.deg_le r
    refine Eq.trans ?_ (congrArg (v r * ·) (wedgeValue_singleton_eq_dite (ζ r x) w)).symm
    by_cases h : W.deg r = p
    · rw [dif_pos h, dif_pos (by rw [h])]
      rfl
    · rw [dif_neg h, dif_neg (by omega), mul_zero]

/-- A form with the values of a combination is the combination. -/
theorem eq_combination {s : Set P.N} {R : Type} [Fintype R] {deg : R → ℕ}
    (ζ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (deg r)) {p : ℕ} {v : R → ℝ}
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}
    (hθ : ∀ x (w : Fin p → EuclideanSpace ℝ (Fin (n + 1))),
      θ x w = ∑ r, v r * wedgeValue [⟨deg r, (ζ r).1 x⟩] w) :
    θ = (combination ζ p v).1 :=
  funext fun x => ContinuousAlternatingMap.ext fun w =>
    (hθ x w).trans (combination_apply ζ p v x w).symm

namespace IsComplexForms

variable {η : P.PairForm n}
  {χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
  (h : IsComplexForms W η χ χd)
  {μ : P.PairForm n}
  {χ' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ}
  {χd' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ}

include h in
/-- The sum of the products at neighbouring coordinates of forms on the complex. -/
theorem eq_neighbourSum
    (hμ : ∀ p : P.M × P.M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
      μ p u = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
        crossValue (χ s.1.1 p.1) (χd s.1.2 p.2) u) :
    μ = neighbourSum W K (fun r => ⟨χ r, h.chi_mem r⟩) (fun r => ⟨χd r, h.chiDual_mem r⟩) :=
  funext fun p => by
    ext u
    refine (hμ p u).trans (Eq.symm ?_)
    exact productSum_apply (fun s : NeighbourPair W => K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1))
      (fun s => ⟨χ s.1.1, h.chi_mem s.1.1⟩) (fun s => ⟨χd s.1.2, h.chiDual_mem s.1.2⟩) n p u

include h in
/-- **Combined forms are forms on the complex of the reduced space.** -/
theorem combined (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K)
    (hμ : ∀ p : P.M × P.M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
        (Fin (n + 1)),
      μ p u = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
        crossValue (χ s.1.1 p.1) (χd s.1.2 p.2) u)
    (hχ' : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if e : W.deg r = W'.deg t then
        M true t r * χ r x (v ∘ Fin.cast e) else 0)
    (hχd' : ∀ (t : W'.Res) (x : P.M)
        (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χd' t x v = ∑ r, if e : W.deg r = W'.deg t then
        M false t r * χd r x (v ∘ Fin.cast (by rw [e])) else 0) :
    IsComplexForms (reducedSpace hM hK) (η + μ) χ' χd' := by
  have hA : ∀ t x (w : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x w = ∑ r, M true t r * wedgeValue [⟨W.deg r, χ r x⟩] w :=
    fun t x w => (hχ' t x w).trans (sum_dite_eq_sum_wedgeValue _ χ x w)
  have hB : ∀ t x (w : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χd' t x w = ∑ r, M false t r * wedgeValue [⟨n + 1 - W.deg r, χd r x⟩] w :=
    fun t x w => (hχd' t x w).trans (sum_dite_eq_sum_wedgeValue_dual (W'.deg_le t) χd x w)
  have hB₀ : ∀ t r, n + 1 - W.deg r ≠ n + 1 - W'.deg t → M false t r = 0 :=
    fun t r hr => hM.1 false t r fun e => hr (by rw [e])
  let A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r) :=
    fun r => ⟨χ r, h.chi_mem r⟩
  let B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r) :=
    fun r => ⟨χd r, h.chiDual_mem r⟩
  have eA := fun t => eq_combination A (hA t)
  have eB := fun t => eq_combination B (hB t)
  have hμ' := h.eq_neighbourSum hμ
  have hmem := productSum_mem (fun s : NeighbourPair W =>
      K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1))
    (fun s => (⟨χ s.1.1, h.chi_mem s.1.1⟩ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart
      (W.deg s.1.1))) (fun s => ⟨χd s.1.2, h.chiDual_mem s.1.2⟩) n
  constructor
  · show IsRegular P univ (η + μ - (W.propagator + kernelShift W K))
    rw [add_sub_add_comm, hμ']
    exact h.isRegular_sub.add ((isRegular_of_mem_pairForms hmem).sub
      (isRegular_of_mem_pairForms (productSum_mem _ _ _ n)))
  · exact fun t => (eA t).symm ▸ (combination A _ _).2
  · exact fun t => (eB t).symm ▸ (combination B _ _).2
  · intro t x w
    rw [eA t, extDeriv_combination A (D := W.differential) h.extDeriv_chi (hM.1 true t)]
    refine (combination_apply A _ _ x w).trans ?_
    show _ = ∑ u, W'.differential t u * wedgeValue [⟨W'.deg u, χ' u x⟩] w
    simp only [hM.2.2.1, wedgeValue_combination (hM.1 true _) χ (hA _), Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro t x w
    rw [eB t, extDeriv_combination B
      (D := fun s r => (-1) ^ (n + 1 + W.deg r) * W.differential r s) h.extDeriv_chiDual (hB₀ t)]
    refine (combination_apply B _ _ x w).trans ?_
    show _ = ∑ u, (-1) ^ (n + 1 + W'.deg u) * W'.differential u t *
      wedgeValue [⟨n + 1 - W'.deg u, χd' u x⟩] w
    simp only [wedgeValue_combination (hB₀ _) χd (hB _), Finset.mul_sum]
    rw [Finset.sum_comm (γ := W'.Res)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [← mul_assoc, ← Finset.sum_mul]
    refine congrArg (· * _) ?_
    simp only [mul_comm (M false t _), mul_assoc, ← Finset.mul_sum]
    simp only [mul_comm (W.differential r _), hM.2.2.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases e : W.deg r = W'.deg u
    · rw [e]
    · simp [hM.1 false u r e]
  · intro x hx w
    rw [hμ', Manifold.extDeriv_add_apply
      ((h.smooth_eta.contDiffWithinAt x hx).differentiableWithinAt (by simp))
      (((isSmoothOnTwoPoints_of_isSmoothForm (isSmoothForm_productSum _ _ _ n)).contDiffWithinAt x
        hx).differentiableWithinAt (by simp))]
    refine Eq.trans ?_ (extDeriv_neighbourSum hM hK (A := fun r => ⟨χ r, h.chi_mem r⟩)
      (B := fun r => ⟨χd r, h.chiDual_mem r⟩) h.extDeriv_chi h.extDeriv_chiDual hA hB x w)
    exact congrArg (· + _) (h.extDeriv_eta x hx w)

include h in
/-- **There are combined forms on the complex of the reduced space.** -/
theorem exists_combined (hM : IsResidualReduction W W' M) (hK : IsReducedKernel W W' M K) :
    ∃ (μ : P.PairForm n)
      (χ' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ)
      (χd' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ),
      (∀ p : P.M × P.M, ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ
          (Fin (n + 1)),
        μ p u = ∑ s : NeighbourPair W, K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1) *
          crossValue (χ s.1.1 p.1) (χd s.1.2 p.2) u) ∧
      (∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χ' t x v = ∑ r, if e : W.deg r = W'.deg t then
          M true t r * χ r x (v ∘ Fin.cast e) else 0) ∧
      (∀ (t : W'.Res) (x : P.M) (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
        χd' t x v = ∑ r, if e : W.deg r = W'.deg t then
          M false t r * χd r x (v ∘ Fin.cast (by rw [e])) else 0) ∧
      IsComplexForms (reducedSpace hM hK) (η + μ) χ' χd' := by
  let μ₀ := neighbourSum W K (fun r => ⟨χ r, h.chi_mem r⟩) (fun r => ⟨χd r, h.chiDual_mem r⟩)
  let A' := fun t => ∑ r, M true t r • degreeCast (W'.deg t) (χ r)
  let B' := fun t => ∑ r, M false t r • degreeCast (n + 1 - W'.deg t) (χd r)
  have h₀ := fun p u => productSum_apply (fun s : NeighbourPair W =>
      K s.1.1 s.1.2 * (-1) ^ (W.deg s.1.1 + 1))
    (fun s => (⟨χ s.1.1, h.chi_mem s.1.1⟩ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart
      (W.deg s.1.1))) (fun s => ⟨χd s.1.2, h.chiDual_mem s.1.2⟩) n p u
  have h₁ : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      A' t x v = ∑ r, if e : W.deg r = W'.deg t then
        M true t r * χ r x (v ∘ Fin.cast e) else 0 := fun t x v =>
    ((map_sum (formEval x v) _ _).trans (Finset.sum_congr rfl fun r _ =>
      congrArg (M true t r * ·) (degreeCast_apply (χ r) x v))).trans
        (sum_dite_eq_sum_wedgeValue _ χ x v).symm
  have h₂ : ∀ (t : W'.Res) (x : P.M)
      (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      B' t x v = ∑ r, if e : W.deg r = W'.deg t then
        M false t r * χd r x (v ∘ Fin.cast (by rw [e])) else 0 := fun t x v =>
    ((map_sum (formEval x v) _ _).trans (Finset.sum_congr rfl fun r _ =>
      congrArg (M false t r * ·) (degreeCast_apply (χd r) x v))).trans
        (sum_dite_eq_sum_wedgeValue_dual (W'.deg_le t) χd x v).symm
  exact ⟨μ₀, A', B', h₀, h₁, h₂, h.combined hM hK h₀ h₁ h₂⟩

end IsComplexForms

end QuantisationTheory.BVBFV

end
