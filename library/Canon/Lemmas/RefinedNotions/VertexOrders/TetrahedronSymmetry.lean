import Canon.Lemmas.RefinedNotions.VertexOrders.Transpositions
import Mathlib.GroupTheory.Perm.Sign

/-!
# The symmetry of the tetrahedral weight

Paired with coherent states at its sides, the weight of a tetrahedron does not change when its
vertices are renumbered: the dihedral angles and the numbers at the edges of the sides follow the
vertices, and so does the sign.

## Main results

* `RefinedNotions.VertexOrders.orientedAmplitude_perm`
-/

noncomputable section

open Complex Equiv QuantisationTheory.FiveTwo
open scoped Real ComplexConjugate

namespace RefinedNotions.VertexOrders

variable {b : ℂ}

/-- Dihedral angles of a tetrahedron in units of `π`, as a function of the two ends of an edge:
positive, equal on opposite edges and with sum `1` at every vertex. -/
def IsAngle (A : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j k l, [i, j, k, l].Nodup → 0 < A i j ∧ A i j = A j i ∧ A i j = A k l ∧
    A i j + A i k + A i l = 1

/-- The pairing of the weight of a tetrahedron of sign `ε` with coherent states at its sides.  The
numbers `G i j` are those of the side opposite to the vertex `i`, at the edge opposite to `j`. -/
def orientedAmplitude (b : ℂ) (ε : ℤˣ) (A G : Fin 4 → Fin 4 → ℝ) : ℂ :=
  if ε = 1 then amplitude b (A 0 1) (A 1 2) fun i => G i ∘ i.succAbove
  else conj (amplitude b (A 0 1) (A 1 2) fun i => G i ∘ i.succAbove)

theorem orientedAmplitude_neg (b : ℂ) (ε : ℤˣ) (A G : Fin 4 → Fin 4 → ℝ) :
    orientedAmplitude b (-ε) A G = conj (orientedAmplitude b ε A G) := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [orientedAmplitude]

/-- **The symmetry of the tetrahedral weight.** -/
theorem orientedAmplitude_perm (hb : IsParameter b) (σ : Perm (Fin 4)) (ε : ℤˣ)
    {A : Fin 4 → Fin 4 → ℝ} (hA : IsAngle A) (G : Fin 4 → Fin 4 → ℝ) :
    orientedAmplitude b (Perm.sign σ * ε) (fun i j => A (σ⁻¹ i) (σ⁻¹ j))
        (fun i j => G (σ⁻¹ i) (σ⁻¹ j)) = orientedAmplitude b ε A G := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hσ using Submonoid.closure_induction generalizing ε A G with
  | one => simp
  | mul σ τ _ _ h1 h2 =>
    rw [← h2 ε hA G, ← h1 (Perm.sign τ * ε) (A := fun i j => A (τ⁻¹ i) (τ⁻¹ j)) ?_]
    · simp [mul_assoc]
    · intro i j k l h
      exact hA _ _ _ _ (h.map τ⁻¹.injective)
  | mem σ h =>
    obtain ⟨i, rfl⟩ := h
    obtain ⟨ha, -, -, hs⟩ := hA 0 1 2 3 (by decide)
    obtain ⟨ha', -, h02, -⟩ := hA 0 2 1 3 (by decide)
    obtain ⟨hc, h21, h12, -⟩ := hA 1 2 0 3 (by decide)
    have h10 := (hA 0 1 2 3 (by decide)).2.1
    rw [← h12] at hs
    suffices amplitude b (A (swap i.castSucc i.succ 0) (swap i.castSucc i.succ 1))
        (A (swap i.castSucc i.succ 1) (swap i.castSucc i.succ 2)) (fun k => (fun j =>
          G (swap i.castSucc i.succ k) (swap i.castSucc i.succ j)) ∘ k.succAbove) =
        conj (amplitude b (A 0 1) (A 1 2) fun k => G k ∘ k.succAbove) by
      rw [Perm.sign_swap i.castSucc_lt_succ.ne, neg_one_mul, orientedAmplitude_neg, swap_inv]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [orientedAmplitude, this]
    fin_cases i
    · rw [← amplitude_swap_zero_one hb ha (by linarith) hs]
      congr 1
      · exact h10.symm
      · funext k j
        fin_cases k <;> fin_cases j <;> rfl
    · rw [← amplitude_swap_one_two hb ha ha' hc hs]
      congr 1
      · exact h21.symm
      · funext k j
        fin_cases k <;> fin_cases j <;> rfl
    · rw [← amplitude_swap_two_three hb ha ha' hc hs]
      congr 1
      · exact h02.symm
      · funext k j
        fin_cases k <;> fin_cases j <;> rfl

end RefinedNotions.VertexOrders

end
