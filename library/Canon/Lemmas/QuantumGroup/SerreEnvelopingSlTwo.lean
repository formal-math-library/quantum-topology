/-
Powers of e in the enveloping algebra of sl(2).
-/
import Canon.QuantumGroup.SerreEnveloping
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.QuantumGroup.CartanExamples
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Powers of `e` in `U(𝔰𝔩₂)`

The module of highest weight `2` of `𝔰𝔩₂` shows that in `U(𝔰𝔩₂)` the square of `e` is not zero
and that its cube is not `e`.
-/

noncomputable section

namespace QuantumGroup.CartanDatum.Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In `U(𝔰𝔩₂)` the square of `e` is not zero and its cube is not `e`. -/
theorem e_sq_ne_zero_and_e_pow_three_ne :
    e (typeA 1) 0 ^ 2 ≠ 0 ∧ e (typeA 1) 0 ^ 3 ≠ e (typeA 1) 0 := by
  have h2 : ∀ i j, (typeA 1).cartan i j = 2 := fun i j => Gauge.cartanA_one_apply i j
  obtain ⟨φ, hφ, -, hE, -⟩ := CartanMatrix.exists_serre_lift (typeA 1).cartan
    (fun _ => (!![2, 0, 0; 0, 0, 0; 0, 0, -2] : Matrix (Fin 3) (Fin 3) ℂ))
    (fun _ => !![0, 1, 0; 0, 0, 1; 0, 0, 0]) (fun _ => !![0, 0, 0; 2, 0, 0; 0, 2, 0])
    (fun i j => sub_self _)
    (fun i j => by
      rw [if_pos (Subsingleton.elim i j)]
      ext a b; fin_cases a <;> fin_cases b <;> simp)
    (fun i j => by rw [h2]; ext a b; fin_cases a <;> fin_cases b <;> simp)
    (fun i j => by rw [h2]; ext a b; fin_cases a <;> fin_cases b <;> simp)
    (fun i j => by rw [h2]; simp) (fun i j => by rw [h2]; simp)
  let ψ : Matrix.ToLieAlgebra ℂ (typeA 1).cartan →ₗ⁅ℂ⁆ Matrix (Fin 3) (Fin 3) ℂ :=
    { φ with map_lie' := fun {x y} => (hφ x y).trans (Ring.lie_def _ _).symm }
  let Ψ : (typeA 1).Enveloping →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
    UniversalEnvelopingAlgebra.lift ℂ ψ
  have he : Ψ (e (typeA 1) 0) = !![0, 1, 0; 0, 0, 1; 0, 0, 0] :=
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ ψ _).trans (hE 0)
  constructor <;> intro h
  · simpa [he, pow_two] using congrArg (fun u => Ψ u 0 2) h
  · simpa [he, pow_succ] using congrArg (fun u => Ψ u 0 1) h

end QuantumGroup.CartanDatum.Enveloping

end
