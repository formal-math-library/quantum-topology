/-
The pull-back functor of the quantum Frobenius homomorphism is linear.
-/
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Linear
import Canon.QuantumGroup.FrobeniusPullback

/-!
# The linear functor `Fr^* : Rep(G) → Rep_q(G)`

Restriction along the quantum Frobenius homomorphism does not change the linear maps, so it is a
linear functor.
-/

open CategoryTheory

noncomputable section

namespace QuantumGroup.ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)

instance additive_frobeniusPullback : (frobeniusPullback hq).Additive :=
  ⟨rfl⟩

instance linear_frobeniusPullback : (frobeniusPullback hq).Linear ℂ :=
  ⟨fun _ _ => rfl⟩

end QuantumGroup.ReductiveDatum

end
