import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Adjoint
import Canon.Published3.Nichols.BraidedAdjoint
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# The braided adjoint action on the free algebra

The proofs on pointed Hopf algebras have the braided adjoint action of a generator of the free
algebra and its iterates on another generator.  These are the official ones.

## Main results

* `Published3.Links.BraidedAdjoint.adL_eq`: the action.
* `Published3.Links.BraidedAdjoint.adString_eq`: its iterates.
-/

open GarsideBaxter.FiniteGeneration.Pointed

namespace Published3.Links.BraidedAdjoint

variable {k ι : Type*} [Field k]

/-- **The braided adjoint action** of a generator. -/
theorem adL_eq (q : ι → ι → kˣ) (i : ι) :
    adL (fun i j => (q i j : k)) i = Nichols.braidedAdjoint q i :=
  rfl

/-- **The iterated braided adjoint action** of a generator on another one is the iterated
q-commutator of the two generators. -/
theorem adString_eq (q : ι → ι → k) (i j : ι) (n : ℕ) :
    adString q i j n = QuantumGroup.iteratedQCommutator (q i i) (q i j) (FreeAlgebra.ι k i)
      (FreeAlgebra.ι k j) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [adString, adL_apply, scaleHom_adString, ih, smul_mul_assoc, mul_comm (q i i ^ n)]
    rfl

end Published3.Links.BraidedAdjoint
