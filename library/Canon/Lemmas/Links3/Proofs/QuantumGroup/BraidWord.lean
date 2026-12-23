import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Published3.QuantumGroup.BraidAutomorphism

/-!
# The braid automorphism of a word: two versions that agree

A proof in the library has its own automorphism `T_{i₁} ⋯ T_{iₙ}` of its own quantum group of the
root lattice, attached to a word in the index set. The isomorphism `QuantumGroup.Uq.otherEquiv` of
the official quantum group with that one carries the official automorphism of the word to it.

## Main results

In the namespace `Published3.Links.BraidWord`:

* `otherEquiv_braidAut`: the automorphism `T_i` of an index.
* `otherEquiv_braidWordAut`: the automorphism `T_{i₁} ⋯ T_{iₙ}` of a word.
-/

noncomputable section

open Published3.QuantumGroup
open QuantumGroup (CartanDatum Uq)

namespace Published3.Links.BraidWord

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The symmetry of the proof, read in the official quantum group, has Lusztig's values on the
generators. -/
theorem isBraidAut_braidEquiv (i : I) :
    IsBraidAut i (((Uq.otherEquiv C q).trans (Canon.QuantumGroup.braidEquiv C.toOther
      (fun n hn => hq n hn.ne') i)).trans (Uq.otherEquiv C q).symm) := by
  refine ⟨fun γ => ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    simp only [AlgEquiv.trans_apply] <;> rw [AlgEquiv.symm_apply_eq]
  · rw [Uq.otherEquiv_K, Uq.otherEquiv_K, Canon.QuantumGroup.braidEquiv_K]
    exact congrArg _ (C.simpleReflection_toOther_apply i γ)
  · rw [Uq.otherEquiv_E, Canon.QuantumGroup.braidEquiv_E, Canon.QuantumGroup.braidE_self, map_neg,
      map_mul, Uq.otherEquiv_F, Uq.otherEquiv_K]
  · rw [Uq.otherEquiv_F, Canon.QuantumGroup.braidEquiv_F, Canon.QuantumGroup.braidF_self, map_neg,
      map_mul, Uq.otherEquiv_E, Uq.otherEquiv_K, Finsupp.single_neg]
  · rw [Uq.otherEquiv_E, Canon.QuantumGroup.braidEquiv_E, Canon.QuantumGroup.braidE,
      Canon.RootDatum.braidLift, FreeAlgebra.lift_ι_apply, map_sum]
    simp only [Sum.elim_inl, if_neg hj, map_sum, map_smul, map_mul, map_pow,
      RootVector.otherEquiv_dividedPower, Uq.otherEquiv_E]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [C.toOther_a, C.toOther_d, div_eq_mul_inv, mul_inv]
    ring
  · rw [Uq.otherEquiv_F, Canon.QuantumGroup.braidEquiv_F, Canon.QuantumGroup.braidF,
      Canon.RootDatum.braidLift, FreeAlgebra.lift_ι_apply, map_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, if_neg hj, map_sum, map_smul, map_mul, map_pow,
      RootVector.otherEquiv_dividedPower, Uq.otherEquiv_F]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [C.toOther_a, C.toOther_d, div_eq_mul_inv, mul_inv]
    ring

variable [Fintype I] (hC : C.IsFiniteType)

/-- The isomorphism of the two quantum groups of the root lattice carries Lusztig's automorphism
`T_i` to the symmetry of the proof. -/
theorem otherEquiv_braidAut (i : I) (x : Uq k q (QuantumGroup.RootDatum.rootLattice C)) :
    Uq.otherEquiv C q (braidAut k q hC hq i x) =
      Canon.QuantumGroup.braidEquiv C.toOther (fun n hn => hq n hn.ne') i
        (Uq.otherEquiv C q x) := by
  rw [braidAut, (existsUnique_isBraidAut hC hq i).unique
    (existsUnique_isBraidAut hC hq i).choose_spec.1 (isBraidAut_braidEquiv hq i)]
  exact AlgEquiv.apply_symm_apply _ _

/-- **Braid automorphism of a word.** The isomorphism of the two quantum groups of the root lattice
carries the official automorphism `T_{i₁} ⋯ T_{iₙ}` of a word to the one of the proof. -/
theorem otherEquiv_braidWordAut (w : List I)
    (x : Uq k q (QuantumGroup.RootDatum.rootLattice C)) :
    Uq.otherEquiv C q (braidWordAut k q hC hq w x) =
      Canon.QuantumGroup.braidWordEquiv C.toOther (fun n hn => hq n hn.ne') w
        (Uq.otherEquiv C q x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Canon.QuantumGroup.braidWordEquiv_cons, ← ih, ← otherEquiv_braidAut hq hC]
    rfl

end Published3.Links.BraidWord
