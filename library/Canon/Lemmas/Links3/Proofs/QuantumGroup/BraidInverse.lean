import Canon.Lemmas.Links3.Proofs.QuantumGroup.BraidWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.SimpleQuasiR

/-!
# The inverse of a braid automorphism

The proof that the braid group acts uses `Canon.QuantumGroup.braidSymmHom`, the inverse of Lusztig's
automorphism `T_i` of the quantum group of the root lattice, as an endomorphism. For a Cartan datum
of finite type it is the inverse of the official automorphism `Published3.QuantumGroup.braidAut`,
along the isomorphism of the two quantum groups that keeps the generators.
-/

open QuantumGroup (CartanDatum Uq)

namespace Published3.Links

/-- **The inverse braid automorphism.** For a Cartan datum of finite type and `q` not a root of
unity, the isomorphism of the quantum groups carries the inverse of the official automorphism `T_i`
to the endomorphism of the proof. -/
theorem braidAut_symm_agreement {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k]
    {q : kˣ} (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (x : Uq k q (QuantumGroup.RootDatum.rootLattice C)) :
    Uq.otherEquiv C q ((QuantumGroup.braidAut k q hC hq i).symm x) =
      Canon.QuantumGroup.braidSymmHom (D := C.toOther) (fun n hn => hq n hn.ne') i
        (Uq.otherEquiv C q x) := by
  refine (AlgEquiv.eq_symm_apply _).2 ?_
  rw [← BraidWord.otherEquiv_braidAut hq hC, AlgEquiv.apply_symm_apply]

end Published3.Links
