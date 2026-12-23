import Canon.Lemmas.Links3.Proofs.QuantumGroup.SingularVector
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Separation
import Canon.Published3.QuantumGroup.DominantGenerator

/-!
# The highest weight generator of the module of a dominant weight

A proof in the library uses the class of the generator of the Verma module in the module of a
dominant weight. It is the official highest weight generator, under the isomorphism of the module
of the proof and the official one.
-/

open QuantumGroup

namespace Published3.Links

variable {I : Type*} {k : Type*} [Field k]

/-- **The highest weight generator.** For every dominant weight `l` there is exactly one linear
isomorphism of the official module and the module of the proof that respects the action of the
quantum group and carries the official generator to the generator of the proof. -/
theorem existsUnique_map_dominantGenerator (C : CartanDatum I) (q : kˣ) (l : I → ℤ)
    (hl : (RootDatum.rootLattice C).IsDominant (C.weight l)) :
    ∃! f : QuantumGroup.DominantModule q (RootDatum.rootLattice C) (C.weight l) hl ≃ₗ[k]
        Canon.QuantumGroup.DominantModule C.toOther q l,
      (∀ u x, f (u • x) = Uq.otherEquiv C q u • f x) ∧
        f (QuantumGroup.dominantGenerator q _ _ hl) =
          Canon.QuantumGroup.dominantGenerator C.toOther q l := by
  obtain ⟨f, hf, hv⟩ := SingularVector.exists_dominantModule_equiv C q l hl
  refine ⟨f, ⟨hf, hv⟩, fun g ⟨hg, hw⟩ => LinearEquiv.ext fun x => ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
    ((QuantumGroup.DominantModule.span_vac (q := q) (hwt := hl)).ge (Submodule.mem_top (x := x)))
  rw [hf, hg, hv]
  exact congrArg (_ • ·) hw

end Published3.Links
