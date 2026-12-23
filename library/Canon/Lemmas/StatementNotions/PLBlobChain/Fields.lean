import Canon.Lemmas.StatementNotions.ChainPairing.Associativity
import Canon.Lemmas.StatementNotions.ChainPairing.Units
import Canon.Lemmas.StatementNotions.PLBlobChain.DegreeZero

/-!
# Fields as chains of the blob complex

Different fields are different chains of degree zero.

## Main results

* `PLBlob.LocalRelations.ofField_injOn`, `PLBlob.LocalRelations.ofField_eq_zero_iff`.
-/

open CategoryTheory MonoidalCategory StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.LocalRelations

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X Y Z W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {x : S.Field X}

/-- Different fields give different chain maps. -/
theorem ofField_injOn [Nontrivial K] : {x | S.bd x ∈ C}.InjOn (U.ofField C) := fun x hx y hy h => by
  obtain ⟨e, he⟩ := exists_zero_equiv U C
  have := congrArg e (unitHom_injective h)
  rw [he _ ⟨x, hx⟩, he _ ⟨y, hy⟩] at this
  exact congrArg Subtype.val (Finsupp.single_left_injective one_ne_zero this)

/-- A field gives a chain map that is not zero, if its boundary value is in `C`. -/
theorem ofField_eq_zero_iff [Nontrivial K] : U.ofField C x = 0 ↔ S.bd x ∉ C := by
  have h0 : ChainFactorization.unitHom (0 : (U.blobComplex C).X 0) = 0 := by
    simpa using unitHom_sum (0 : Unit →₀ K) fun _ => (0 : (U.blobComplex C).X 0)
  refine ⟨fun h hx => ?_, fun hx => (congrArg ChainFactorization.unitHom ?_).trans h0⟩
  · obtain ⟨e, he⟩ := exists_zero_equiv U C
    have := congrArg e (unitHom_injective (h.trans h0.symm))
    rw [he _ ⟨x, hx⟩, map_zero] at this
    exact one_ne_zero (Finsupp.single_eq_zero.1 this)
  · exact (congrArg _ (diagram_eq_zero fun h => hx h.1.2)).trans (map_zero _)

end PLBlob.LocalRelations

end
