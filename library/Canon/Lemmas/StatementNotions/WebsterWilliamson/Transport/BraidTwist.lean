import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistShift

/-!
# Twists of the complex of a closed braid

## Main results

* `WebsterWilliamson.exists_lattice_twist`
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

/-- The twists and shifts of the iterated extensions of the constant sheaf from the open cells of
the crossings have lattices that come from the charts. -/
theorem exists_lattice_twist {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k]
    [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E] {u : (IntegerRing E)ˣ} {d : ℤ}
    {G : Weil.RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
    (hG : G = Weil.complexTwist _ F u ⋙ shiftFunctor (Weil.RationalComplex (braidStack w k) F E) d)
    (s : Fin w.length → Bool) :
    ∃ L : (Weil.latticeComplex (braidStack w k) F E).FullSubcategory,
      Nonempty (G.obj ((Weil.ofLattice _ F E).obj ⟨_, Weil.latticeComplex_foldr w F s⟩) ≅
        (Weil.ofLattice _ F E).obj L) ∧
      Nonempty ((toSystem _ F _).mapDerivedPlus.obj (((List.finRange w.length).foldr
        (fun a ↦ (extension F _ (braidStack.letter w k a).openPart (s a)).obj)
        ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ _) (scalarAut _ u) ∅)))⟦d⟧) ≅ L.obj) := by
  subst hG
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨e⟩ := nonempty_foldr_toSystem_iso (k := k) w F s
    (1 : Aut (adicQuotients ℓ (IntegerRing E)))
  obtain ⟨t⟩ := nonempty_unitTwist_toSystem_iso (braidStack w k) F u
  obtain ⟨f⟩ := nonempty_foldr_unitTwist_iso (F := F) u ℓ (braidStack.letter w k) s
    (List.finRange w.length)
  let T := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus
  let L := (Weil.latticeTwist _ F u).obj ⟨_, Weil.latticeComplex_foldr (k := k) w F s⟩
  exact ⟨L⟦d⟧, ⟨(shiftFunctor (Weil.RationalComplex (braidStack w k) F E) d).mapIso
    ((Weil.complexTwistIso _ F u).app _) ≪≫
      ((Weil.ofLattice (braidStack w k) F E).commShiftIso d).symm.app L⟩,
    ⟨(T.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso (T.mapIso f.symm ≪≫ t.app _ ≪≫
      (Weil.unitTwist _ F u).mapDerivedPlus.mapIso e) ≪≫
        ((Weil.latticeComplex (braidStack w k) F E).ι.commShiftIso d).symm.app L⟩⟩

end WebsterWilliamson
