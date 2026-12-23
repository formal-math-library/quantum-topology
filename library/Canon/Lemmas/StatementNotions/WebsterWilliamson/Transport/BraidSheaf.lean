import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.CrossingOrder
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.StatementNotions.WebsterWilliamson.BraidSystem

/-!
# The sheaf of a closed braid, on charts and on the lisse-étale site

## Main results

* `WebsterWilliamson.exists_lattice_toSystem_iso`, `nonempty_braidSheaf_iso`
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)

/-- The sheaf of a closed braid has a lattice that comes from the charts. -/
theorem exists_lattice_toSystem_iso :
    ∃ L : (Weil.latticeComplex (braidStack w k) F E).FullSubcategory,
      Nonempty (Weil.braidSheaf w F r ≅ (Weil.ofLattice _ F E).obj L) ∧
      Nonempty ((toSystem _ F (IntegerRing E)).mapDerivedPlus.obj ((List.finRange w.length).foldr
        (fun a ↦ (twistShift _ F r 1 ⋙
          extension F _ (braidStack.letter w k a).openPart (w.get a).2).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ _) 1 ∅))) ≅
          L.obj) := by
  obtain ⟨L, h, ⟨e⟩⟩ := exists_lattice_twist w F
    (G := Weil.twistShift (braidStack w k) F r w.length) rfl fun a ↦ (w.get a).2
  obtain ⟨f⟩ := nonempty_foldr_twistShift_iso_of_perm (w := w) (F := F) r (.refl _)
  exact ⟨L, h, ⟨(toSystem _ F _).mapDerivedPlus.mapIso f ≪≫ e⟩⟩

/-- The sheaf of a closed braid on the charts corresponds to the one on the lisse-étale site. -/
theorem nonempty_braidSheaf_iso
    {Ψ : RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
    (e : ofLattice _ F E ⋙ Ψ ≅ toSystemComplex _ F E ⋙ Weil.ofLattice _ F E) :
    Nonempty (Ψ.obj (braidSheaf w F r) ≅ Weil.braidSheaf w F r) := by
  obtain ⟨L, ⟨i⟩, ⟨j⟩⟩ := exists_lattice_toSystem_iso (k := k) w F r
  exact ⟨e.app _ ≪≫ (Weil.ofLattice _ F E).mapIso (ObjectProperty.isoMk _ j) ≪≫ i.symm⟩

end WebsterWilliamson
