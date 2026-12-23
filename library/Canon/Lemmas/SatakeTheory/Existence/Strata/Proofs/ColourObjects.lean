import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourClasses

/-!
# Objects over tuples with given sheaves at the colours

## Main results

* `SatakeTheory.exists_colourClass`: objects with given classes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y : FactorisationOperad.{u + 1}}

/-- **Sheaves at the colours** of a tuple are those of an object. -/
theorem exists_colourClass (d : ∀ i, SheafClasses (colourPrestack hV Y i)) :
    ∃ x : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌,
      ∀ i, colourClass hV x i = d i := by
  choose s hs using fun i => exists_sheafClass_eq (d i)
  let F := Functor.pi' fun i => (hoFunctor.map (colourSheaf hV Y i)).toFunctor
  have : F.IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (F.objPreimage fun i => hoObj (s i))
  let e : F.obj (hoObj x) ≅ fun i => hoObj (s i) :=
    F.mapIso (eqToIso hx) ≪≫ F.objObjPreimageIso _
  exact ⟨x, fun i => (sheafClass_eq_iff.2 ⟨(Pi.eval _ i).mapIso e⟩).trans (hs i)⟩

end SatakeTheory
