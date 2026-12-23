import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Lattices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Equivariant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence
import Canon.StatementNotions.WebsterWilliamson.RationalSystem

/-!
# Complexes over the algebraic closure, on charts and on the lisse-étale site

The equivariant derived category does not depend on whether Weil sheaves are sheaves on the charts
or projective systems with a Frobenius isomorphism.

## Main results

* `WebsterWilliamson.exists_rationalComplex_equivalence`: the equivalence.
* `WebsterWilliamson.hasLattice_obj_iff`: the properties of the lattices of a complex.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

theorem latticeComplex_toSystem
    (X : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory) :
    Weil.latticeComplex S F E (((constructibleComplex S F (IntegerRing E) ℓ).ι ⋙
      (toSystem S F (IntegerRing E)).mapDerivedPlus).obj X) :=
  (Weil.inverseImage_latticeComplex S F E).ge _ X.property

/-- The integral complex on the lisse-étale site of an integral complex on the charts. -/
def toSystemComplex : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory ⥤
    (Weil.latticeComplex S F E).FullSubcategory :=
  (Weil.latticeComplex S F E).lift _ (latticeComplex_toSystem S F E)

instance : (toSystemComplex S F E).IsEquivalence :=
  have : (Weil.latticeComplex S F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  ObjectProperty.isEquivalence_lift _ (Weil.inverseImage_latticeComplex S F E) _

instance : (toSystemComplex S F E).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ _ _).CommShift ℤ)

instance : (toSystemComplex S F E).IsTriangulated :=
  inferInstanceAs (ObjectProperty.lift _ _ _).IsTriangulated

instance {R : Type} [CommRing R] : (toSystem S F R).Linear R where
  map_smul _ _ := rfl

instance : (toSystemComplex S F E).Linear (IntegerRing E) where
  map_smul f r := ObjectProperty.hom_ext _
    ((toSystem S F (IntegerRing E)).mapDerivedPlus.map_smul r f.hom)

variable [NeZero (ℓ : k)]

/-- The equivariant derived category on the charts is equivalent to that on the lisse-étale site. -/
theorem exists_rationalComplex_equivalence :
    ∃ (Ψ : RationalComplex S F E ⥤ Weil.RationalComplex S F E) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧ Ψ.IsEquivalence ∧ Ψ.Linear (AlgebraicClosure ℚ_[ℓ]) ∧
        Nonempty (ofLattice S F E ⋙ Ψ ≅ toSystemComplex S F E ⋙ Weil.ofLattice S F E) :=
  ⟨ScalarExtension.mapKaroubi _ _ (toSystemComplex S F E) ⋙
    ScalarExtension.mapKaroubi _ _ (Weil.constructibleOfLattice S F E), inferInstance,
      inferInstance, inferInstance, inferInstance,
        ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (ScalarExtension.ofKaroubiIso _ (toSystemComplex S F E)) _ ≪≫ Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _
              (ScalarExtension.ofKaroubiIso _ (Weil.constructibleOfLattice S F E))⟩⟩

/-- To prove a proposition, one may use the equivalence. -/
theorem of_rationalComplex_equivalence {p : Prop}
    (h : ∀ (Ψ : RationalComplex S F E ⥤ Weil.RationalComplex S F E) [Ψ.CommShift ℤ]
      [Ψ.IsTriangulated] [Ψ.IsEquivalence] [Ψ.Linear (AlgebraicClosure ℚ_[ℓ])],
        Nonempty (ofLattice S F E ⋙ Ψ ≅ toSystemComplex S F E ⋙ Weil.ofLattice S F E) → p) : p := by
  obtain ⟨Ψ, _, _, _, _, i⟩ := exists_rationalComplex_equivalence S F E
  exact h Ψ i

variable {S F E}

instance (P : ObjectProperty (Plus (WeilSystem S F (IntegerRing E)))) :
    (Weil.HasLattice P : ObjectProperty (Weil.RationalComplex S F E)).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsStableUnderRetracts

theorem Weil.hasLattice_iff
    {P : ObjectProperty (DerivedCategory.Plus (WeilSystem S F (IntegerRing E)))}
    {K : Weil.RationalComplex S F E} : Weil.HasLattice P K ↔
      ∃ X : (latticeComplex S F E).FullSubcategory, P X.obj ∧
        Nonempty (Retract K ((ofLattice S F E).obj X)) :=
  ⟨fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ ↦ ⟨X, hX, ⟨r.trans (.ofIso e.symm)⟩⟩,
    fun ⟨X, hX, r⟩ ↦ ⟨_, ⟨X, hX, ⟨Iso.refl _⟩⟩, r⟩⟩

variable {Ψ : RationalComplex S F E ⥤ Weil.RationalComplex S F E} [Ψ.Full] [Ψ.Faithful]

/-- The properties of the lattices of a complex, on the charts and on the lisse-étale site. -/
theorem hasLattice_obj_iff
    (i : Nonempty (ofLattice S F E ⋙ Ψ ≅ toSystemComplex S F E ⋙ Weil.ofLattice S F E))
    (P : ObjectProperty (Plus (WeilSystem S F (IntegerRing E)))) [P.IsClosedUnderIsomorphisms]
    (K : RationalComplex S F E) :
    Weil.HasLattice P (Ψ.obj K) ↔
      HasLattice (P.inverseImage (toSystem S F (IntegerRing E)).mapDerivedPlus) K := by
  obtain ⟨i⟩ := i
  refine Weil.hasLattice_iff.trans (.trans ⟨fun ⟨Y, hY, ⟨r⟩⟩ ↦ ?_, fun ⟨X, hX, ⟨r⟩⟩ ↦ ?_⟩
    hasLattice_iff.symm)
  · let X := (toSystemComplex S F E).objPreimage Y
    let e := (toSystemComplex S F E).objObjPreimageIso Y
    let s : Retract (Ψ.obj K) (Ψ.obj ((ofLattice S F E).obj X)) :=
      r.trans (.ofIso ((Weil.ofLattice S F E).mapIso e.symm ≪≫ (i.app X).symm))
    exact ⟨X, P.prop_of_iso ((Weil.latticeComplex S F E).ι.mapIso e.symm) hY,
      ⟨⟨Ψ.preimage s.i, Ψ.preimage s.r, Ψ.map_injective (by simp)⟩⟩⟩
  · exact ⟨(toSystemComplex S F E).obj X, hX, ⟨(r.map Ψ).trans (.ofIso (i.app X))⟩⟩

end WebsterWilliamson
