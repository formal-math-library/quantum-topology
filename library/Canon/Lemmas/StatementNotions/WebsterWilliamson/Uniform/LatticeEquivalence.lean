import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.LocalisedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Subcategories
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Summands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ConstructibleMaps
import Canon.StatementNotions.WebsterWilliamson.RationalSystem

/-!
# Lattices of constructible complexes

The constructible complexes of `ℓ`-adic sheaves are a localisation of complexes of projective
systems. This localisation becomes an equivalence after extension of scalars to the algebraic
closure of the `ℓ`-adic numbers.

## Main definitions and results

* `WebsterWilliamson.Weil.toLattices S F E`: the equivalence from the equivariant derived category
  to the extension of scalars of the category of lattices.
* `WebsterWilliamson.Weil.exists_retract_ofLattice`: every complex is a direct summand of one with a
  lattice.
-/

open CategoryTheory DerivedCategory Idempotents Limits Pretriangulated

noncomputable section

namespace WebsterWilliamson

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] (G : C ⥤ D)
  [G.IsEquivalence]

instance [G.Additive] : G.inv.Additive :=
  have : G.asEquivalence.functor.Additive := ‹_›
  G.asEquivalence.inverse_additive

instance {R : Type*} [Semiring R] [Linear R C] [Linear R D] [G.Additive] [G.Linear R] :
    G.inv.Linear R :=
  have : G.asEquivalence.functor.Additive := ‹_›
  have : G.asEquivalence.functor.Linear R := ‹_›
  G.asEquivalence.inverseLinear R

/-- The inverse of an equivalence that commutes with the shifts commutes with them. -/
abbrev commShiftInv [HasShift C ℤ] [HasShift D ℤ] [G.CommShift ℤ] : G.inv.CommShift ℤ :=
  letI : G.asEquivalence.functor.CommShift ℤ := ‹_›
  G.asEquivalence.commShiftInverse ℤ

attribute [local instance] commShiftInv in
theorem isTriangulated_inv [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [G.CommShift ℤ] [G.IsTriangulated] :
    G.inv.IsTriangulated := by
  let _ : G.asEquivalence.functor.CommShift ℤ := inferInstanceAs (G.CommShift ℤ)
  let _ : G.asEquivalence.inverse.CommShift ℤ := G.asEquivalence.commShiftInverse ℤ
  have := G.asEquivalence.commShift_of_functor ℤ
  have : G.asEquivalence.functor.IsTriangulated := inferInstanceAs G.IsTriangulated
  exact G.asEquivalence.toAdjunction.isTriangulated_rightAdjoint

end

namespace Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The constructible complexes and their lattices become equivalent after extension of scalars. -/
instance : (ScalarExtension.mapKaroubi (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (constructibleOfLattice S F E)).IsEquivalence := by
  have := flat_algebraicClosure (E := E)
  have h (L : (latticeComplex S F E).FullSubcategory) ⦃N⦄ (f : L.obj ⟶ N)
      (hN : cohomologyProperty (nullSystem S F _) N) : ∃ m : ℕ, ℓ ^ m • f = 0 :=
    exists_smul_eq_zero_of_nullSystem L.property f hN
  obtain ⟨_, _⟩ := ScalarExtension.full_and_faithful_mapKaroubi (R := IntegerRing E)
    (A := AlgebraicClosure ℚ_[ℓ]) (constructibleOfLattice S F E)
    (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero).isUnit (fun {L M} f hf ↦ by
      obtain ⟨m, hm⟩ := exists_smul_eq_zero_of_map_eq_zero (AdicComplex.of S F _) (h L)
        congr(($hf).hom)
      exact ⟨m, ObjectProperty.hom_ext _ hm⟩) fun {L M} g ↦ by
      obtain ⟨m, f, hf⟩ := exists_map_eq_smul (AdicComplex.of S F _) (h L) g.hom
      exact ⟨m, ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩
  have := ScalarExtension.essSurj_mapKaroubi (R := IntegerRing E) (A := AlgebraicClosure ℚ_[ℓ])
    (P := constructibleComplex S F E) le_rfl (constructibleOfLattice S F E) <| by
      rintro X ⟨V, hV, ⟨e⟩⟩
      exact ⟨⟨(Plus.singleFunctor _ 0).obj V, ObjectProperty.le_triangEnvelope _ _
        (ObjectProperty.prop_map_obj _ _ hV)⟩, ⟨e⟩⟩
  exact { }

/-- The complexes that have a lattice with a property form a triangulated category, if the complexes
of sheaves of modules with this property do. -/
instance (P : ObjectProperty (Plus (WeilSystem S F (IntegerRing E)))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] : (HasLattice P).IsTriangulated :=
  ScalarExtension.isTriangulated_retractClosure (constructibleOfLattice S F E) _

variable (S F E)

/-- The equivariant derived category is equivalent to the extension of scalars of the category of
lattices. -/
def toLattices : RationalComplex S F E ⥤ Karoubi (ScalarExtension (IntegerRing E)
    (AlgebraicClosure ℚ_[ℓ]) (latticeComplex S F E).FullSubcategory) :=
  (ScalarExtension.mapKaroubi _ _ (constructibleOfLattice S F E)).inv

instance : (toLattices S F E).IsEquivalence := inferInstanceAs (Functor.inv _).IsEquivalence

instance : (toLattices S F E).Additive := inferInstanceAs (Functor.inv _).Additive

instance : (toLattices S F E).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs ((Functor.inv _).Linear _)

instance : (toLattices S F E).CommShift ℤ := commShiftInv _

instance : (toLattices S F E).IsTriangulated := isTriangulated_inv _

/-- The equivalence on complexes with a lattice. -/
def toLatticesIso : ofLattice S F E ⋙ toLattices S F E ≅ ScalarExtension.of _ _ _ ⋙ toKaroubi _ :=
  Functor.isoWhiskerRight (ScalarExtension.ofKaroubiIso _ (constructibleOfLattice S F E)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (ScalarExtension.mapKaroubi _ _
      (constructibleOfLattice S F E)).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _

variable {S F E}

/-- Every complex is a direct summand of a complex with a lattice. -/
theorem exists_retract_ofLattice (K : RationalComplex S F E) :
    ∃ L, Nonempty (Retract K ((ofLattice S F E).obj L)) := by
  obtain ⟨L, ⟨r⟩⟩ := ScalarExtension.exists_retract ((toLattices S F E).obj K)
  let s := r.trans (.ofIso ((toLatticesIso S F E).symm.app L))
  exact ⟨L, ⟨⟨(toLattices S F E).preimage s.i, (toLattices S F E).preimage s.r,
    (toLattices S F E).map_injective (by simp)⟩⟩⟩

variable {L M : (latticeComplex S F E).FullSubcategory}

/-- The lattices of a direct summand are direct summands up to a power of `ℓ`. -/
theorem isSummandUpTo_of_retract
    (r : Retract ((ofLattice S F E).obj L) ((ofLattice S F E).obj M)) : IsSummandUpTo ℓ L M :=
  ScalarExtension.isSummandUpTo_of_retract ((Retract.ofIso ((toLatticesIso S F E).symm.app L)).trans
    ((r.map (toLattices S F E)).trans (.ofIso ((toLatticesIso S F E).app M))))

end Weil

end WebsterWilliamson
