import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes
import Canon.StatementNotions.WebsterWilliamson.PerverseSystem

/-!
# The stalks of a complex that is a direct summand of a lattice

Every object of the equivariant derived category is a direct summand of a lattice. So its stalks,
and those of its sections with support, are direct summands of the stalks of the lattice. For a
perverse complex the stalks at the points of a stratum vanish in the degrees above minus the
dimension of the stratum.

## Main results

* `WebsterWilliamson.prop_largeCohomology`, `WebsterWilliamson.prop_largeSupport`: properties of the
  stalks.
* `WebsterWilliamson.isZero_largeCohomology_of_isPerverse`: the degrees of a perverse complex.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

section Retract

instance {C : Type*} [Category* C] [HasZeroMorphisms C] :
    ObjectProperty.IsStableUnderRetracts (IsZero (C := C)) where
  of_retract r h := .of_mono r.i h

/-- A property that passes to direct summands holds for the value of a functor at a direct summand
if it holds for the value at the object. -/
theorem prop_of_retract {A B C D Z : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* Z] {P : ObjectProperty Z} [P.IsStableUnderRetracts] {L : A ⥤ B} {I : A ⥤ C}
    {T : B ⥤ D} {L' : C ⥤ D} {H : C ⥤ Z} {H' : D ⥤ Z} (e : L ⋙ T ≅ I ⋙ L') (e' : L' ⋙ H' ≅ H)
    {X : B} {Y : A} (r : Retract X (L.obj Y)) (h : P (H.obj (I.obj Y))) : P (H'.obj (T.obj X)) :=
  P.prop_of_retract (r.map (T ⋙ H')) (P.prop_of_iso (H'.mapIso (e.app Y) ≪≫ e'.app _).symm h)

end Retract

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section

variable [S.IsAlgebraic] {X : RationalComplex S F E}
  {A : ObjectProperty (Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℕ × Multiplicative ℕ))}
  [A.IsStableUnderRetracts] {L : (latticeComplex S F E).FullSubcategory}
  (s : Retract X ((ofLattice S F E).obj L)) {P : (lisseEtaleTopology S F).Point} {r : ℕ}
  (f : frobeniusPoint^[r] P ≅ P) {j : ℤ}

include s

/-- The stalks of a direct summand of a lattice. -/
theorem prop_largeCohomology (h : A ((productRep _ ⋙ extendRep _ _ _).obj
      ((systemStalk f).obj ((Plus.homologyFunctor _ j).obj L.obj)))) :
    A ((largeCohomology f j).obj ((toLarge S F E).obj X)) := by
  let T := ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (Plus (WeilSystem S F (IntegerRing E))) ⋙ Idempotents.toKaroubi _
  have e : ofLattice S F E ⋙ toLarge S F E ≅ (latticeComplex S F E).ι ⋙ T :=
    toLargeIso S F E
  have e' : T ⋙ largeCohomology f j ≅ (Plus.homologyFunctor _ j ⋙ systemStalk f ⋙ productRep _) ⋙
      extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ := homologyStalkIso E f j
  exact prop_of_retract e e' s h

/-- The stalks of the sections with support of a direct summand of a lattice. -/
theorem prop_largeSupport (U : OpenPart S) (h : A ((productRep _ ⋙ extendRep _ _ _).obj
      ((systemStalk f).obj ((Plus.homologyFunctor _ j).obj
        ((supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj L.obj))))) :
    A ((largeSupport E U ⋙ largeCohomology f j).obj ((toLarge S F E).obj X)) := by
  let T := ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (Plus (WeilSystem S F (IntegerRing E))) ⋙ Idempotents.toKaroubi _
  have e : ofLattice S F E ⋙ toLarge S F E ≅ (latticeComplex S F E).ι ⋙ T :=
    toLargeIso S F E
  have e₁ : T ⋙ largeSupport E U ≅ (supportPart F _ U).rightDerivedFunctorPlus ⋙ T :=
    ScalarExtension.ofKaroubiIso _ _
  have e₂ : T ⋙ largeCohomology f j ≅ (Plus.homologyFunctor _ j ⋙ systemStalk f ⋙ productRep _) ⋙
      extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ := homologyStalkIso E f j
  exact prop_of_retract e ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₂) s h

end

/-- The stalks of a perverse complex on a stratum vanish in large degrees. -/
theorem isZero_largeCohomology_of_isPerverse {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {X : RationalComplex (braidStack w k) F E} {d j : ℤ} (hX : IsPerverse (X⟦d⟧))
    {J : Finset (Fin w.length)} {m : ℕ} (hm : stratumDim k J = m)
    {P : GeometricPoint (braidStack w k) F}
    (hP : ∀ a, P.point ∈ (braidStack.openCell w k a).1 F ↔ a ∉ J) {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hj : d - m < j) :
    IsZero ((largeCohomology f j).obj ((toLarge _ F E).obj X)) := by
  obtain ⟨_, ⟨L, hL, ⟨i⟩⟩, ⟨s⟩⟩ := hX
  obtain ⟨e⟩ := nonempty_systemStalk_stratumPart_iso J L.obj (-d + j) (fun a ↦
    not_iff_not.1 (mem_openPart_iff.symm.trans (hP a))) f
  have : (stratumPart J false L.obj).IsLE (-m) := (hL.2 J m hm).1
  have h : IsZero ((systemStalk f ⋙ productRep _).obj
      ((Plus.homologyFunctor _ j).obj (L⟦-d⟧).obj)) :=
    ((systemStalk f ⋙ productRep _).map_isZero
      (Plus.isZero_homology_of_isLE _ (-m) (-d + j) (by lia))).of_iso ((productRep _).mapIso
        ((systemStalk f).mapIso ((Plus.homologyFunctor _ j).mapIso
          (((latticeComplex _ F E).ι.commShiftIso (-d)).app L) ≪≫
            (homologyShiftIso _ (-d) j).app L.obj) ≪≫ e.symm))
  exact prop_largeCohomology (A := IsZero) ((Retract.ofIso (shiftShiftNeg X d).symm).trans
    ((s.map (shiftFunctor _ (-d))).trans (.ofIso ((shiftFunctor _ (-d)).mapIso i.symm ≪≫
      ((ofLattice (braidStack w k) F E).commShiftIso (-d)).symm.app L)))) f
        ((extendRep _ _ _).map_isZero h)

end WebsterWilliamson
