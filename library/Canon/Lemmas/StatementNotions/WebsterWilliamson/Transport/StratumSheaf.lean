import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ShiftedConstants
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Strata

/-!
# Constant Weil sheaves on the closures of the strata

The closure of a stratum of the stack of a closed braid is the common zero locus of the functions of
the crossings with upper triangular matrices.

## Main definitions

* `WebsterWilliamson.Weil.closureComplex F θ S`: the constant sheaf on the closure of a stratum.
* `WebsterWilliamson.Weil.stratumSheaf k F S u`: that of rank one, with rational coefficients.

## Main results

* `WebsterWilliamson.nonempty_stratumSheaf_iso`: it corresponds to the sheaf on the charts.
* `WebsterWilliamson.Weil.hasLattice_stratumSheaf`: the lattices in its shifts.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The restriction of a constant sheaf to the closure of the stratum `S`, the common zeros of the
functions of the crossings in `S`. -/
abbrev Weil.closureComplex {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)
    (S : Finset (Fin w.length)) : Plus (WeilSystem (braidStack w k) F R) :=
  ((List.finRange w.length).filter (· ∈ S)).foldr
    (fun a ↦ (closedPart F R (braidStack.letter w k a).openPart false ⋙
      (closedImage F R _).mapDerivedPlus).obj)
    ((Plus.singleFunctor _ 0).obj (constantSystem _ F θ))

/-- The restriction of a constant sheaf to the closure of a stratum, on the charts and on the
lisse-étale site. -/
theorem nonempty_foldr_closedPart_constant_iso {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
    (θ : Aut M) (S : Finset (Fin w.length)) :
    Nonempty ((toSystem (braidStack w k) F R).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F M θ (braidStack.letter w k '' S))) ≅
      Weil.closureComplex F θ S) := by
  let T := toSystem (braidStack w k) F R
  let l := (List.finRange w.length).filter (· ∈ S)
  obtain ⟨e⟩ := nonempty_foldr_closedPart_false_iso (k := k) (F := F) ∅ M θ 0 l
  rw [toFinset_filter_finRange, Finset.empty_union, Finset.coe_empty, Set.image_empty] at e
  obtain ⟨e₁⟩ :=
    nonempty_foldr_mapIso (fun a ↦ closedPart F R (braidStack.letter w k a).openPart false) l
    ((shiftFunctorZero _ ℤ).app ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅)))
  obtain ⟨e₂⟩ := nonempty_foldr_obj_iso T.mapDerivedPlus
    (fun a ↦ nonempty_closedPart_toSystem_iso F R (braidStack.letter w k a).openPart false) l
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅))
  obtain ⟨e₃⟩ := nonempty_foldr_mapIso
    (fun a ↦ Weil.closedPart F R (braidStack.letter w k a).openPart false ⋙
      (Weil.closedImage F R _).mapDerivedPlus) l
        ((singlePlusIso T).app (locallyConstantSheaf F M θ ∅) ≪≫
          (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso θ))
  exact ⟨T.mapDerivedPlus.mapIso (((shiftFunctorZero _ ℤ).symm.app _) ≪≫ e.symm ≪≫ e₁) ≪≫ e₂ ≪≫ e₃⟩

variable (k : Type) [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (S : Finset (Fin w.length)) (u : (IntegerRing E)ˣ)

/-- The constant sheaf of rank one on the closure of the stratum `S`, on which the geometric
Frobenius automorphism acts by the unit `u`: the restriction of the constant sheaf to the common
zeros of the functions of the crossings in `S`. -/
def Weil.stratumSheaf : Weil.RationalComplex (braidStack w k) F E :=
  (ofLattice _ F E).obj ⟨closureComplex F (scalarAut (adicQuotients ℓ (IntegerRing E)) u) S, by
    obtain ⟨e⟩ := nonempty_foldr_closedPart_constant_iso (k := k) (F := F)
      (scalarAut (adicQuotients ℓ (IntegerRing E)) u) S
    have : (Weil.latticeComplex (braidStack w k) F E).IsClosedUnderIsomorphisms :=
      inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
    exact ObjectProperty.prop_of_iso _ e ((inverseImage_latticeComplex _ F E).ge _
      (isConstructible_quotients ℓ _ _).constructibleComplex)⟩

variable {k F S u}

/-- The constant sheaf on the closure of a stratum, on the charts and on the lisse-étale site. -/
theorem nonempty_stratumSheaf_iso
    {Ψ : RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
    (e : ofLattice _ F E ⋙ Ψ ≅ toSystemComplex _ F E ⋙ Weil.ofLattice _ F E) :
    Nonempty (Ψ.obj (stratumSheaf k F S u) ≅ Weil.stratumSheaf k F S u) := by
  obtain ⟨e'⟩ := nonempty_foldr_closedPart_constant_iso (k := k) (F := F)
    (scalarAut (adicQuotients ℓ (IntegerRing E)) u) S
  exact ⟨e.app _ ≪≫ (Weil.ofLattice _ _ _).mapIso (ObjectProperty.isoMk _ e')⟩

/-- The constant sheaf on the closure of a stratum is not zero. -/
theorem not_isZero_stratumSheaf (u : (IntegerRing E)ˣ) :
    ¬ IsZero (Weil.stratumSheaf k F S u) := fun h ↦ by
  obtain ⟨Ψ, _, _, _, -, ⟨e⟩⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  obtain ⟨i⟩ := nonempty_stratumSheaf_iso (S := S) (u := u) e
  exact not_isZero_locallyConstantSheaf k F S u ((IsZero.iff_id_eq_zero _).2
    (Ψ.map_injective ((h.of_iso i).eq_of_src _ _)))

/-- A lattice in a shift of the constant sheaf. -/
theorem Weil.hasLattice_stratumSheaf
    {P : ObjectProperty (Plus (WeilSystem (braidStack w k) F (IntegerRing E)))} (a : ℤ)
    (hP : P ((toSystem _ F _).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
        (braidStack.letter w k '' S)))⟦a⟧))) : HasLattice P ((stratumSheaf k F S u)⟦a⟧) := by
  obtain ⟨Ψ, _, -, _, -, ⟨e⟩⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  obtain ⟨e'⟩ := nonempty_stratumSheaf_iso (S := S) (u := u) e
  obtain ⟨L, hL, ⟨r⟩⟩ := WebsterWilliamson.hasLattice_iff.1
    (WebsterWilliamson.hasLattice_stratumSheaf (S := S) (u := u)
      (P := P.inverseImage (toSystem _ F _).mapDerivedPlus) a hP)
  exact hasLattice_iff.2 ⟨(toSystemComplex _ F E).obj L, hL,
    ⟨(Retract.ofIso ((shiftFunctor _ a).mapIso e'.symm ≪≫ (Ψ.commShiftIso a).symm.app _)).trans
      ((r.map Ψ).trans (.ofIso (e.app L)))⟩⟩

end WebsterWilliamson
