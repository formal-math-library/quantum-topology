import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantIsogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Strata

/-!
# Extensions from the open cells on the lisse-étale site

Let `j` be the inclusion of the open cell of a crossing, and `i` that of its complement. Then
`i^! j_*` and `i^* j_!` are zero. On the open stratum the constant sheaves in different degrees, or
with different actions of the Frobenius automorphism, are not isogenous.

## Main results

* `WebsterWilliamson.Weil.isZero_closedPart_extension`
* `WebsterWilliamson.Weil.eq_of_isSummandUpTo`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

/-- An exact and faithful functor reflects zero complexes. -/
theorem WebsterWilliamson.isZero_mapDerivedPlus_iff {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] [T.Faithful] {K : Plus A} :
    IsZero (T.mapDerivedPlus.obj K) ↔ IsZero K := by
  rw [WebsterWilliamson.isZero_iff_homology, WebsterWilliamson.isZero_iff_homology]
  exact forall_congr' (isZero_homology_mapDerivedPlus_iff T)

namespace WebsterWilliamson

open Charts QuotientStack

section Closed

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (U : OpenPart S) (b : Bool)

/-- The restriction of a complex to a closed substack vanishes on the charts if and only if it
vanishes on the lisse-étale site. -/
theorem isZero_closedPart_toSystem_iff {K : Plus (WeilSheaf S F R)} {K' : Plus (WeilSystem S F R)}
    (e : Nonempty ((toSystem S F R).mapDerivedPlus.obj K ≅ K')) :
    IsZero ((Weil.closedPart F R U b).obj K') ↔ IsZero ((closedPart F R U b).obj K) := by
  obtain ⟨e'⟩ := nonempty_closedPart_toSystem_iso F R U b
  have : (Weil.closedImage F R U).Faithful :=
    inferInstanceAs (Weil.restriction F U R).kernel.ι.Faithful
  rw [← isZero_mapDerivedPlus_iff (toSystem S F R),
    ← isZero_mapDerivedPlus_iff (Weil.closedImage F R U)]
  exact (((Weil.closedPart F R U b ⋙ (Weil.closedImage F R U).mapDerivedPlus).mapIso
    e.some).symm ≪≫ (e'.app K).symm).isZero_iff

/-- The restriction to the complement of an open substack kills the extensions from the open
substack. -/
theorem Weil.isZero_closedPart_extension (K : Plus (WeilSystem (openSubstack U) F R)) :
    IsZero ((closedPart F R U b).obj ((extension F R U b).obj K)) := by
  obtain ⟨e⟩ := nonempty_extension_toSystem_iso F R U b
  obtain ⟨e'⟩ := nonempty_extension_restriction_iso F R U b
  let T := (toSystem S F R).mapDerivedPlus
  let L := (extension F R U b).obj K
  exact (isZero_closedPart_toSystem_iff U b ⟨e.app (T.objPreimage L) ≪≫
    (extension F R U b).mapIso ((restriction F U R).mapDerivedPlus.mapIso
      (T.objObjPreimageIso L) ≪≫ e'.app K)⟩).2 (QuotientStack.isZero_closedPart_extension _ _ _)

end Closed

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- Isomorphic restrictions to a stratum, on the charts and on the lisse-étale site. -/
theorem nonempty_stratumPart_toSystem_iff {R : Type} [CommRing R] {J : Finset (Fin w.length)}
    {b : Bool} {K L : Plus (WeilSheaf (braidStack w k) F R)}
    {K' L' : Plus (WeilSystem (braidStack w k) F R)}
    (e : Nonempty ((toSystem _ F R).mapDerivedPlus.obj K ≅ K'))
    (e' : Nonempty ((toSystem _ F R).mapDerivedPlus.obj L ≅ L')) :
    Nonempty (Weil.stratumPart J b K' ≅ Weil.stratumPart J b L') ↔
      Nonempty (stratumPart J b K ≅ stratumPart J b L) := by
  obtain ⟨i⟩ := nonempty_stratumPart_toSystem_iso J b K
  obtain ⟨i'⟩ := nonempty_stratumPart_toSystem_iso J b L
  obtain ⟨j⟩ := nonempty_stratumPart_iso J b e.some
  obtain ⟨j'⟩ := nonempty_stratumPart_iso J b e'.some
  let T := (toSystem (braidStack w k) F R).mapDerivedPlus
  exact ⟨fun ⟨f⟩ ↦ ⟨T.preimageIso (i ≪≫ j ≪≫ f ≪≫ j'.symm ≪≫ i'.symm)⟩,
    fun ⟨f⟩ ↦ ⟨j.symm ≪≫ i.symm ≪≫ T.mapIso f ≪≫ i' ≪≫ j'⟩⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] {u v : Oˣ} {d e : ℤ}

/-- The constant sheaves in other degrees, on the charts and on the lisse-étale site. -/
theorem nonempty_shift_constantSystem_iso {S : QuotientStack k} (M : ℕᵒᵖ ⥤ ModuleCat.{0} O)
    (θ : Aut M) (d : ℤ) :
    Nonempty ((toSystem S F O).mapDerivedPlus.obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ ∅))⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj (Weil.constantSystem S F θ))⟦d⟧) :=
  ⟨((toSystem S F O).mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso
    ((singlePlusIso _).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso θ))⟩

namespace Weil

/-- On the open stratum the constant sheaves in different degrees, or with different actions of the
Frobenius automorphism, are not direct summands of each other, up to a power of `ℓ`. -/
theorem eq_of_isSummandUpTo [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    {K K' : Plus (WeilSystem (braidStack w k) F O)}
    (h : Nonempty (stratumPart ∅ false K ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
      (constantSystem _ F (scalarAut (adicQuotients ℓ O) u)))⟦d⟧)))
    (h' : Nonempty (stratumPart ∅ false K' ≅ stratumPart ∅ false (((Plus.singleFunctor _ 0).obj
      (constantSystem _ F (scalarAut (adicQuotients ℓ O) v)))⟦e⟧)))
    (hK : IsSummandUpTo ℓ K K') : u = v ∧ d = e := by
  let T := (toSystem (braidStack w k) F O).mapDerivedPlus
  exact WebsterWilliamson.eq_of_isSummandUpTo
    ((nonempty_stratumPart_toSystem_iff ⟨T.objObjPreimageIso K⟩
      (nonempty_shift_constantSystem_iso _ _ d)).1 h)
    ((nonempty_stratumPart_toSystem_iff ⟨T.objObjPreimageIso K'⟩
      (nonempty_shift_constantSystem_iso _ _ e)).1 h')
    (.of_map T (hK.of_iso (T.objObjPreimageIso K).symm (T.objObjPreimageIso K').symm))

end Weil

end WebsterWilliamson
