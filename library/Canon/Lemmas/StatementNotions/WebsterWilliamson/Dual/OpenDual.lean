import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Open
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.OpenStalks

/-!
# The dual complex on an open part

The stalks of the dual of a complex at the points of an open part only depend on the restriction of
the complex to this part.

## Main results

* `WebsterWilliamson.nonempty_largeOpen_largeDual_iso`
-/

open CategoryTheory Functor Limits DerivedCategory Idempotents Opposite
  StatementNotions.WebsterWilliamson

attribute [local instance] WebsterWilliamson.linearOpposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {U : OpenPart S} {K K' : Plus (WeilSystem S F R)}
  {g : K ⟶ K'} (hg : IsIso ((extendedPart F R U).rightDerivedFunctorPlus.map g))

include hg

/-- A map that is an isomorphism on an open part is one on the charts of this part. -/
theorem isIso_extension_inv_map : IsIso ((Charts.extension F R U true).map
    ((toSystem S F R).mapDerivedPlus.inv.map g)) := by
  obtain ⟨e⟩ := nonempty_extension_toSystem_iso F R U false
  obtain ⟨e'⟩ := nonempty_extension_false_iso F R U
  let T := (toSystem S F R).mapDerivedPlus
  let i : T.inv ⋙ Charts.extension F R U false ⋙ T ≅
      (extendedPart F R U).rightDerivedFunctorPlus :=
    isoWhiskerLeft T.inv (e ≪≫ isoWhiskerLeft T e') ≪≫
      T.asEquivalence.invFunIdAssoc _
  have : IsIso (T.map ((Charts.extension F R U false).map (T.inv.map g))) :=
    (NatIso.isIso_map_iff i g).2 hg
  exact (isIso_extension_map_iff _).1 (isIso_of_reflects_iso _ T)

/-- The restriction of the dual to an open part only depends on the restriction of the complex. -/
theorem isIso_restriction_dualHomology_map {ℓ : ℕ} {j : ℤ} :
    IsIso ((restriction F U R).map ((dualHomology S F R ℓ j).map g.op)) := by
  let T := (toSystem S F R).mapDerivedPlus
  let L := ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ R) 1
    (∅ : Set (SemiInvariant S))))⟦j⟧
  obtain ⟨e⟩ := nonempty_toSystem_dualHomology_iso (S := S) (F := F) (R := R) (ℓ := ℓ) (j := j)
  let i : dualHomology S F R ℓ j ≅ T.inv.op ⋙ (sheafMaps _ R).obj L ⋙ toSystem S F R :=
    isoWhiskerRight (NatIso.op T.asEquivalence.counitIso) (dualHomology S F R ℓ j) ≪≫
      isoWhiskerLeft T.inv.op e
  let h := ((sheafMaps _ R).obj L).map (T.inv.map g).op
  have : IsIso ((Charts.restriction F R U).map h) := isIso_of_bijective_app fun X ↦
    bijective_sheafMaps_map_open X.property _ (T.inv.map g) (isIso_extension_inv_map hg)
  have : IsIso ((restriction F U R).map ((toSystem S F R).map h)) :=
    (NatIso.isIso_map_iff (restrictionIso F R U) h).1 (inferInstanceAs (IsIso
      ((openSheaves F R U ⋙ toSystem (openSubstack U) F R).map ((Charts.restriction F R U).map h))))
  exact (NatIso.isIso_map_iff (isoWhiskerRight i (restriction F U R)) g.op).2 this

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {P : GeometricPoint S F} {n : ℕ}
  (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) {U : OpenPart S} (hP : P.point ∈ U.1 F)

include hP

/-- A map of Weil sheaves that is an isomorphism on an open part is one on the stalks at the points
of this part. -/
theorem isIso_systemStalk_map_of_restriction {R : Type} [CommRing R] {V W : WeilSystem S F R}
    {g : V ⟶ W} (hg : IsIso ((restriction F U R).map g)) : IsIso ((systemStalk f).map g) := by
  refine isIso_systemStalk_map f g fun m ↦ ?_
  have : IsIso ((sheafRestriction F U R).map (g.hom.f.app m)) := inferInstanceAs
    (IsIso ((forgetSystem _ F R ⋙ (evaluation _ _).obj m).map ((restriction F U R).map g)))
  exact isIso_sheafFiber_map hP (g.hom.f.app m)

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

attribute [local instance] linearOpposite in
/-- The stalks of the dual of a complex at the points of an open part do not change if the complex
is restricted to this part. -/
theorem nonempty_largeOpen_largeDual_iso (j : ℤ) :
    Nonempty (largeOpen E U ⋙ largeDual E f j ≅ largeDual E f j) := by
  let adj := Adjunction.ofIsRightAdjoint (restriction F U (IntegerRing E))
  let τ := derivedMap adj.counit ≫ (rightDerivedIdIso _).hom
  have h := isLocalisation_extension adj (Adjunction.ofIsLeftAdjoint (restriction F U _))
  let _ := (extendedPart F (IntegerRing E) U).rightDerivedPlusCommShift
  have := (extendedPart F (IntegerRing E) U).isTriangulated_rightDerivedFunctorPlus
  have h₁ (K : Plus (WeilSystem S F (IntegerRing E))) :
      IsIso ((whiskerRight τ (dualStalk f j).rightOp).app K) := by
    have := isIso_systemStalk_map_of_restriction f hP
      (isIso_restriction_dualHomology_map (h.isIso_map_left K) (ℓ := ℓ) (j := j))
    exact inferInstanceAs (IsIso ((productRep _ ⋙ extendRep _ _ _).map ((systemStalk f).map
      ((dualHomology S F (IntegerRing E) ℓ j).map (τ.app K).op))).op)
  have := NatIso.isIso_of_isIso_app (whiskerRight τ (dualStalk f j).rightOp)
  exact ⟨ScalarExtension.karoubiNatIso <| (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (ScalarExtension.ofKaroubiIso _ _) (largeDual E f j) ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (largeDualIso E f j) ≪≫
        asIso (whiskerRight τ (dualStalk f j).rightOp) ≪≫ (largeDualIso E f j).symm⟩

end WebsterWilliamson
