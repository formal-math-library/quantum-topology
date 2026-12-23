import Canon.Lemmas.MainEquivalence.Kunneth.PositionCounits
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves

/-!
# Sheaves at the positions of a tuple and their pullbacks

Let the points at a position of a tuple be those of a prestack, for two spaces over the operations
and a map between them.  Restriction of sections at the position is then pullback of sheaves on the
prestacks, and so are its counits.

## Main results

* `MainEquivalence.toParts_comp_sectionValue`: the values at a position.
* `MainEquivalence.underlyingPullback_positionSections`: pullback of sheaves at a position.
* `MainEquivalence.exists_counit_sheaves`: counits.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SSet InfinityCat
  InfinityCat.MarkedPair DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsTheory.Sections (positionPoints positionBase mapPosition mapPosition_base toParts)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W W' : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ DGAlgebra k}
  {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card} {g : W' ⟶ W} (hω : g ≫ ω = ω')
  (hβ : g ≫ β = β') {Y Y' : Prestack k} (f : Y' ⟶ Y)
  {i : positionPoints ω σ₀ r ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
  (hi : i ≫ Prestack.dgPoints.algebra Y = pullback.snd _ _ ≫ β)
  {i' : positionPoints ω' σ₀ r ⟶ (Prestack.dgPoints Y' : SSet.{u + 1})}
  (hi' : i' ≫ Prestack.dgPoints.algebra Y' = pullback.snd _ _ ≫ β')
  (h : mapPosition σ₀ g hω r ≫ i = i' ≫ Prestack.dgPointsMap f)

include hi in
/-- The values of a section over a tuple at a position are those of its sheaf there. -/
theorem toParts_comp_sectionValue {v : (vertexSections ω β (moduleFamilyProj k) σ₀) _⦋0⦌}
    {N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hN : (positionSections (moduleFamilyProj k) i hi).app _ N =
      (restriction (moduleFamilyProj k) (toParts ω σ₀ r) rfl).app _ v) :
    toParts ω σ₀ r ≫ sectionValue v = i ≫ Prestack.sectionMap Y N :=
  (sectionValue_restriction (toParts ω σ₀ r) rfl v).symm.trans
    ((congrArg sectionValue hN).symm.trans ((sectionValue_positionSections i hi N).trans
      (i ≫= (Prestack.sectionMap_eq_qcohFamily N).symm)))

include h

/-- The pullback of sheaves on the points at a position, as restriction of sections. -/
theorem underlyingPullback_positionSections :
    Prestack.underlyingPullback f ≫ positionSections (moduleFamilyProj k) i' hi' =
      positionSections (moduleFamilyProj k) i hi ≫ restriction (moduleFamilyProj k)
        (mapPosition σ₀ g hω r) (mapPosition_base σ₀ g hω hβ r) := by
  have h₁ := whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (Prestack.whiskerLeft_underlyingPullback f)
    (positionSections_family (moduleFamilyProj k) i' hi')
  have h₂ := whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (positionSections_family (moduleFamilyProj k) i hi)
    (restriction_family (q := moduleFamilyProj k) (mapPosition σ₀ g hω r)
      (mapPosition_base σ₀ g hω hβ r))
  refine sectionsAt_hom_ext (h₁.trans (Eq.trans ?_ h₂.symm))
  exact congrArg (fun j => j ▷ _ ≫ sectionFamily (moduleFamilyProj k) _ _) h.symm

/-- **Counits of sheaves at a position**: a counit of restriction of sections at a position is one
of pullback of sheaves on prestacks with these points. -/
theorem exists_counit_sheaves [IsIso i] [IsIso i']
    {v : (sectionsOver (moduleFamilyProj k) (positionBase ω β σ₀ r)) _⦋0⦌}
    {v' : (sectionsOver (moduleFamilyProj k) (positionBase ω' β' σ₀ r)) _⦋0⦌}
    (c : (hoMapPosition g hω hβ r).obj (Truncated.HomotopyCategory.mk v) ⟶
      Truncated.HomotopyCategory.mk v')
    (hc : ∀ x, Function.Bijective fun t : x ⟶ Truncated.HomotopyCategory.mk v =>
      (hoMapPosition g hω hβ r).map t ≫ c) :
    ∃ (M : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) (N : (Prestack.QCoh Y' : SSet.{u + 1}) _⦋0⦌),
      (positionSections (moduleFamilyProj k) i hi).app _ M = v ∧
      (positionSections (moduleFamilyProj k) i' hi').app _ N = v' ∧
      ∃ c' : (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor.obj (hoObj M) ⟶ hoObj N,
        ∀ x, Function.Bijective fun t : x ⟶ hoObj M =>
          (hoFunctor.map (Prestack.underlyingPullback f)).toFunctor.map t ≫ c' := by
  let S : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ _ := positionSections (moduleFamilyProj k) i hi
  let S' : (Prestack.QCoh Y' : SSet.{u + 1}) ⟶ _ := positionSections (moduleFamilyProj k) i' hi'
  have h₁ : IsIso S := isIso_positionSections_of_isIso i hi
  have h₂ : IsIso S' := isIso_positionSections_of_isIso i' hi'
  obtain ⟨M, rfl⟩ : ∃ M, S.app _ M = v := ⟨(inv S).app _ v,
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id S) (op ⦋0⦌)) v⟩
  obtain ⟨N, rfl⟩ : ∃ N, S'.app _ N = v' := ⟨(inv S').app _ v',
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id S') (op ⦋0⦌)) v'⟩
  refine ⟨M, N, rfl, rfl, ?_⟩
  have := (Prestack.isStableCategory_qcoh Y).quasicategory
  have := (Prestack.isStableCategory_qcoh Y').quasicategory
  let T := Truncated.mapHomotopyCategory ((truncation 2).map S)
  let T' := Truncated.mapHomotopyCategory ((truncation 2).map S')
  let P := Truncated.mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback f))
  have hT : T.IsEquivalence := isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_isIso S)
  have hT' : T'.IsEquivalence := isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_isIso S')
  have hsq : T ⋙ hoMapPosition g hω hβ r = P ⋙ T' := (mapHomotopyCategory_comp _ _).symm.trans
    ((congrArg (fun f => Truncated.mapHomotopyCategory ((truncation 2).map f))
      (underlyingPullback_positionSections hω hβ f hi hi' h).symm).trans
        (mapHomotopyCategory_comp _ _))
  exact exists_bijective_comp_of_square (T := T) (T' := T') (M := P) hsq
    (m := Truncated.HomotopyCategory.mk M) (d := Truncated.HomotopyCategory.mk N) c hc

end MainEquivalence

end
