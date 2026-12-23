import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainGerbe
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# Pairs of roots over the action of one colour

A chain with roots over the action of one colour on the module is a pair of roots on the Hecke
stack.  Its first and its modified bundle are those of the parts of the chain at the start and at
the end of the action.

## Main definitions

* `SatakeTheory.HeckeKernel.gerbeTransportStart`, `SatakeTheory.HeckeKernel.gerbeTransportEnd`: the
  comparisons of the bundles, with their roots and the tuple of points.

## Main results

* `SatakeTheory.HeckeKernel.isStep_colourAction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre LanglandsTheory.BunPicard

namespace SatakeTheory.HeckeKernel

/-- The start of the part at the start is that of the whole. -/
theorem start_lift_toStart {Y Z : HeckeActionOperad.{u + 1}} (f : Y ⟶ Z) :
    (GlobalCut.start (identityOperation Y)).lift (toStart f) = GlobalCut.start (mapOperation f) := by
  refine Subtype.ext (GlobalNode.ext (Set.eq_empty_of_forall_notMem fun a ha => ?_)
    (Set.image_empty _))
  obtain ⟨-, h | ⟨x, -, h⟩⟩ := ha
  · exact nomatch h
  · exact h

/-- The start of the part at the end comes after all colours that act. -/
theorem start_lift_toEnd {Y Z : HeckeActionOperad.{u + 1}} (f : Y ⟶ Z) :
    (GlobalCut.start (identityOperation Z)).lift (toEnd f) = finish (mapOperation f) :=
  Subtype.ext (GlobalNode.ext (Set.ext fun _ => ⟨fun ha => ha.1, fun ha => ⟨ha, Or.inl ha.1⟩⟩)
    (Set.image_empty _))

variable {n s : ℕ} (e : Fin (n + 1) → Fin s)

/-- The labels at which a colour acts. -/
abbrev actionLabels :
    ULift.{u} (Fin (n + 1)) → Fin (mapOperation (colourAction.{u + 1} n e)).tgt.size :=
  fun i => e i.down

/-- In the action of one colour this colour acts at its labels. -/
theorem isStep_colourAction : IsStep (actionLabels.{u} e) where
  exists_actingInputs := by
    refine ⟨(0 : Fin 1), Set.ext fun a => ⟨fun _ => Subsingleton.elim (α := Fin 1) a 0, ?_⟩,
      fun j => ⟨?_, ?_⟩⟩
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨l, hl, i, rfl⟩
      obtain rfl := Option.some_injective _ hl
      exact ⟨ULift.up i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e, rfl, i.down, rfl⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))} {Hl : ClassicalPrestack k} {Λ : StackLine Hl}
  {r : (heckeStack X (hopfGroup k H) (ULift.{u} (Fin (n + 1)))).toBasedCategory ⥤ᵇ
    Hl.toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X (hopfGroup k H) _)).tensor (Λ.pullback r))
    (L.pullback (heckeModified X (hopfGroup k H) _))}
  {Φ : (rootedCurveFibre L (mapOperation (colourAction n e))).toBasedCategory ⥤ᵇ
    (heckeGerbe L Λ r (stepTuple X (actionLabels e))).toBasedCategory}
  (τ : Φ.comp (gerbeEnds (actionLabels e) φ) ⟶ chainRoots L (isStep_colourAction e))

/-- The first bundle of the pair of roots of a chain is that of its part at the start. -/
def gerbeTransportStart : Φ.comp (heckeGerbeSource L Λ r (stepTuple X (actionLabels e))) ⟶
    (rootedCurveTransport L (toStart (colourAction n e))).comp
      (startFunctor L (identityOperation _)) :=
  BasedCategory.whiskerRight τ (targetStart (actionLabels e) L) ≫
    eqToHom (congrArg (cutTuple L) (start_lift_toStart (colourAction n e)).symm) ≫
      cutTupleTransport L (toStart (colourAction n e)) (GlobalCut.start _)

/-- The modified bundle of the pair of roots of a chain is that of its part at the end. -/
def gerbeTransportEnd : Φ.comp (heckeGerbeTarget L Λ r (stepTuple X (actionLabels e)) φ) ⟶
    (rootedCurveTransport L (toEnd (colourAction n e))).comp
      (startFunctor L (identityOperation _)) :=
  BasedCategory.whiskerRight τ (targetFinish (actionLabels e) L) ≫
    eqToHom (congrArg (cutTuple L) (start_lift_toEnd (colourAction n e)).symm) ≫
      cutTupleTransport L (toEnd (colourAction n e)) (GlobalCut.start _)

end SatakeTheory.HeckeKernel

end
