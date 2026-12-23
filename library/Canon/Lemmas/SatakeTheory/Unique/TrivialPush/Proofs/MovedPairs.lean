import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.ExtendedPoints
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.MovedPoints
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.StepTransport

/-!
# Moved points of two spaces

Let a space of points over operations lie in another.  Its points over one operation can be moved to
the operations under it together with those of the other space.

## Main results

* `SatakeTheory.exists_underPoints_compatible`: compatible moved points.
* `SatakeTheory.LiftedMaps.moved`: the maps from the points over an output.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsSpectral LanglandsStatement
open LanglandsTheory.Sections

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

section Pairs

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve (Operation π)} {a : V ⟶ animatedAlgebras k} {ω' : V' ⟶ nerve (Operation π)}
  {a' : V' ⟶ animatedAlgebras k} (hV : SSet.leftFibrations (lift ω a))
  (hV' : SSet.leftFibrations (lift ω' a')) {g : V' ⟶ V} (hω : g ≫ ω = ω') (ha : g ≫ a = a')
  {ρ ρ' : Operation π}

include hV hV' ha in
/-- **Points of two spaces can be moved together.** -/
theorem exists_underPoints_compatible [Mono g] (ρ : Operation π) :
    ∃ (U' : UnderPoints ω' a' ρ) (U : UnderPoints ω a ρ),
      U'.path ≫ g = operationPointsMap hω ρ ▷ _ ≫ U.path := by
  obtain ⟨U'⟩ := exists_underPoints ω' a' hV' ρ
  let P := U'.family (𝟙 _) (Category.id_comp _)
  have hP : P.path = U'.path := by
    change 𝟙 _ ▷ _ ≫ U'.path = _
    rw [id_whiskerRight, Category.id_comp]
  have : Mono (operationPointsMap hω ρ) :=
    MorphismProperty.of_isPullback (P := .monomorphisms _) (isPullback_operationPointsMap hω ρ)
      (.infer_property g)
  obtain ⟨P', h, h'⟩ := exists_underFamily_extending hV hω ha P (z := operationPointsMap hω ρ)
    (operationPointsMap_base hω ha ρ) (h := pullback.snd _ _) pullback.condition.symm rfl (by
      refine (operationPointsMap_snd hω ρ).trans (congrArg (· ≫ g) ?_)
      exact (congrArg (lift _ _ ≫ ·) hP).trans U'.start |>.symm)
  refine ⟨U', ⟨P'.path, P'.path_toOperation, P'.path_base, h'⟩, hP ▸ h⟩

variable {U' : UnderPoints ω' a' ρ} {U : UnderPoints ω a ρ}
  (h : U'.path ≫ g = operationPointsMap hω ρ ▷ _ ≫ U.path)

include h in
/-- The moved dg points of the two spaces are compatible. -/
theorem dgFamily_path_comp :
    (dgFamily hV' U').path ≫ dgPointsOverMap g ha =
      Prestack.dgPointsMap (operationPrestackMap hω ha hV hV' ρ) ▷ _ ≫ (dgFamily hV U).path := by
  have e : Prestack.dgPointsMap (operationPrestackMap hω ha hV hV' ρ) ≫ dgPointsForget hV ρ =
      dgPointsForget hV' ρ ≫ operationPointsMap hω ρ :=
    dgPointsMap_fst (operationPrestackMap hω ha hV hV' ρ)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, dgPointsOverMap, pullback.lift_fst, Category.assoc]
    refine (pullback.lift_fst_assoc _ _ _ _).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm)
    rw [Category.assoc, h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, e]
  · rw [Category.assoc, dgPointsOverMap, pullback.lift_snd, Category.assoc]
    refine (dgFamily hV' U').path_base.trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (dgFamily hV U).path_base).symm)
    rw [whiskerRight_fst_assoc, Prestack.dgPointsMap_algebra]

include h in
/-- The maps that move points are compatible. -/
theorem movedMap_comp (u : ρ ⟶ ρ') :
    movedMap hV' U' u ≫ operationPrestackMap hω ha hV hV' ρ' =
      operationPrestackMap hω ha hV hV' ρ ≫ movedMap hV U u := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  change U'.moveTo u ≫ operationPointsMap hω ρ' = operationPointsMap hω ρ ≫ U.moveTo u
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, Category.assoc, operationPointsMap_snd, U.moveTo_snd,
    reassoc_of% (U'.moveTo_snd u), UnderPoints.moveEnd, UnderPoints.moveEnd, Category.assoc, h,
    ← Category.assoc, ← Category.assoc, lift_whiskerRight, comp_lift, Category.id_comp,
    Category.comp_id]
  exact congrArg (fun c => lift (operationPointsMap hω ρ) c ≫ U.path) (SSet.comp_const _ _).symm

end Pairs

variable {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  {hV : leftFibrations (lift ω a)} {hV' : leftFibrations (lift ω' a')} {g : V' ⟶ V}
  {hω : g ≫ ω = ω'} {ha : g ≫ a = a'} {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin Z.index.card} (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
  {U' : UnderPoints ω' a' (operationAtOutput (π := FactorisationOperad.toFinPtd.{u + 1}) f c)}
  (U : UnderPoints ω a (operationAtOutput (π := FactorisationOperad.toFinPtd.{u + 1}) f c))

/-- The maps from the points over an output that move points. -/
@[reducible] def OutputMaps.moved : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c :=
  { M with
    toInput := fun i => movedMap hV U (toInputPosition ((M.mem_range (M.input i)).2 ⟨i, rfl⟩))
    isOperationMap_toInput := fun _ => isOperationMap_movedMap hV U _
    toOutput := movedMap hV U (toOutputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) f c)
    isOperationMap_toOutput := isOperationMap_movedMap hV U _ }

variable {U}

/-- The maps that move points of another space lie over these. -/
@[reducible] def LiftedMaps.moved (h : U'.path ≫ g = operationPointsMap hω _ ▷ _ ≫ U.path) :
    LiftedMaps hV hV' hω ha (M.moved U) where
  toInput i := movedMap hV' U' (toInputPosition ((M.mem_range (M.input i)).2 ⟨i, rfl⟩))
  isOperationMap_toInput _ := isOperationMap_movedMap hV' U' _
  toInput_comp _ := movedMap_comp hV hV' hω ha h _
  toOutput := movedMap hV' U' (toOutputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) f c)
  isOperationMap_toOutput := isOperationMap_movedMap hV' U' _
  toOutput_comp := movedMap_comp hV hV' hω ha h _

end SatakeTheory

end
