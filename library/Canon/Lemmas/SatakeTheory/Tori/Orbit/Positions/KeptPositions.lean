import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Family.RetractedPosition

/-!
# The positions that an operator keeps

Let every position at the end of an operator come from one position of the start, and let the spaces
over the operations lift backwards along the parts of the operator.  Then sections over the start at
the positions that are kept are the sections over the end.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.card_leaves_of_existsUnique`: the parts of such an operator.
* `SatakeTheory.exists_descends_keptPositions`: sections at the kept positions.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (constantChain vertexBase operationPoints)
open LanglandsTheory.Sections (positionPoints toParts toParts_bijective)

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-- The parts of an operator whose positions come from one position each have one position at their
level. -/
theorem card_leaves_of_existsUnique {X Y : O} {f : X ⟶ Y}
    (hf : ∀ s, ∃! a, positionMap π f a = some s)
    (x : SubOperation π (ComposableArrows.mk₁ f)) : x.leaves.card = 1 := by
  obtain ⟨i, l, b, hil, hlb, q⟩ := x
  refine Finset.card_eq_one.2 ?_
  rcases hlb.eq_or_lt with rfl | hlt
  · refine ⟨q, Finset.ext fun a => SubOperation.mem_leaves.trans ?_⟩
    rw [show (ComposableArrows.mk₁ f).map (homOfLE (le_refl l)) = 𝟙 _ from
      (ComposableArrows.mk₁ f).map_id l, positionMap_id, Option.some_inj, Finset.mem_singleton]
  · obtain ⟨rfl, rfl⟩ := (by decide : ∀ l b : Fin 2, l < b → l = 0 ∧ b = 1) l b hlt
    obtain ⟨r, hr, h⟩ := hf q
    exact ⟨r, Finset.ext fun a => SubOperation.mem_leaves.trans
      (⟨h a, fun e => e ▸ hr⟩ : positionMap π f a = some q ↔ a = r) |>.trans
        Finset.mem_singleton.symm⟩

variable {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ : ComposableArrows O 1} {hleaf : ∀ x : SubOperation π σ, x.leaves.card = 1}
  {ret : partPoints ω σ ⟶ partPoints ω (constantChain (levelTuple σ 0) 0)} [Quasicategory B]

/-- The retraction at a position is an equivalence over the base. -/
theorem isEquivalenceOver_atPosition (hW : leftFibrations (lift ω β))
    {r₁ : Fin (π.obj ((levelTuple σ 1).obj 0)).card}
    (D : RetractedPositionData (β := β) ret (r₁ := r₁) (hleaf := hleaf)) :
    IsEquivalenceOver (operationPoints.base ω β _) (operationPoints.base ω β _)
      D.atPosition := by
  have hl := leftFibrations_operationPoints hW
  have : ∀ a, Quasicategory (operationPoints ω a) := fun a =>
    have := (hl a).innerFibration
    quasicategory_of_innerFibration (operationPoints.base ω β a)
  have h₀ := leftFibrations.areNaturallyEquivalent_of_homotopy (hl _) _ D.homotopyToStart_base rfl
    D.ι₁_homotopyToStart
  have h₁ := leftFibrations.areNaturallyEquivalent_of_homotopy (hl _) _ D.homotopyToEnd_base rfl
    D.ι₁_homotopyToEnd
  exact ((IsEquivalenceOver.isEquivalence D.isEquivalenceOver_toEnd).of_comp_left
    ((IsEquivalenceOver.isEquivalence D.isEquivalenceOver_toStart).of_areNaturallyEquivalent
      (h₀.symm.trans (D.ι₀_homotopies ▸ h₁)))).isEquivalenceOver (hl _).isCoCartesianFibration
    (hl _).isCoCartesianFibration D.atPosition_base

/-- **Sections descend to the positions that are kept.** -/
theorem exists_descends_keptPositions [Quasicategory (B ⊗ NFin.{w})] (hp : InnerFibration p)
    (hW : leftFibrations (lift ω β)) (hlow : LiftsAlongParts ω β σ)
    (hret : ret ≫ vertexBase ω β (levelTuple σ 0) = partPoints.base ω β σ)
    (hsect : levelPoints ω σ 0 ≫ ret = 𝟙 _)
    (hfst : ret ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (startFunctor hleaf)) :
    ∃ g : partPoints ω (constantChain (levelTuple σ 1) 0) ⟶
        (positionRegion ω (levelTuple σ 0) (fun s => startRoot hleaf (levelPart 1 s)) :
          SSet.{w}),
      g ≫ (positionRegion ω (levelTuple σ 0) fun s => startRoot hleaf (levelPart 1 s)).ι =
          levelPoints ω σ 1 ≫ ret ∧
        Descends p ((positionRegion ω (levelTuple σ 0)
            fun s => startRoot hleaf (levelPart 1 s)).ι ≫
          vertexBase ω β (levelTuple σ 0)) g := by
  let e : Fin (π.obj ((levelTuple σ 1).obj 0)).card → Fin (π.obj ((levelTuple σ 0).obj 0)).card :=
    fun s => startRoot hleaf (levelPart 1 s)
  have he : Function.Injective e := fun s s' h => by
    have h₁ := positionMap_startRoot hleaf (levelPart 1 s)
    have h₂ := positionMap_startRoot hleaf (levelPart 1 s')
    exact Option.some_injective _ (h₁.symm.trans ((congrArg _ h).trans h₂))
  have D := fun s => (nonempty_retractedPositionData hret hfst hW hsect
    (hlow.hasBackwardLifts _) (hlow.hasBackwardLifts _) (r₁ := s)).some
  let R := positionRegion ω (levelTuple σ 0) e
  have hg : Subcomplex.range (levelPoints ω σ 1 ≫ ret) ≤ R := by
    rintro d _ ⟨z, rfl⟩
    obtain ⟨⟨⟨s⟩, x⟩, rfl⟩ := (toParts_bijective ω (levelTuple σ 1) d).2 z
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (D s).atPosition_toParts d) x
    exact h ▸ ((toRegion ω (levelTuple σ 0) e s).app d _).2
  let g := Subcomplex.lift (levelPoints ω σ 1 ≫ ret) hg
  have hgι : g ≫ R.ι = levelPoints ω σ 1 ≫ ret := Subcomplex.lift_ι _ _
  refine ⟨g, hgι, ?_⟩
  have hv : R.ι ≫ vertexBase ω β (levelTuple σ 0) =
      (R.ι ≫ pullback.snd _ ω ≫ β) ≫ lift (𝟙 B) (SSet.const (NFin.pt 1)) := by
    rw [vertexBase_eq]
    simp only [Category.assoc]
  rw [hv]
  refine descends_of_summands hp (v' := pullback.snd _ ω ≫ β)
    (fun s : ULift.{w} _ => toRegion ω (levelTuple σ 0) e s.down)
    (fun s : ULift.{w} _ => toParts ω (levelTuple σ 1) s.down)
    (toRegion_bijective ω _ he) (toParts_bijective ω (levelTuple σ 1)) ?_
    (gs := fun s => (D s.down).atPosition) (fun s => ?_) (fun s => ?_) _
  · rw [reassoc_of% hgι, retraction_snd_base hret]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) (LanglandsSpectral.restrict_snd ω _))
  · rw [← cancel_mono R.ι, Category.assoc, Category.assoc, hgι, toRegion_ι]
    exact (D s.down).atPosition_toParts
  · rw [toRegion_ι_assoc, toParts_snd_base, toParts_snd_base]
    exact isEquivalenceOver_atPosition hW (D s.down)

end SatakeTheory

end
