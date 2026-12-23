/-
The morphisms of pure exchanges between all pairs of handlebodies, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairModel
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.PureBends
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedSteps

/-!
# Pure exchanges on all surfaces

In a theory of surfaces in the hat flavour the morphisms of pure exchanges of pairs of handlebodies
are natural for diffeomorphisms, and those of simple exchanges are natural for bends.

## Main definitions

* `RefinedNotions.pureHoms`: the morphisms of pure exchanges.
* `RefinedNotions.simpleHoms`: those of simple exchanges.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding pairModel
open BasedSurface RefinedNotions.SignedNaturality
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions

/-- Simple exchanges are pure, with the trivial class of signs. -/
theorem WithoutSigns.isPureExchange {F : BasedSurface} {P Q : SignedPair F}
    (h : WithoutSigns @IsSimpleExchange P Q) : WithoutSigns @IsPureExchange P Q :=
  ⟨h.chern.isPureExchange, h.fst, h.snd⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {C : Type u} [Category.{v} C] {T : SurfaceTheory .hat C}
  (hT : T.HasPureExchanges) (B : SurfaceNecks T)

/-- The morphism of a pure exchange over a model surface. -/
def pureStage (S : ModelStage) {P Q : SignedPair S.surface} (h : WithoutSigns @IsPureExchange P Q) :
    T.stageObj S P ⟶ T.stageObj S Q :=
  pureHom S.k_eq_one S.isReadOn_chart hT h (S.vertex .hat P.chern) (S.vertex .hat Q.chern)

/-- **The morphisms of pure exchanges**, with the trivial class of signs. -/
def pureHoms : B.pairModel.NaturalHoms (WithoutSigns @IsPureExchange) where
  move g _ _ h := h.move g (·.move g)
  hom {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => pureStage hT (modelStage g) h
  hom_map {g} _ P _ _ _ h h' hP hQ := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => pureHom_comp_pairHom _ _ _ _ hT h h' hP hQ _ _ _ _

/-- **The morphisms of simple exchanges**, with the trivial class of signs. -/
def simpleHoms : BendHoms B.pairModel.toBendTheory (WithoutSigns @IsSimpleExchange) :=
  .ofModel
    { move g _ _ h := h.move g (·.move g)
      hom h := (pureHoms hT B).hom h.isPureExchange
      hom_map f _ _ _ _ h h' := (pureHoms hT B).hom_map f h.isPureExchange h'.isPureExchange }
    (fun K e _ _ h => h.bend K e (·.bend K e)) fun {g} P _ h => by
      cases g with
      | zero => exact (isEmpty_bodyPair.false P.chern).elim
      | succ g =>
        let S := modelStage g
        have h₁ := (h.move S.handle.base (·.move _)).bend S.handle.cut S.handle.dual (·.bend _ _)
        have h' := S.exists_disc.choose_spec.choose_spec
        exact comp_pureHom hT h'.1 h'.2 h.chern h.isPureExchange h₁.isPureExchange
          (B.exists_isStageBend S P).choose_spec (B.exists_isStageBend S _).choose_spec

end RefinedNotions
