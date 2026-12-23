/-
The triangle maps in the hat flavour between all pairs of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedSteps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairSurgeryModel

/-!
# Exchanges of the second handlebody on all surfaces

The triangle maps in the hat flavour between pairs of handlebodies of which the second ones differ
by an exchange of circles are natural for diffeomorphisms and for bends.

## Main definitions

* `RefinedNotions.hatHoms`: the maps.
-/

noncomputable section

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff ENNReal

namespace RefinedNotions

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

section Stage

variable (S : ModelStage) {P Q : BodyPair S.surface}

/-- The map of an exchange over a model surface. -/
def hatStage (h : IsUpperExchange P Q) : S.obj .hat P ⟶ S.obj .hat Q :=
  hatHom S.k_eq_one S.isReadOn_chart h (S.vertex .hat P) (S.vertex .hat Q)

/-- Bends and exchanges over the model surfaces. -/
theorem bendIso_hatStage (h : IsUpperExchange P Q) : (S.bendIso .hat P).hom ≫
    hatStage S.next ((h.move S.handle.base).bend S.handle.cut S.handle.dual) =
      hatStage S h ≫ (S.bendIso .hat Q).hom :=
  have h' := S.exists_disc.choose_spec.choose_spec
  comp_hatHom S.k_eq_one S.isReadOn_chart S.next.isReadOn_chart S.handle.range_cut
    S.handle.range_dual S.handle.base_chart h'.1 h'.2 h _ (S.isBend_bendIso .hat P)
    (S.isBend_bendIso .hat Q)

end Stage

/-- The maps of exchanges over the model surfaces. -/
def hatNaturalHoms : (pairModel .hat).NaturalHoms @IsUpperExchange where
  move g _ _ h := h.move g
  hom {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => hatStage (modelStage g) h
  hom_map {g} _ P _ _ _ _ h' hP hQ := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => hatHom_comp_pairMap _ _ _ h' hP hQ _ _ _ _

/-- **The maps of exchanges** of the second handlebody, in the hat flavour. -/
def hatHoms : BendHoms (pairModel .hat).toBendTheory @IsUpperExchange :=
  .ofModel hatNaturalHoms (fun K e _ _ h => h.bend K e) fun {g} P _ h => by
    cases g with
    | zero => exact (isEmpty_bodyPair.false P).elim
    | succ g =>
      dsimp only [pairModel, hatNaturalHoms]
      exact bendIso_hatStage (modelStage g) h

end RefinedNotions

end
