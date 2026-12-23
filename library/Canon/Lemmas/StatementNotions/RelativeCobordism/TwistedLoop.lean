/-
A circle twisted together with some strands, in both directions.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnClasses
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnValue

/-!
# Circles twisted together with strands

A circle on the right of some strands gets one full twist together with them, positive or negative.
One diagram of a Kirby tangle draws the circles of both directions, so they have the same framing.

## Main definitions

* `StatementNotions.twistedLoop`: the circle.

## Main results

* `StatementNotions.hasSameFraming_twistedLoop`: the direction of the circle does not change the
  framing.
-/

open CategoryTheory MonoidalCategory Pivotal TangleB Kirby WordCategory
open TangleB.RibbonCat (ofList pt)

noncomputable section

namespace StatementNotions

/-- A circle in the direction `s` on the right of the strands of a word, which gets one full twist
together with them, positive or negative. -/
def twistedLoop (b s : Bool) (w : RibbonCat) : w ⟶ w :=
  @rightPartialTrace _ _ _ (pt s) (pt !s) (RibbonCat.pairing s) (RibbonCat.pairing' s) w w
    (match b with
      | true => (RibbonCat.twist.app (w ⊗ pt s)).hom
      | false => (RibbonCat.twist.app (w ⊗ pt s)).inv)

theorem twistedLoop_false (b : Bool) (w : List Bool) :
    twistedLoop b false (ofList w) = RibbonCat.twistedCircle (if b then 1 else -1) w := by
  cases b
  · rw [if_neg Bool.false_ne_true, RibbonCat.twistedCircle, zpow_neg_one]
    rfl
  · rw [if_pos rfl, RibbonCat.twistedCircle, zpow_one]
    rfl

/-- The full twists of a word are values of the curls of a bundle. -/
theorem mem_value_bundleKink (r : HomRel RibbonCat) (b : Bool) {n : ℕ} (w : RibbonCat)
    (hn : length ((MonoidalQuotient.functor r).obj w) = n) :
    Arrow.mk ((MonoidalQuotient.functor r).map (match b with
      | true => (RibbonCat.twist.app w).hom
      | false => (RibbonCat.twist.app w).inv)) ∈
        Ends.val (Ends.value (MonoidalQuotient r) (KirbyDiagram.bundleKink b n)) := by
  have hθ := Ends.isTwist_twist (MonoidalQuotient.isTwist_twist (r := r) RibbonCat.isTwist_twist)
  have hX := StrandCategory.curlRight_eq_curlLeft (RibbonCat.curl_strand r)
  have hc := StrandCategory.twist_eq_curlRight (RibbonCat.twist_strand r)
  cases b
  · rw [Ends.value_bundleKink_false hθ hX hc]
    exact ⟨w, hn, rfl⟩
  · rw [Ends.value_bundleKink_true hθ hc]
    exact ⟨w, hn, rfl⟩

/-- A circle on the right of `n` strands which gets one full twist together with them. -/
def circleDiagram (b : Bool) (n : ℕ) : KirbyDiagram n n :=
  (((KirbyDiagram.id n).tensor .cup).comp
    ((KirbyDiagram.bundleKink b (n + 1)).tensor (KirbyDiagram.id 1))).comp
      ((KirbyDiagram.id n).tensor .cap)

theorem value_circleDiagram (r : HomRel RibbonCat) (b : Bool) (n : ℕ) :
    Ends.value (MonoidalQuotient r) (circleDiagram b n) =
      rightPartialTrace (V := Ends.mk n) (W := Ends.mk n) (Ends.mk 1) (Ends.mk 1)
        (Ends.value (MonoidalQuotient r) (KirbyDiagram.bundleKink b (n + 1))) := by
  refine Ends.hom_ext ?_
  simp only [rightPartialTrace, circleDiagram, Ends.value]
  simp only [↓Ends.val_identity_comp, ↓Ends.val_comp_identity, Ends.val_comp, Ends.val_whiskerLeft,
    Ends.val_whiskerRight, Ends.val_tensor, Ends.val_id, Category.assoc]

/-- One diagram draws the twisted circles of both directions. -/
theorem draws_twistedLoop (b s : Bool) (w : List Bool) :
    DrawsClass (circleDiagram b w.length) (FT.classFunctor.map (twistedLoop b s (ofList w))) := by
  let r : HomRel RibbonCat := fun _ _ _ _ => False
  have hmem : Arrow.mk ((MonoidalQuotient.functor r).map (twistedLoop b s (ofList w))) ∈
      Ends.val (Ends.value (MonoidalQuotient r) (circleDiagram b w.length)) := by
    rw [value_circleDiagram, StrandCategory.mem_val_rightPartialTrace]
    exact ⟨s, ofList w, ofList w, _, rfl, rfl, mem_value_bundleKink r b (ofList w ⊗ pt s)
      (length_tensor _ _), congrArg Arrow.mk (RibbonCat.rightPartialTrace_strand r s _)⟩
  obtain ⟨v', w', F, hF, e⟩ := drawsValue _ _ hmem
  have h₁ : v' = FT.of w := congrArg Comma.left e
  have h₂ : w' = FT.of w := congrArg Comma.right e
  subst h₁ h₂
  have h : FT.wordFunctor.map F = twistedLoop b s _ :=
    MonoidalQuotient.eq_of_functor_map_eq (r := r) (fun _ _ _ _ h => h) (Arrow.mk_injective _ _ e)
  exact Eq.mpr (congrArg (DrawsClass _) ((FT.wordFunctor_map_eq_iff _ _).1 h)) hF

theorem hasSameFraming_twistedLoop (b s s' : Bool) (w : List Bool) :
    FramedHom.HasSameFraming (FT.classFunctor.map (twistedLoop b s (ofList w)))
      (FT.classFunctor.map (twistedLoop b s' (ofList w))) :=
  (draws_twistedLoop b s w).hasSameFraming (draws_twistedLoop b s' w)

end StatementNotions

end
