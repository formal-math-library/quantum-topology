/-
The sliced diagram of a sweep draws the ribbon diagram of the sweep.
-/
import Canon.Lemmas.Links2.Proofs.RibbonTangles.DrawnWord
import Canon.Lemmas.RibbonDiagram.FreeValueLift
import Canon.Lemmas.RibbonDiagram.Proofs.DrawnLink.Word

/-!
# The ribbon diagram of a sweep and its slices

A sweep is an expression for a ribbon diagram (`RibbonDiagramB.Sweep.diagram`) and also a sliced
diagram (`RibbonDiagramB.Sweep.sliced`).  With the colours lifted to the ribbon category that the
ribbon graphs generate, the slices draw the expression
(`Published2.Links.RibbonTangles.IsDrawnBy`).

## Main results

* `RibbonDiagramB.Sweep.isDrawnBy`: the slices of a sweep draw its ribbon diagram.
-/

universe v u

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open RibbonDiagramB RibbonDiagramB.OtherBridge Published2.Links.RibbonTangles

namespace RibbonDiagramB

attribute [local instance] Row.rightRigid

section Beside

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An elementary diagram beside other strands, between rebracketings. -/
private theorem isDrawnBy_beside {X Y Z W : FreeMonoidalCategory (C × Bool)}
    (R : FreeMonoidalCategory (C × Bool)) {T : RibbonDiagramB C X Y}
    {w : List (Slice C (BracketedColour C))} (hT : IsDrawnBy T w) (q : Z ⟶ X ⊗ R)
    (q' : Y ⊗ R ⟶ W) :
    IsDrawnBy ((RibbonDiagramB.struct q).comp ((T.tensor (RibbonDiagramB.id R)).comp
      (RibbonDiagramB.struct q'))) (w.map (Slice.whisker · [] (ends R))) := by
  have h := (isDrawnBy_struct q).comp ((hT.tensor (isDrawnBy_id R)).comp (isDrawnBy_struct q'))
  simpa only [List.nil_append, List.append_nil, List.map_nil] using h

/-- The full twist of one strand. -/
private theorem isDrawnBy_twist (a : C × Bool) :
    IsDrawnBy (RibbonDiagramB.twist (.of a)) (curlWord a true) :=
  ⟨⟨curlWord a true, isPath_curlWord a true⟩, twistHom_eq_curlHom a, rfl⟩

/-- The opposite full twist of one strand. -/
private theorem isDrawnBy_twistInv (a : C × Bool) :
    IsDrawnBy (RibbonDiagramB.twistInv (.of a)) (curlWord a false) :=
  ⟨⟨curlWord a false, isPath_curlWord a false⟩, twistIso_inv_singleton a, rfl⟩

end Beside

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem ends_liftRow_flatRow : ∀ r : List (C × Bool),
    ends (liftRow (flatRow r)) = r.map (Prod.map liftColour _root_.id)
  | [] => rfl
  | a :: r => congrArg (liftEnd a :: ·) (ends_liftRow_flatRow r)

/-- The slices of an event of a sweep draw its ribbon diagram, the colours being lifted. -/
theorem SweepStep.isDrawnBy : ∀ {r r' : List (C × Bool)} (t : SweepStep C r r'),
    IsDrawnBy (liftExpr t.diagram) (t.word.map (Slice.colourStrands liftColour))
  | _, _, .cup V r => by
    have h := isDrawnBy_beside (liftRow (flatRow r)) (T := RibbonDiagramB.cup (liftColour V))
      (w := [⟨[], .cup (liftColour V, true), []⟩]) ⟨_, rfl, rfl⟩
      ((liftRowFunctor C).map (λ_ (flatRow r)).inv) ((liftRowFunctor C).map (α_ (.of (V, true))
        (.of (V, false)) (flatRow r)).hom)
    rw [ends_liftRow_flatRow] at h
    exact h
  | _, _, .cap V r => by
    have h := isDrawnBy_beside (liftRow (flatRow r)) (T := RibbonDiagramB.cap (liftColour V))
      (w := [⟨[], .cap (liftColour V, false), []⟩]) ⟨_, rfl, rfl⟩
      ((liftRowFunctor C).map (α_ (.of (V, false)) (.of (V, true)) (flatRow r)).inv)
      ((liftRowFunctor C).map (λ_ (flatRow r)).hom)
    rw [ends_liftRow_flatRow] at h
    exact h
  | _, _, .cross false a b r => by
    have h := isDrawnBy_beside (liftRow (flatRow r))
      (isDrawnBy_crossing (.of (liftEnd a)) (.of (liftEnd b)))
      ((liftRowFunctor C).map (α_ (.of a) (.of b) (flatRow r)).inv)
      ((liftRowFunctor C).map (α_ (.of b) (.of a) (flatRow r)).hom)
    rw [ends_liftRow_flatRow] at h
    exact h
  | _, _, .cross true a b r => by
    have h := isDrawnBy_beside (liftRow (flatRow r))
      (T := RibbonDiagramB.crossingInv (.of (liftEnd b)) (.of (liftEnd a)))
      (w := [⟨[], .crossing (liftEnd a) (liftEnd b) false, []⟩])
      ⟨crossingDiagram false (lineRow (.of (liftEnd a))) (lineRow (.of (liftEnd b))), rfl, rfl⟩
      ((liftRowFunctor C).map (α_ (.of a) (.of b) (flatRow r)).inv)
      ((liftRowFunctor C).map (α_ (.of b) (.of a) (flatRow r)).hom)
    rw [ends_liftRow_flatRow] at h
    exact h
  | _, _, .curl false a r => by
    have h := (isDrawnBy_twist (liftEnd a)).tensor (isDrawnBy_id (liftRow (flatRow r)))
    rw [ends_liftRow_flatRow] at h
    exact h
  | _, _, .curl true a r => by
    have h := (isDrawnBy_twistInv (liftEnd a)).tensor (isDrawnBy_id (liftRow (flatRow r)))
    rw [ends_liftRow_flatRow] at h
    exact h
  | _, _, .shift x t => by
    have h := (isDrawnBy_id (.of (liftEnd x))).tensor t.isDrawnBy
    rw [List.map_nil, List.nil_append, List.map_map] at h
    rw [SweepStep.word, List.map_map]
    refine (congrArg (IsDrawnBy _) (List.map_congr_left fun y _ => ?_)).mp h
    simp [Slice.colourStrands, Slice.whisker, ends, liftEnd, Prod.map]

/-- The slices of a sweep draw its ribbon diagram, the colours being lifted. -/
theorem Sweep.isDrawnBy : ∀ {r r' : List (C × Bool)} (S : Sweep C r r'),
    IsDrawnBy (liftExpr S.diagram) (S.sliced.slices.map (Slice.colourStrands liftColour))
  | _, _, .nil r => isDrawnBy_id _
  | _, _, .cons t S => by
    rw [Sweep.sliced, List.map_append]
    exact t.isDrawnBy.comp S.isDrawnBy

end RibbonDiagramB
