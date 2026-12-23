/-
The morphisms on the strands of a graph with a loop around an erased vertex.
-/
import Canon.Lemmas.StringNet.VertexPassingLoop

/-!
# The morphisms on the merged strand next to a loop around the erased vertex

A loop coloured `A` around an erased vertex, seen on the graph with the vertex erased, is put
between the two strands across the merged edge by a coevaluation of `A` and contracted again by
the pivotal evaluation. This file identifies these morphisms on the strands with
`StringNet.passIn` and `StringNet.passOut`; they do not depend on the vertices, so they serve
closed and extended surfaces alike. For the unbundled graph of an erasure the same is done in
`StringNet.unbundle_eraseVertexLoopSplit_eq_passIn`.

## Main results

* `StringNet.eraseVertexLoopSplit_loopAt_eq_passIn`,
  `StringNet.eraseVertexLoopJoin_loopAt_eq_passOut`: the two morphisms.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

section Graph

variable (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (A : C)
  (ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) A (M.vert (ι x))) (X : E → C) (e : E')

omit [Preadditive C] [PivotalCategoryB C] in
/-- The morphism that puts a loop around the erased vertex between the two strands across the
merged edge is `StringNet.passIn` of the coevaluation of its colour. -/
theorem eraseVertexLoopSplit_loopAt_eq_passIn :
    ((unitLoopIso o' (eraseVertexColour M ι d o' X) e).hom ≫
        eraseVertexLoopSplit h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha X e) ≫
      eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e)
        (funext (loopColour_loopAt_eq_halvesColour h ho A X))) =
      passIn h o' X
        (splitLeg (η_ A (Aᘁ : C)) (unitDual C) (X (firstHalf h o')) (X (secondHalf h o'))
          (𝟙_ C)) e := by
  cases he : isMerged M ι d (posDart M' o' e) with
  | true =>
    rw [passIn_of_isMerged h o' X _ he, Category.assoc]
    congr 1
    obtain rfl := eq_edgeMap_of_isMerged_posDart h o' he
    obtain ⟨p, q, hsplit⟩ := exists_eraseVertexLoopSplit_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha X (h.edgeMap (M.edge d)) _ rfl true he
    rw [hsplit, Category.assoc, Category.assoc, eqToHom_trans]
    exact eqToHom_comp_splitLeg_comp_eqToHom
      (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h _) A)
      (loopAt_of_eq (vert_faceStep_of_isMerged he) A)
      (loopAt_of_ne (vert_faceStep_faceStep_ne h he) A) _ _ _ _ _ _
  | false =>
    rw [passIn_of_isMerged_eq_false h o' X _ he, Category.assoc]
    congr 1
    obtain ⟨p, q, hsplit⟩ := exists_eraseVertexLoopSplit_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha X e _ rfl false he
    rw [hsplit, Category.assoc, Category.assoc, eqToHom_trans]
    exact eqToHom_comp_mergeSplit_false_comp_eqToHom _ _ _ _ _ _ _ _

omit [Preadditive C] in
/-- The morphism that contracts a loop around the erased vertex is `StringNet.passOut` of the
pivotal evaluation of its colour. -/
theorem eraseVertexLoopJoin_loopAt_eq_passOut :
    eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e)
        (funext (loopColour_loopAt_eq_halvesColour h ho A X))).symm ≫
      eraseVertexLoopJoin h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha X e ≫
        (unitLoopIso o' (eraseVertexColour M ι d o' X) e).inv =
      passOut h o' X
        (joinLeg (pivotalEvaluation A) (unitDual C) (X (firstHalf h o')) (X (secondHalf h o'))
          (𝟙_ C)) e := by
  cases he : isMerged M ι d (posDart M' o' e) with
  | true =>
    rw [passOut_of_isMerged h o' X _ he, ← Category.assoc]
    congr 1
    obtain rfl := eq_edgeMap_of_isMerged_posDart h o' he
    obtain ⟨p, q, hjoin⟩ := exists_eraseVertexLoopJoin_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha X (h.edgeMap (M.edge d)) _ rfl true he
    rw [hjoin, eqToHom_trans_assoc]
    exact eqToHom_comp_joinLeg_comp_eqToHom
      (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h _) A)
      (loopAt_of_eq (vert_faceStep_of_isMerged he) A)
      (loopAt_of_ne (vert_faceStep_faceStep_ne h he) A) _ _ _ _ _ _
  | false =>
    rw [passOut_of_isMerged_eq_false h o' X _ he, ← Category.assoc]
    congr 1
    obtain ⟨p, q, hjoin⟩ := exists_eraseVertexLoopJoin_eq h ho (loopAt (M.vert d) A)
      (fun _ => 𝟙_ C) ha X e _ rfl false he
    rw [hjoin, eqToHom_trans_assoc]
    exact eqToHom_comp_mergeJoin_false_comp_eqToHom _ _ _ _ _ _ _ _

end Graph

end StringNet
