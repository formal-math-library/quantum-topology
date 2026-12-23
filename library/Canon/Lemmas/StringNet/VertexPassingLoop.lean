/-
A loop around the erased vertex on a coloured graph, as a graph with given colours on the two
halves of the merged edge.
-/
import Canon.Lemmas.StringNet.VertexHalves

/-!
# A loop around the erased vertex, in terms of the two halves of the merged edge

Let `M'` be the map `M` with a vertex of valency two erased. The class of a coloured graph dual
to `M` with a loop coloured `A` around the erased vertex is the class `StringNet.halvesMk` of
the graph whose strands across the two halves of the merged edge are coloured by the strand of
the first half followed by the loop, and by the loop followed by the strand of the second half:
the loop runs between the two strands that the erasure makes one
(`StringNet.loops_loopAt_mk_eq_halvesMk`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [Preadditive C] [PivotalCategoryB C] in
/-- The morphism `StringNet.splitLeg` of a coevaluation between two identifications of objects
does not change when the three colours around the two strands are replaced by equal ones. -/
theorem eqToHom_comp_splitLeg_comp_eqToHom {A₁ A₂ A₃ B₁ B₂ B₃ : C} (h₁ : A₁ = B₁)
    (h₂ : A₂ = B₂) (h₃ : A₃ = B₃) (Z Z' : C) {U V : C}
    (p : U = ((A₁ᘁ : C) ⊗ (Z ⊗ Z')) ⊗ A₃)
    (q : (((A₁ᘁ : C) ⊗ Z) ⊗ A₂) ⊗ (((A₂ᘁ : C) ⊗ Z') ⊗ A₃) = V)
    (p' : U = ((B₁ᘁ : C) ⊗ (Z ⊗ Z')) ⊗ B₃)
    (q' : (((B₁ᘁ : C) ⊗ Z) ⊗ B₂) ⊗ (((B₂ᘁ : C) ⊗ Z') ⊗ B₃) = V) :
    eqToHom p ≫ splitLeg (η_ A₂ (A₂ᘁ : C)) (A₁ᘁ : C) Z Z' A₃ ≫ eqToHom q =
      eqToHom p' ≫ splitLeg (η_ B₂ (B₂ᘁ : C)) (B₁ᘁ : C) Z Z' B₃ ≫ eqToHom q' := by
  subst h₁ h₂ h₃
  rfl

omit [Preadditive C] in
/-- The morphism `StringNet.joinLeg` of a pivotal evaluation between two identifications of
objects does not change when the three colours around the two strands are replaced by equal
ones. -/
theorem eqToHom_comp_joinLeg_comp_eqToHom {A₁ A₂ A₃ B₁ B₂ B₃ : C} (h₁ : A₁ = B₁)
    (h₂ : A₂ = B₂) (h₃ : A₃ = B₃) (Z Z' : C) {U V : C}
    (p : U = (((A₁ᘁ : C) ⊗ Z) ⊗ A₂) ⊗ (((A₂ᘁ : C) ⊗ Z') ⊗ A₃))
    (q : ((A₁ᘁ : C) ⊗ (Z ⊗ Z')) ⊗ A₃ = V)
    (p' : U = (((B₁ᘁ : C) ⊗ Z) ⊗ B₂) ⊗ (((B₂ᘁ : C) ⊗ Z') ⊗ B₃))
    (q' : ((B₁ᘁ : C) ⊗ (Z ⊗ Z')) ⊗ B₃ = V) :
    eqToHom p ≫ joinLeg (pivotalEvaluation A₂) (A₁ᘁ : C) Z Z' A₃ ≫ eqToHom q =
      eqToHom p' ≫ joinLeg (pivotalEvaluation B₂) (B₁ᘁ : C) Z Z' B₃ ≫ eqToHom q' := by
  subst h₁ h₂ h₃
  rfl

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The morphism `StringNet.mergeSplit` on a strand that is not merged, between two
identifications of objects, is an identification of objects. -/
theorem eqToHom_comp_mergeSplit_false_comp_eqToHom {A A' : C} (κ : 𝟙_ C ⟶ A ⊗ A')
    (P Z Z' S : C) {U V : C}
    (p : U = (P ⊗ mergeColour false Z Z') ⊗ (bif false then S else A))
    (q : mergeColour false ((P ⊗ Z) ⊗ A) ((A' ⊗ Z') ⊗ S) = V) (r : U = V) :
    eqToHom p ≫ mergeSplit κ P Z Z' S false ≫ eqToHom q = eqToHom r := by
  subst p
  subst q
  exact (Category.id_comp _).trans (Category.id_comp _)

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The morphism `StringNet.mergeJoin` on a strand that is not merged, between two
identifications of objects, is an identification of objects. -/
theorem eqToHom_comp_mergeJoin_false_comp_eqToHom {A A' : C} (e : A ⊗ A' ⟶ 𝟙_ C)
    (P Z Z' S : C) {U V : C}
    (p : U = mergeColour false ((P ⊗ Z) ⊗ A) ((A' ⊗ Z') ⊗ S))
    (q : (P ⊗ mergeColour false Z Z') ⊗ (bif false then S else A) = V) (r : U = V) :
    eqToHom p ≫ mergeJoin e P Z Z' S false ≫ eqToHom q = eqToHom r := by
  subst p
  subst q
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- **A loop around the erased vertex runs between the two halves of the merged strand.** The
class of a coloured graph dual to `M` with a loop coloured `A` around the erased vertex is the
class `StringNet.halvesMk` of the graph with the vertex erased, for the colours
`(𝟙ᘁ ⊗ X₁) ⊗ A` and `(Aᘁ ⊗ X₂) ⊗ 𝟙` on the two halves of the merged edge, the coevaluation of
`A` put between the two strands across the merged edge, and the pivotal evaluation of `A`
that contracts it again. -/
theorem loops_loopAt_mk_eq_halvesMk (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (A : C) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    loops k M o base (loopAt (M.vert d) A) (mk k M o base X ψ) =
      halvesMk k h ho hbase hbase' X
        (fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom)
        ((unitDual C ⊗ X (firstHalf h o')) ⊗ A) (((Aᘁ : C) ⊗ X (secondHalf h o')) ⊗ 𝟙_ C)
        (splitLeg (η_ A (Aᘁ : C)) (unitDual C) (X (firstHalf h o')) (X (secondHalf h o'))
          (𝟙_ C))
        (joinLeg (pivotalEvaluation A) (unitDual C) (X (firstHalf h o')) (X (secondHalf h o'))
          (𝟙_ C)) := by
  have ha : ∀ x : D', 𝟙_ C = loopAt (M.vert d) A (M.vert (ι x)) :=
    fun x => (loopAt_of_ne (vert_ne_vert_of_isVertexErasure h x) A).symm
  rw [loops_mk_eq_mk_eraseVertex_of_unit k h ho hbase hbase' _ ha X ψ, halvesMk_apply]
  refine (addVertexMk_congr_colour k h ho hbase hbase'
    (loopColour_loopAt_eq_halvesColour h ho A X)
    (fun e => (unitLoopIso o' (eraseVertexColour M ι d o' X) e).hom ≫
      eraseVertexLoopSplit h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha X e)
    (fun e => eraseVertexLoopJoin h ho (loopAt (M.vert d) A) (fun _ => 𝟙_ C) ha X e ≫
      (unitLoopIso o' (eraseVertexColour M ι d o' X) e).inv)
    (fun f => ψ (M.face (ι (base' f))) ≫ (wordIso h ho hbase X f).hom)).trans ?_
  congr 1
  · funext e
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
  · funext e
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

end StringNet
