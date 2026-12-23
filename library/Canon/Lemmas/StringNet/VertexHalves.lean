/-
Coloured graphs with given colours on the two halves of the merged edge of a vertex erasure.
-/
import Canon.Lemmas.StringNet.LoopAdditive
import Canon.Lemmas.StringNet.VertexAdd
import Canon.Lemmas.StringNet.VertexLoopForm

/-!
# The two halves of the merged edge

When a vertex of valency two is erased from a cell decomposition, the two edges at the vertex,
the two halves of the merged edge, become one edge. This file describes the coloured graphs
dual to the old decomposition that are made from a graph dual to the new one by a morphism from
the strand across the merged edge, between two strands coloured by the unit object, to a tensor
product `Y₁ ⊗ Y₂`, and by a morphism back: the strand across the first half is coloured `Y₁`
and the strand across the second half `Y₂`. Their classes in the string-net space are bilinear
in the two morphisms, and tensor products of two morphisms may be moved from the first morphism
to the second. The graph with a loop around the erased vertex has colours of this form.

## Main definitions

* `StringNet.firstHalf`, `StringNet.secondHalf`: the two halves of the merged edge.
* `StringNet.halvesColour`: the colours with `Y₁`, `Y₂` on the two halves.
* `StringNet.passIn`, `StringNet.passOut`: the families of morphisms on the strands of the new
  graph that a morphism to `Y₁ ⊗ Y₂` and a morphism from `Y₁ ⊗ Y₂` give.
* `StringNet.halvesMk`: the class of the coloured graph, as a bilinear map.

## Main results

* `StringNet.halvesMk_comp_tensorHom`: tensor products of two morphisms move from the first
  argument of `StringNet.halvesMk` to the second.
* `StringNet.loopColour_loopAt_eq_halvesColour`: the colours of a graph with a loop around the
  erased vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Pick

variable {C : Type u} [Category.{v} C]

/-- One of three objects, selected by two Booleans: the second object when the second Boolean
is `true`; otherwise the first object when the first Boolean is `true`, and the third object
when both are `false`. -/
def pick : Bool → Bool → C → C → C → C
  | _, true, _, Y₂, _ => Y₂
  | true, false, Y₁, _, _ => Y₁
  | false, false, _, _, W => W

/-- Two morphisms on the first two of the three objects of `StringNet.pick`, as a morphism on
the selected object: the identity when the third object is selected. -/
def pickHom : ∀ (b c : Bool) {Y₁ Y₁' Y₂ Y₂' : C} (W : C), (Y₁ ⟶ Y₁') → (Y₂ ⟶ Y₂') →
    (pick b c Y₁ Y₂ W ⟶ pick b c Y₁' Y₂' W)
  | true, true, _, _, _, _, _, _, g₂ => g₂
  | false, true, _, _, _, _, _, _, g₂ => g₂
  | true, false, _, _, _, _, _, g₁, _ => g₁
  | false, false, _, _, _, _, W, _, _ => 𝟙 W

variable [MonoidalCategory C]

/-- The colour of `StringNet.mergeColour` made from two selections of `StringNet.pick`, when
two colours are merged exactly if the first selection is the first object and then the second
selection is the second object: the tensor product of the two objects. -/
theorem mergeColour_pick_of_true : ∀ (a b₁ c₁ b₂ c₂ : Bool) (Y₁ Y₂ W W' : C), a = true →
    b₁ = a → c₁ = false → (a = true → c₂ = true) →
    mergeColour a (pick b₁ c₁ Y₁ Y₂ W) (pick b₂ c₂ Y₁ Y₂ W') = Y₁ ⊗ Y₂
  | true, true, false, true, true, _, _, _, _, _, _, _, _ => rfl
  | true, true, false, false, true, _, _, _, _, _, _, _, _ => rfl
  | true, true, false, _, false, _, _, _, _, _, _, _, h => absurd (h rfl) Bool.false_ne_true

/-- The colour of `StringNet.mergeColour` made from two selections of `StringNet.pick`, when
no colours are merged and the first selection is the third object: that object. -/
theorem mergeColour_pick_of_false : ∀ (a b₁ c₁ b₂ c₂ : Bool) (Y₁ Y₂ W W' : C), a = false →
    b₁ = a → c₁ = false →
    mergeColour a (pick b₁ c₁ Y₁ Y₂ W) (pick b₂ c₂ Y₁ Y₂ W') = W
  | false, false, false, _, _, _, _, _, _, _, _, _ => rfl

/-- The morphism of `StringNet.mergeHom` made from two morphisms of `StringNet.pickHom` on the
merged colours: the tensor product of the two morphisms. -/
theorem mergeHom_pickHom_of_true : ∀ (a b₁ c₁ b₂ c₂ : Bool) {Y₁ Y₁' Y₂ Y₂' : C} (W W' : C)
    (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂') (ha : a = true) (h₁ : b₁ = a) (h₂ : c₁ = false)
    (h₃ : a = true → c₂ = true),
    mergeHom a (pickHom b₁ c₁ W g₁ g₂) (pickHom b₂ c₂ W' g₁ g₂) =
      eqToHom (mergeColour_pick_of_true a b₁ c₁ b₂ c₂ Y₁ Y₂ W W' ha h₁ h₂ h₃) ≫ (g₁ ⊗ₘ g₂) ≫
        eqToHom (mergeColour_pick_of_true a b₁ c₁ b₂ c₂ Y₁' Y₂' W W' ha h₁ h₂ h₃).symm
  | true, true, false, true, true, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  | true, true, false, false, true, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  | true, true, false, _, false, _, _, _, _, _, _, _, _, _, _, _, h =>
    absurd (h rfl) Bool.false_ne_true

/-- The morphism of `StringNet.mergeHom` made from two morphisms of `StringNet.pickHom` on a
colour that is not merged and is the third object: the identity. -/
theorem mergeHom_pickHom_of_false : ∀ (a b₁ c₁ b₂ c₂ : Bool) {Y₁ Y₁' Y₂ Y₂' : C} (W W' : C)
    (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂') (ha : a = false) (h₁ : b₁ = a) (h₂ : c₁ = false),
    mergeHom a (pickHom b₁ c₁ W g₁ g₂) (pickHom b₂ c₂ W' g₁ g₂) =
      eqToHom ((mergeColour_pick_of_false a b₁ c₁ b₂ c₂ Y₁ Y₂ W W' ha h₁ h₂).trans
        (mergeColour_pick_of_false a b₁ c₁ b₂ c₂ Y₁' Y₂' W W' ha h₁ h₂).symm)
  | false, false, false, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl

end Pick

section Halves

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

/-- No dart of the map with a vertex erased starts at the erased vertex. -/
theorem vert_ne_vert_of_isVertexErasure (h : M.IsVertexErasure M' ι d) (x : D') :
    M.vert (ι x) ≠ M.vert d := by
  have h1 : M.vert (ι x) ∈ Set.range h.vertMap := ⟨M'.vert x, h.vertMap_vert x⟩
  rw [h.range_vertMap] at h1
  exact h1

/-- The second side after an end of the merged edge does not start at the erased vertex. -/
theorem vert_faceStep_faceStep_ne (h : M.IsVertexErasure M' ι d) {y : D'}
    (hy : isMerged M ι d y = true) :
    M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι y))) ≠ M.vert d := by
  rw [← h.faceStep_of_eq y ((isMerged_eq_true_iff y).1 hy)]
  exact vert_ne_vert_of_isVertexErasure h _

/-- The first half of the merged edge: the one of the two edges at the erased vertex that the
strand across the merged edge, from the left of its positive dart to the right, meets first. -/
noncomputable def firstHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M') : E :=
  M.edge (ι (posDart M' o' (h.edgeMap (M.edge d))))

/-- The second half of the merged edge: the one of the two edges at the erased vertex that the
strand across the merged edge meets last. -/
noncomputable def secondHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M') : E :=
  M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (h.edgeMap (M.edge d)))))

/-- Whether an edge of the old map is the first half of the merged edge. -/
noncomputable def isFirstHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (e : E) :
    Bool :=
  open Classical in decide (e = firstHalf h o')

/-- An edge that is a first half is the first half. -/
theorem eq_firstHalf_of_isFirstHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {e : E} (he : isFirstHalf h o' e = true) : e = firstHalf h o' := by
  classical
  exact of_decide_eq_true he

/-- An edge that is a second half is the second half. -/
theorem eq_secondHalf_of_isSecondHalf (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {e : E} (he : isSecondHalf h o' e = true) : e = secondHalf h o' := by
  classical
  exact of_decide_eq_true he

/-- The edge of the old map of the positive dart of an edge of the new map is the first half
of the merged edge exactly when the edge of the new map is the merged edge. -/
theorem isFirstHalf_edge_posDart (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (e : E') :
    isFirstHalf h o' (M.edge (ι (posDart M' o' e))) = isMerged M ι d (posDart M' o' e) := by
  classical
  rw [Bool.eq_iff_iff]
  unfold isFirstHalf
  rw [decide_eq_true_iff]
  constructor
  · intro hc
    have h1 : e = h.edgeMap (M.edge d) := by
      have h2 := congrArg h.edgeMap hc
      rwa [firstHalf, edgeMap_edge_posDart, edgeMap_edge_posDart] at h2
    rw [h1]
    exact isMerged_posDart_edgeMap h o'
  · intro hc
    rw [eq_edgeMap_of_isMerged_posDart h o' hc]
    rfl

/-- The two edges at the erased vertex are the two halves of the merged edge. -/
theorem edge_eq_firstHalf_or (h : M.IsVertexErasure M' ι d) (o' : Orientation M') :
    (M.edge d = firstHalf h o' ∧ M.edge (M.rot d) = secondHalf h o') ∨
      (M.edge (M.rot d) = firstHalf h o' ∧ M.edge d = secondHalf h o') := by
  rcases (isMerged_eq_true_iff _).1 (isMerged_posDart_edgeMap h o') with h1 | h1
  · left
    unfold firstHalf secondHalf
    rw [h1, h.faceStep_flip, M.edge_flip_eq]
    exact ⟨rfl, rfl⟩
  · right
    unfold firstHalf secondHalf
    rw [h1, CombinatorialMapB.faceStep_flip_rot, M.edge_flip_eq]
    exact ⟨rfl, rfl⟩

/-- An edge of the old map that is not a half of the merged edge is not at the erased
vertex. -/
theorem ne_edge_of_isFirstHalf_eq_false (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {e : E} (h1 : isFirstHalf h o' e = false) (h2 : isSecondHalf h o' e = false) :
    e ≠ M.edge d ∧ e ≠ M.edge (M.rot d) := by
  classical
  have h1' : e ≠ firstHalf h o' := of_decide_eq_false h1
  have h2' : e ≠ secondHalf h o' := of_decide_eq_false h2
  rcases edge_eq_firstHalf_or h o' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨fun hc => h1' (hc.trans h3), fun hc => h2' (hc.trans h4)⟩
  · exact ⟨fun hc => h2' (hc.trans h4), fun hc => h1' (hc.trans h3)⟩

/-- A dart of the old map that starts at the erased vertex is an end of one of the two edges
at the erased vertex. -/
theorem edge_eq_of_vert_eq (h : M.IsVertexErasure M' ι d) {x : D} (hx : M.vert x = M.vert d) :
    M.edge x = M.edge d ∨ M.edge x = M.edge (M.rot d) := by
  have h1 : x ∉ Set.range ι := by
    rintro ⟨x', rfl⟩
    exact vert_ne_vert_of_isVertexErasure h x' hx
  rcases h.mem_of_notMem_range h1 with h2 | h2
  · exact Or.inl (by rw [h2])
  · exact Or.inr (by rw [h2])

/-- The positive dart of an edge of the old map that is not a half of the merged edge does not
start at the erased vertex, and neither does the side after it. -/
theorem vert_posDart_ne (h : M.IsVertexErasure M' ι d) (o : Orientation M)
    (o' : Orientation M') {e : E} (h1 : isFirstHalf h o' e = false)
    (h2 : isSecondHalf h o' e = false) :
    M.vert (posDart M o e) ≠ M.vert d ∧
      M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)) ≠ M.vert d := by
  obtain ⟨h3, h4⟩ := ne_edge_of_isFirstHalf_eq_false h o' h1 h2
  constructor
  · intro hc
    rcases edge_eq_of_vert_eq h hc with h5 | h5
    · exact h3 ((edge_posDart M o e).symm.trans h5)
    · exact h4 ((edge_posDart M o e).symm.trans h5)
  · intro hc
    rw [← vert_flip_eq_vert_next] at hc
    rcases edge_eq_of_vert_eq h hc with h5 | h5
    · rw [M.edge_flip_eq] at h5
      exact h3 ((edge_posDart M o e).symm.trans h5)
    · rw [M.edge_flip_eq] at h5
      exact h4 ((edge_posDart M o e).symm.trans h5)

/-- The positive dart of the first half of the merged edge is the positive dart of the merged
edge. -/
theorem posDart_firstHalf (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) :
    posDart M o (firstHalf h o') = ι (posDart M' o' (h.edgeMap (M.edge d))) :=
  posDart_edge_of_pos M o (by rw [← ho, apply_posDart])

/-- The positive dart of the second half of the merged edge is the side after the positive
dart of the merged edge. -/
theorem posDart_secondHalf (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) :
    posDart M o (secondHalf h o') =
      (M.rot⁻¹ * M.flip) (ι (posDart M' o' (h.edgeMap (M.edge d)))) :=
  posDart_edge_of_pos M o (by
    rw [apply_faceStep_of_isMerged h ho (isMerged_posDart_edgeMap h o'), apply_posDart])

end Halves

section Colour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

/-- The colours of a graph dual to the old map with the colour `Y₁` on the strand across the
first half of the merged edge, the colour `Y₂` on the strand across the second half, and on
every other strand the colour `X e` between two strands coloured by the unit object. -/
noncomputable def halvesColour (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (X : E → C) (Y₁ Y₂ : C) (e : E) : C :=
  pick (isFirstHalf h o' e) (isSecondHalf h o' e) Y₁ Y₂ ((unitDual C ⊗ X e) ⊗ 𝟙_ C)

/-- Two morphisms on the strands across the two halves of the merged edge, as a family of
morphisms on the strands of `StringNet.halvesColour`. -/
noncomputable def halvesHom (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₁' Y₂ Y₂' : C} (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂') (e : E) :
    halvesColour h o' X Y₁ Y₂ e ⟶ halvesColour h o' X Y₁' Y₂' e :=
  pickHom (isFirstHalf h o' e) (isSecondHalf h o' e) ((unitDual C ⊗ X e) ⊗ 𝟙_ C) g₁ g₂

/-- The strand across the merged edge of the graph with colours `StringNet.halvesColour`, with
the vertex erased, has the colour `Y₁ ⊗ Y₂`. -/
theorem eraseVertexColour_halvesColour_of_isMerged (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) (Y₁ Y₂ : C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = true) :
    eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e = Y₁ ⊗ Y₂ :=
  mergeColour_pick_of_true _ _ _ _ _ _ _ _ _ he (isFirstHalf_edge_posDart h o' e)
    (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o')

/-- A strand away from the merged edge of the graph with colours `StringNet.halvesColour`, with
the vertex erased, has its colour between two strands coloured by the unit object. -/
theorem eraseVertexColour_halvesColour_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) (Y₁ Y₂ : C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = false) :
    eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e =
      (unitDual C ⊗ X (M.edge (ι (posDart M' o' e)))) ⊗ 𝟙_ C :=
  mergeColour_pick_of_false _ _ _ _ _ _ _ _ _ he (isFirstHalf_edge_posDart h o' e)
    (isSecondHalf_edge_posDart h o' e)

/-- On the strand across the merged edge the family `StringNet.halvesHom` is the tensor
product of the two morphisms. -/
theorem eraseVertexHom_halvesHom_of_isMerged (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {Y₁ Y₁' Y₂ Y₂' : C} (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂')
    {e : E'} (he : isMerged M ι d (posDart M' o' e) = true) :
    eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e =
      eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ he) ≫ (g₁ ⊗ₘ g₂) ≫
        eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁' Y₂' he).symm :=
  mergeHom_pickHom_of_true _ _ _ _ _ _ _ g₁ g₂ he (isFirstHalf_edge_posDart h o' e)
    (isSecondHalf_edge_posDart h o' e) (isSecondHalf_edge_faceStep h o')

/-- On a strand away from the merged edge the family `StringNet.halvesHom` is the identity. -/
theorem eraseVertexHom_halvesHom_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {Y₁ Y₁' Y₂ Y₂' : C} (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂')
    {e : E'} (he : isMerged M ι d (posDart M' o' e) = false) :
    eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e =
      eqToHom ((eraseVertexColour_halvesColour_of_isMerged_eq_false h o' X Y₁ Y₂ he).trans
        (eraseVertexColour_halvesColour_of_isMerged_eq_false h o' X Y₁' Y₂' he).symm) :=
  mergeHom_pickHom_of_false _ _ _ _ _ _ _ g₁ g₂ he (isFirstHalf_edge_posDart h o' e)
    (isSecondHalf_edge_posDart h o' e)

omit [RightRigidCategory C] in
/-- The colour of the strand across the merged edge of a graph with the vertex erased: the
colour of the first half, then the colour of the second half. -/
theorem eraseVertexColour_of_isMerged_posDart (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {e : E'} (he : isMerged M ι d (posDart M' o' e) = true) :
    eraseVertexColour M ι d o' X e = X (firstHalf h o') ⊗ X (secondHalf h o') := by
  obtain rfl := eq_edgeMap_of_isMerged_posDart h o' he
  unfold eraseVertexColour
  rw [he]
  rfl

omit [RightRigidCategory C] in
/-- The colour of a strand away from the merged edge of a graph with the vertex erased. -/
theorem eraseVertexColour_of_isMerged_posDart_eq_false (o' : Orientation M') (X : E → C)
    {e : E'} (he : isMerged M ι d (posDart M' o' e) = false) :
    eraseVertexColour M ι d o' X e = X (M.edge (ι (posDart M' o' e))) := by
  unfold eraseVertexColour
  rw [he]
  rfl

/-- The colours of a graph after a loop coloured `A` has been added around the erased vertex
are the colours `StringNet.halvesColour` with the strand across the first half between a unit
strand and the loop, and the strand across the second half between the loop and a unit
strand. -/
theorem loopColour_loopAt_eq_halvesColour (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (A : C) (X : E → C) (e : E) :
    loopColour o (loopAt (M.vert d) A) X e =
      halvesColour h o' X ((unitDual C ⊗ X (firstHalf h o')) ⊗ A)
        (((Aᘁ : C) ⊗ X (secondHalf h o')) ⊗ 𝟙_ C) e := by
  unfold halvesColour
  cases h2 : isSecondHalf h o' e with
  | true =>
    obtain rfl := eq_secondHalf_of_isSecondHalf h o' h2
    have h3 : loopColour o (loopAt (M.vert d) A) X (secondHalf h o') =
        ((Aᘁ : C) ⊗ X (secondHalf h o')) ⊗ 𝟙_ C := by
      unfold loopColour
      rw [posDart_secondHalf h ho,
        loopAt_of_eq (vert_faceStep_of_isMerged (isMerged_posDart_edgeMap h o')),
        loopAt_of_ne (vert_faceStep_faceStep_ne h (isMerged_posDart_edgeMap h o'))]
    rw [h3]
    cases isFirstHalf h o' (secondHalf h o') <;> rfl
  | false =>
    cases h1 : isFirstHalf h o' e with
    | true =>
      obtain rfl := eq_firstHalf_of_isFirstHalf h o' h1
      unfold loopColour
      rw [posDart_firstHalf h ho, loopAt_of_ne (vert_ne_vert_of_isVertexErasure h _),
        loopAt_of_eq (vert_faceStep_of_isMerged (isMerged_posDart_edgeMap h o'))]
      rfl
    | false =>
      obtain ⟨h3, h4⟩ := vert_posDart_ne h o o' h1 h2
      unfold loopColour
      rw [loopAt_of_ne h3, loopAt_of_ne h4]
      rfl

end Colour

section Pass

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o' : Orientation M'}

/-- The colour of the strand across the merged edge of a graph with the vertex erased, between
two strands coloured by the unit object. -/
theorem loopColour_unit_eraseVertexColour_of_isMerged (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {e : E'} (he : isMerged M ι d (posDart M' o' e) = true) :
    loopColour o' (fun _ : V' => 𝟙_ C) (eraseVertexColour M ι d o' X) e =
      (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C :=
  congrArg (fun Z => (unitDual C ⊗ Z) ⊗ 𝟙_ C) (eraseVertexColour_of_isMerged_posDart h o' X he)

/-- The colour of a strand away from the merged edge of a graph with the vertex erased, between
two strands coloured by the unit object, is its colour in the graph with the colours
`StringNet.halvesColour`, with the vertex erased. -/
theorem loopColour_unit_eraseVertexColour_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) (Y₁ Y₂ : C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = false) :
    loopColour o' (fun _ : V' => 𝟙_ C) (eraseVertexColour M ι d o' X) e =
      eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e :=
  (congrArg (fun Z => (unitDual C ⊗ Z) ⊗ 𝟙_ C)
    (eraseVertexColour_of_isMerged_posDart_eq_false o' X he)).trans
      (eraseVertexColour_halvesColour_of_isMerged_eq_false h o' X Y₁ Y₂ he).symm

/-- The morphism `StringNet.passIn` without the strands coloured by the unit object, for an
edge that is (`true`) or is not (`false`) the merged edge. -/
noncomputable def passInAux (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂) (e : E') :
    ∀ b : Bool, isMerged M ι d (posDart M' o' e) = b →
      (loopColour o' (fun _ : V' => 𝟙_ C) (eraseVertexColour M ι d o' X) e ⟶
        eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e)
  | true, hb =>
      eqToHom (loopColour_unit_eraseVertexColour_of_isMerged h o' X hb) ≫ ex ≫
        eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ hb).symm
  | false, hb =>
      eqToHom (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' X Y₁ Y₂ hb)

/-- The morphism `StringNet.passOut` without the strands coloured by the unit object, for an
edge that is (`true`) or is not (`false`) the merged edge. -/
noncomputable def passOutAux (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) (e : E') :
    ∀ b : Bool, isMerged M ι d (posDart M' o' e) = b →
      (eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e ⟶
        loopColour o' (fun _ : V' => 𝟙_ C) (eraseVertexColour M ι d o' X) e)
  | true, hb =>
      eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ hb) ≫ co ≫
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged h o' X hb).symm
  | false, hb =>
      eqToHom (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' X Y₁ Y₂ hb).symm

/-- The family of morphisms from the strands of a graph with the vertex erased to the strands
of the graph with the colours `StringNet.halvesColour`, with the vertex erased, that a morphism
`ex` to `Y₁ ⊗ Y₂` gives: on the strand across the merged edge, the strand is put between two
strands coloured by the unit object and `ex` is applied; every other strand is put between two
strands coloured by the unit object. -/
noncomputable def passIn (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂) (e : E') :
    eraseVertexColour M ι d o' X e ⟶ eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e :=
  (unitLoopIso o' (eraseVertexColour M ι d o' X) e).hom ≫ passInAux h o' X ex e _ rfl

/-- The family of morphisms from the strands of the graph with the colours
`StringNet.halvesColour`, with the vertex erased, to the strands of a graph with the vertex
erased that a morphism `co` from `Y₁ ⊗ Y₂` gives: on the strand across the merged edge, `co` is
applied and the two strands coloured by the unit object are removed; on every other strand the
two strands coloured by the unit object are removed. -/
noncomputable def passOut (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) (e : E') :
    eraseVertexColour M ι d o' (halvesColour h o' X Y₁ Y₂) e ⟶ eraseVertexColour M ι d o' X e :=
  passOutAux h o' X co e _ rfl ≫ (unitLoopIso o' (eraseVertexColour M ι d o' X) e).inv

/-- The morphism `StringNet.passIn` on the strand across the merged edge. -/
theorem passIn_of_isMerged (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = true) :
    passIn h o' X ex e =
      (unitLoopIso o' (eraseVertexColour M ι d o' X) e).hom ≫
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged h o' X he) ≫ ex ≫
        eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ he).symm := by
  have key : ∀ (b : Bool) (hb : isMerged M ι d (posDart M' o' e) = b),
      passInAux h o' X ex e b hb =
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged h o' X he) ≫ ex ≫
        eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ he).symm
    | true, _ => rfl
    | false, hb => absurd (hb.symm.trans he) Bool.false_ne_true
  exact congrArg _ (key _ rfl)

/-- The morphism `StringNet.passIn` on a strand away from the merged edge. -/
theorem passIn_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (X : E → C) {Y₁ Y₂ : C}
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = false) :
    passIn h o' X ex e =
      (unitLoopIso o' (eraseVertexColour M ι d o' X) e).hom ≫
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' X Y₁ Y₂ he) := by
  have key : ∀ (b : Bool) (hb : isMerged M ι d (posDart M' o' e) = b),
      passInAux h o' X ex e b hb =
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' X Y₁ Y₂ he)
    | false, _ => rfl
    | true, hb => absurd (he.symm.trans hb) Bool.false_ne_true
  exact congrArg _ (key _ rfl)

/-- The morphism `StringNet.passOut` on the strand across the merged edge. -/
theorem passOut_of_isMerged (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = true) :
    passOut h o' X co e =
      (eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ he) ≫ co ≫
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged h o' X he).symm) ≫
        (unitLoopIso o' (eraseVertexColour M ι d o' X) e).inv := by
  have key : ∀ (b : Bool) (hb : isMerged M ι d (posDart M' o' e) = b),
      passOutAux h o' X co e b hb =
        eqToHom (eraseVertexColour_halvesColour_of_isMerged h o' X Y₁ Y₂ he) ≫ co ≫
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged h o' X he).symm
    | true, _ => rfl
    | false, hb => absurd (hb.symm.trans he) Bool.false_ne_true
  exact congrArg (· ≫ _) (key _ rfl)

/-- The morphism `StringNet.passOut` on a strand away from the merged edge. -/
theorem passOut_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    (X : E → C) {Y₁ Y₂ : C}
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) {e : E'}
    (he : isMerged M ι d (posDart M' o' e) = false) :
    passOut h o' X co e =
      eqToHom (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' X Y₁ Y₂ he).symm ≫
        (unitLoopIso o' (eraseVertexColour M ι d o' X) e).inv := by
  have key : ∀ (b : Bool) (hb : isMerged M ι d (posDart M' o' e) = b),
      passOutAux h o' X co e b hb =
        eqToHom (loopColour_unit_eraseVertexColour_of_isMerged_eq_false h o' X Y₁ Y₂ he).symm
    | false, _ => rfl
    | true, hb => absurd (he.symm.trans hb) Bool.false_ne_true
  exact congrArg (· ≫ _) (key _ rfl)

/-- A tensor product of two morphisms on the strands across the two halves of the merged edge,
after `StringNet.passIn`, is `StringNet.passIn` of the composite. -/
theorem passIn_comp_eraseVertexHom_halvesHom (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂)
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁' ⊗ Y₂')
    (e : E') :
    passIn h o' X ex e ≫ eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e =
      passIn h o' X (ex ≫ (g₁ ⊗ₘ g₂)) e := by
  cases he : isMerged M ι d (posDart M' o' e) with
  | true =>
    rw [passIn_of_isMerged h o' X ex he, passIn_of_isMerged h o' X _ he,
      eraseVertexHom_halvesHom_of_isMerged h o' X g₁ g₂ he]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | false =>
    rw [passIn_of_isMerged_eq_false h o' X ex he, passIn_of_isMerged_eq_false h o' X _ he,
      eraseVertexHom_halvesHom_of_isMerged_eq_false h o' X g₁ g₂ he]
    simp only [Category.assoc, eqToHom_trans]

/-- A tensor product of two morphisms on the strands across the two halves of the merged edge,
before `StringNet.passOut`, is `StringNet.passOut` of the composite. -/
theorem eraseVertexHom_halvesHom_comp_passOut (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (X : E → C) {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂)
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C)
    (e : E') :
    eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e ≫ passOut h o' X co e =
      passOut h o' X ((g₁ ⊗ₘ g₂) ≫ co) e := by
  cases he : isMerged M ι d (posDart M' o' e) with
  | true =>
    rw [passOut_of_isMerged h o' X co he, passOut_of_isMerged h o' X _ he,
      eraseVertexHom_halvesHom_of_isMerged h o' X g₁ g₂ he]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | false =>
    rw [passOut_of_isMerged_eq_false h o' X co he, passOut_of_isMerged_eq_false h o' X _ he,
      eraseVertexHom_halvesHom_of_isMerged_eq_false h o' X g₁ g₂ he]
    simp only [eqToHom_trans_assoc]

/-- An edge of the new map other than the merged edge is not merged. -/
theorem isMerged_posDart_eq_false_of_ne (h : M.IsVertexErasure M' ι d) (o' : Orientation M')
    {e : E'} (he : e ≠ h.edgeMap (M.edge d)) : isMerged M ι d (posDart M' o' e) = false := by
  cases hb : isMerged M ι d (posDart M' o' e) with
  | false => rfl
  | true => exact absurd (eq_edgeMap_of_isMerged_posDart h o' hb) he

/-- Away from the merged edge the morphism `StringNet.passIn` does not depend on the morphism
to `Y₁ ⊗ Y₂`. -/
theorem passIn_eq_of_ne (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (ex ex' : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂)
    {e : E'} (he : e ≠ h.edgeMap (M.edge d)) : passIn h o' X ex e = passIn h o' X ex' e := by
  rw [passIn_of_isMerged_eq_false h o' X ex (isMerged_posDart_eq_false_of_ne h o' he),
    passIn_of_isMerged_eq_false h o' X ex' (isMerged_posDart_eq_false_of_ne h o' he)]

/-- Away from the merged edge the morphism `StringNet.passOut` does not depend on the morphism
from `Y₁ ⊗ Y₂`. -/
theorem passOut_eq_of_ne (h : M.IsVertexErasure M' ι d) (o' : Orientation M') (X : E → C)
    {Y₁ Y₂ : C}
    (co co' : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C)
    {e : E'} (he : e ≠ h.edgeMap (M.edge d)) : passOut h o' X co e = passOut h o' X co' e := by
  rw [passOut_of_isMerged_eq_false h o' X co (isMerged_posDart_eq_false_of_ne h o' he),
    passOut_of_isMerged_eq_false h o' X co' (isMerged_posDart_eq_false_of_ne h o' he)]

end Pass

section Mk

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hbase' : ∀ f, M'.face (base' f) = f)

/-- The graph of `StringNet.addVertexMk` for two families of colours that are equal. -/
theorem addVertexMk_congr_colour {Y Y₂ : E → C} (hY : ∀ e, Y e = Y₂ e) {W : E' → C}
    (β : ∀ e, W e ⟶ eraseVertexColour M ι d o' Y e)
    (γ : ∀ e, eraseVertexColour M ι d o' Y e ⟶ W e)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' W f) :
    addVertexMk k h ho hbase hbase' Y β γ Ψ =
      addVertexMk k h ho hbase hbase' Y₂
        (fun e => β e ≫
          eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e) (funext hY)))
        (fun e => eqToHom (congrArg (fun Z => eraseVertexColour M ι d o' Z e) (funext hY)).symm ≫
          γ e) Ψ := by
  obtain rfl : Y = Y₂ := funext hY
  simp

/-- **The class of the coloured graph with given colours on the two halves of the merged
edge.** The graph dual to the old map has the colours `Y₁`, `Y₂` on the strands across the two
halves of the merged edge, and its vertices are the vertices `Ψ` of a graph dual to the new
map, with the morphism `ex` to `Y₁ ⊗ Y₂` on the leg across the positive end of the merged edge
and the dual of the morphism `co` from `Y₁ ⊗ Y₂` on the leg across its negative end. The class
of the graph in the string-net space is bilinear in `ex` and `co`. -/
noncomputable def halvesMk (X : E → C)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f)
    (Y₁ Y₂ : C) :
    ((unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂) →ₗ[k]
      (Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) →ₗ[k]
        space k C M o base :=
  LinearMap.mk₂ k
    (fun ex co => addVertexMk k h ho hbase hbase' (halvesColour h o' X Y₁ Y₂)
      (passIn h o' X ex) (passOut h o' X co) Ψ)
    (fun ex ex' co => addVertexMk_add_left k h ho hbase hbase' _ _ Ψ (h.edgeMap (M.edge d))
      (fun e he => ⟨passIn_eq_of_ne h o' X _ _ he, passIn_eq_of_ne h o' X _ _ he⟩) (by
        rw [passIn_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passIn_of_isMerged h o' X ex (isMerged_posDart_edgeMap h o'),
          passIn_of_isMerged h o' X ex' (isMerged_posDart_edgeMap h o')]
        simp only [Preadditive.add_comp, Preadditive.comp_add]))
    (fun c ex co => addVertexMk_smul_left k h ho hbase hbase' _ _ Ψ (h.edgeMap (M.edge d)) c
      (fun e he => passIn_eq_of_ne h o' X _ _ he) (by
        rw [passIn_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passIn_of_isMerged h o' X ex (isMerged_posDart_edgeMap h o')]
        simp only [Linear.smul_comp, Linear.comp_smul]))
    (fun ex co co' => addVertexMk_add_right k h ho hbase hbase' _ _ Ψ (h.edgeMap (M.edge d))
      (fun e he => ⟨passOut_eq_of_ne h o' X _ _ he, passOut_eq_of_ne h o' X _ _ he⟩) (by
        rw [passOut_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passOut_of_isMerged h o' X co (isMerged_posDart_edgeMap h o'),
          passOut_of_isMerged h o' X co' (isMerged_posDart_edgeMap h o')]
        simp only [Preadditive.add_comp, Preadditive.comp_add]))
    (fun c ex co => addVertexMk_smul_right k h ho hbase hbase' _ _ Ψ (h.edgeMap (M.edge d)) c
      (fun e he => passOut_eq_of_ne h o' X _ _ he) (by
        rw [passOut_of_isMerged h o' X _ (isMerged_posDart_edgeMap h o'),
          passOut_of_isMerged h o' X co (isMerged_posDart_edgeMap h o')]
        simp only [Linear.smul_comp, Linear.comp_smul]))

/-- The value of `StringNet.halvesMk`. -/
theorem halvesMk_apply (X : E → C)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f)
    {Y₁ Y₂ : C}
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁ ⊗ Y₂)
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) :
    halvesMk k h ho hbase hbase' X Ψ Y₁ Y₂ ex co =
      addVertexMk k h ho hbase hbase' (halvesColour h o' X Y₁ Y₂) (passIn h o' X ex)
        (passOut h o' X co) Ψ :=
  rfl

/-- **Tensor products of two morphisms on the two halves of the merged edge move from the
first argument of `StringNet.halvesMk` to the second.** -/
theorem halvesMk_comp_tensorHom (X : E → C)
    (Ψ : ∀ f : F', 𝟙_ C ⟶ boundaryWord M' o' base' (eraseVertexColour M ι d o' X) f)
    {Y₁ Y₂ Y₁' Y₂' : C} (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂)
    (ex : (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C ⟶ Y₁' ⊗ Y₂')
    (co : Y₁ ⊗ Y₂ ⟶ (unitDual C ⊗ (X (firstHalf h o') ⊗ X (secondHalf h o'))) ⊗ 𝟙_ C) :
    halvesMk k h ho hbase hbase' X Ψ Y₁ Y₂ (ex ≫ (g₁ ⊗ₘ g₂)) co =
      halvesMk k h ho hbase hbase' X Ψ Y₁' Y₂' ex ((g₁ ⊗ₘ g₂) ≫ co) := by
  have key := addVertexMk_slide k h ho hbase hbase' (halvesHom h o' X g₁ g₂)
    (passIn h o' X ex) (passOut h o' X co) Ψ
  have e1 : (fun e => passIn h o' X ex e ≫
      eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e) = passIn h o' X (ex ≫ (g₁ ⊗ₘ g₂)) :=
    funext fun e => passIn_comp_eraseVertexHom_halvesHom h o' X g₁ g₂ ex e
  have e2 : (fun e => eraseVertexHom M ι d o' (halvesHom h o' X g₁ g₂) e ≫
      passOut h o' X co e) = passOut h o' X ((g₁ ⊗ₘ g₂) ≫ co) :=
    funext fun e => eraseVertexHom_halvesHom_comp_passOut h o' X g₁ g₂ co e
  rw [e1, e2] at key
  exact key.symm

end Mk

end StringNet
