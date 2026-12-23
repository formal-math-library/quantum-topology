/-
The values of planar graphs in the proofs on string nets are the official ones.
-/
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.Lemmas.Links3.StringNet.PlanarGraphValue
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Relabel

/-!
# Values of planar graphs

The proofs on string nets compute the value of a planar graph by contractions of blocks: a block is
a cyclic word of half-edges with a vector in the product of their objects. The official value is
computed from vertices with the same data.

## Main definitions and results

* `Published3.Links.PlanarGraph.vertex`: a block as a vertex.
* `Published3.Links.PlanarGraph.evaluates_iff`: the values agree.
-/

open CategoryTheory MonoidalCategory
open Canon (TangleEnd endsObject endObject padEnds rotateBlock)
open Canon.StringNet BordismPresentation.StringNet Published3.PlanarGraph

universe w v u

noncomputable section

namespace Published3.Links.PlanarGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  {F : κ → C}

set_option smartUnfolding false in
/-- The products of the colours of a word of half-edges in the two conventions. -/
theorem lineObj_map (w : List (κ × Bool)) : endsObject F w = lineObj (w.map (outgoing F)) :=
  (endsObject_relabel (F := F) (F' := (id : C → C)) (g := outgoing F) (fun _ => rfl) w).symm

/-- The product of a line that lists the colours of a word of half-edges. -/
theorem lineObj_eq {l : List (C × Bool)} {w : List (κ × Bool)} (h : l = w.map (outgoing F)) :
    lineObj l = endsObject F w := by
  rw [h, lineObj_map]

/-- A block as a vertex of a coloured graph. -/
def vertex (B : Block F) : Vertex F :=
  ⟨B.word, B.vector ≫ eqToHom (lineObj_map B.word)⟩

/-- The vertex of a block with a given word and vector. -/
theorem vertex_eq {w w' : List (κ × Bool)} (hw : w = w') {φ : 𝟙_ C ⟶ endsObject F w}
    {c : 𝟙_ C ⟶ lineObj (w'.map (outgoing F))} (h : HEq φ c) : vertex ⟨w, φ⟩ = ⟨w', c⟩ := by
  subst hw
  exact Sigma.ext rfl ((comp_eqToHom_heq ..).trans h)

/-- A vertex of a coloured graph as a block. -/
def block (V : Vertex F) : Block F :=
  ⟨V.1, V.2 ≫ eqToHom (lineObj_map V.1).symm⟩

/-- The block of the vertex of a block. -/
theorem block_vertex (B : Block F) : block (vertex B) = B :=
  Block.ext' rfl (heq_of_eq (by simp [block, vertex]))

section Padding

variable {l r m : List (C × Bool)} {l' r' m' : List (κ × Bool)}

set_option smartUnfolding false in
/-- A vector inserted into a line is the padded vector. -/
theorem insertLine_heq (hl : l = l'.map (outgoing F)) (hr : r = r'.map (outgoing F))
    (hm : m = m'.map (outgoing F)) {f : 𝟙_ C ⟶ lineObj m} {f' : 𝟙_ C ⟶ endsObject F m'}
    (h : HEq f f') : HEq (insertLine l r f) (padEnds F l' r' (s := []) (t := m') f') := by
  subst hl hr hm
  exact padEnds_relabel (F := F) (F' := (id : C → C)) (g := outgoing F) (fun _ => rfl) l' r'
    (s := []) (t := m') h

set_option smartUnfolding false in
/-- A functional applied to a part of a line is the padded functional. -/
theorem removeLine_heq (hl : l = l'.map (outgoing F)) (hr : r = r'.map (outgoing F))
    (hm : m = m'.map (outgoing F)) {f : lineObj m ⟶ 𝟙_ C} {f' : endsObject F m' ⟶ 𝟙_ C}
    (h : HEq f f') : HEq (removeLine l r f) (padEnds F l' r' (s := m') (t := []) f') := by
  subst hl hr hm
  exact padEnds_relabel (F := F) (F' := (id : C → C)) (g := outgoing F) (fun _ => rfl) l' r'
    (s := m') (t := []) h

end Padding

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

/-- The evaluations of a colour in the two conventions. -/
theorem turnOff_heq : ∀ a : κ × Bool, HEq (turnOff (outgoing F a)) (capEnd F a)
  | (_, true) => HEq.rfl
  | (_, false) => HEq.rfl

/-- The coevaluations of a colour in the two conventions. -/
theorem turnOn_heq : ∀ a : κ × Bool, HEq (turnOn (outgoing F a)) (cupEnd F a)
  | (_, true) => HEq.rfl
  | (e, false) => by
    have h (X : C) : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
        (Xᘁ : C) ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ (ρ_ X).inv) =
        (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv) ≫
          (Xᘁ : C) ◁ (ρ_ X).inv := by
      rw [whiskerLeft_comp, Category.assoc]
    exact heq_of_eq (h (F e))

/-- A vertex with a loop left out is the block with the loop closed. -/
theorem eraseLoop_eq (U : List (κ × Bool)) (a : TangleEnd κ) (W : List (κ × Bool))
    {φ : 𝟙_ C ⟶ endsObject F (U ++ ([a, a.flip] ++ W))}
    {c : 𝟙_ C ⟶ lineObj ((U ++ a :: otherHalf a :: W).map (outgoing F))} (h : HEq φ c) :
    vertex (Block.apply U W (t := []) φ (capEnd F a)) = Vertex.eraseLoop U a W c := by
  refine vertex_eq rfl (HEq.symm ?_)
  exact heq_comp rfl (lineObj_map _).symm (lineObj_map _).symm h.symm
    ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
      (removeLine_heq (F := F) (l' := U) (r' := W) (m' := [a, a.flip]) rfl rfl rfl
        (turnOff_heq a))))

/-- Two vertices joined along an edge are the joined blocks. -/
theorem join_eq (U : List (κ × Bool)) (a : TangleEnd κ) (W : List (κ × Bool))
    {φ : 𝟙_ C ⟶ endsObject F (U ++ ([a] ++ []))} {ψ : 𝟙_ C ⟶ endsObject F (a.flip :: W)}
    {c : 𝟙_ C ⟶ lineObj ((U ++ [a]).map (outgoing F))}
    {d : 𝟙_ C ⟶ lineObj ((otherHalf a :: W).map (outgoing F))} (hc : HEq φ c) (hd : HEq ψ d) :
    vertex (Block.apply U [] φ (Block.bend a W ψ)) = Vertex.join U a W c d := by
  refine vertex_eq (by simp) (HEq.symm ?_)
  have hi : HEq (insertLine (U.map (outgoing F) ++ [outgoing F a]) []
      (d ≫ castLine (by simp [oppositeLine, opposite] :
        (otherHalf a :: W).map (outgoing F) = oppositeLine [outgoing F a] ++ W.map (outgoing F))))
      (padEnds F (U ++ [a]) [] (s := []) (t := a.flip :: W) ψ) :=
    insertLine_heq (l' := U ++ [a]) (r' := []) (m' := a.flip :: W) (by simp) rfl
      (by simp [oppositeLine, opposite, TangleEnd.flip]) ((comp_eqToHom_heq ..).trans hd.symm)
  have hr : HEq (removeLine (U.map (outgoing F)) (W.map (outgoing F)) (turnOff (outgoing F a)))
      (padEnds F U (W ++ []) (s := [a, a.flip]) (t := []) (capEnd F a)) :=
    removeLine_heq (l' := U) (r' := W ++ []) (m' := [a, a.flip]) rfl (by simp) rfl (turnOff_heq a)
  simp only [glueLines, contractLines, Category.assoc, eqToHom_trans_assoc]
  refine heq_comp rfl (lineObj_eq (by simp)) (lineObj_eq (by simp)) hc.symm
    ((eqToHom_comp_heq ..).trans (HEq.trans ?_ (Block.padEnds_bend U [] W a ψ).symm))
  refine heq_comp (lineObj_eq (by simp))
    (lineObj_eq (by simp [oppositeLine, opposite, TangleEnd.flip])) (lineObj_eq (by simp)) hi ?_
  exact (eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
    (hr.trans (eqToHom_comp_heq ..).symm))

/-- A block rotated by one half-edge: an edge is born around it and closed with that half-edge. -/
theorem rotateBlock_flip (b : TangleEnd κ) (L : List (κ × Bool))
    (φ : 𝟙_ C ⟶ endsObject F ([b.flip] ++ L)) :
    HEq (rotateBlock (endObject F) [b.flip] L φ)
      (cupEnd F b ≫ padEnds F [b] [b.flip] (s := []) (t := b.flip :: L) φ ≫
        eqToHom (congrArg (endsObject F)
          (by simp : [b] ++ ((b.flip :: L) ++ [b.flip]) = [] ++ ([b, b.flip] ++ (L ++ [b.flip])))) ≫
        padEnds F [] (L ++ [b.flip]) (s := [b, b.flip]) (t := []) (capEnd F b)) := by
  have h : rotateBlock (endObject F) [b.flip] L φ =
      cupEnd F b ≫ Canon.padRight F (Block.bend b L φ) [b.flip] := by
    conv_lhs => rw [Block.eq_flipCup_comp_bend b φ]
    erw [rotateBlock_comp_padLeft, Block.rotateBlock_flipCup]
    rfl
  rw [h, ← Canon.padEnds_nil_left]
  exact heq_comp rfl rfl rfl HEq.rfl (Block.padEnds_bend [] [b.flip] L b φ)

/-- The official rotation of a line is the rotation of the block, when the half-edge that is moved
is given as the other half of an edge. -/
theorem rotateLine_heq (b : TangleEnd κ) (L : List (κ × Bool)) {a : C × Bool}
    (ha : a = outgoing F b.flip) (hb : opposite a = outgoing F b)
    {φ : 𝟙_ C ⟶ endsObject F ([b.flip] ++ L)} {c : 𝟙_ C ⟶ lineObj (a :: L.map (outgoing F))}
    (h : HEq φ c) :
    HEq (rotateLine a (L.map (outgoing F)) c) (rotateBlock (endObject F) [b.flip] L φ) := by
  refine HEq.trans ?_ (rotateBlock_flip b L φ).symm
  have hi : HEq (insertLine [opposite a] [a] c)
      (padEnds F [b] [b.flip] (s := []) (t := b.flip :: L) φ) :=
    insertLine_heq (l' := [b]) (r' := [b.flip]) (m' := b.flip :: L) (by simp [hb]) (by simp [ha])
      (by simp [ha]) h.symm
  have hr : HEq (removeLine [] (L.map (outgoing F) ++ [a]) (turnOff (opposite a)))
      (padEnds F [] (L ++ [b.flip]) (s := [b, b.flip]) (t := []) (capEnd F b)) := by
    refine removeLine_heq (l' := []) (r' := L ++ [b.flip]) (m' := [b, b.flip]) rfl (by simp [ha])
      (by rw [hb]; rfl) ?_
    rw [hb]
    exact turnOff_heq b
  have ho : HEq (turnOn (opposite a)) (cupEnd F b) := by
    rw [hb]
    exact turnOn_heq b
  refine heq_comp rfl (lineObj_eq (by rw [hb]; rfl)) (lineObj_eq (by simp [ha])) ho
    ((eqToHom_comp_heq ..).trans ?_)
  exact heq_comp (lineObj_eq (by rw [hb, ha]; rfl)) (lineObj_eq (by rw [hb, ha]; simp))
    (lineObj_eq (by simp [ha])) hi
    ((eqToHom_comp_heq ..).trans (hr.trans (eqToHom_comp_heq ..).symm))

/-- A vertex with its first half-edge moved to the end is the rotated block. -/
theorem rotate_eq (a : TangleEnd κ) (L : List (κ × Bool)) {φ : 𝟙_ C ⟶ endsObject F ([a] ++ L)}
    {c : 𝟙_ C ⟶ lineObj ((a :: L).map (outgoing F))} (h : HEq φ c) :
    vertex ⟨L ++ [a], rotateBlock (endObject F) [a] L φ⟩ = Vertex.rotate a L c := by
  refine vertex_eq rfl (HEq.symm ((comp_eqToHom_heq ..).trans ?_))
  obtain ⟨e, _ | _⟩ := a
  · exact rotateLine_heq (e, true) L rfl rfl h
  · exact rotateLine_heq (e, false) L rfl rfl h

/-- A graph has the value of the graph in which one of its vertices is rotated. -/
theorem hasValue_of_rotateBlock {S : List (Vertex F)} {v : Vertex F} :
    ∀ (l m : List (κ × Bool)) (φ : 𝟙_ C ⟶ endsObject F (l ++ m)),
      HasValue (vertex ⟨m ++ l, rotateBlock (endObject F) l m φ⟩ :: S) v →
        HasValue (vertex ⟨l ++ m, φ⟩ :: S) v
  | [], m, φ, h => by
    rw [rotateBlock_nil_left] at h
    convert h using 2
    exact congrArg vertex (Block.ext' (by simp) (comp_eqToHom_heq ..).symm)
  | a :: l, m, φ, h => by
    refine HasValue.rotate a (l ++ m) (φ ≫ eqToHom (lineObj_map _)) ?_
    rw [← rotate_eq a (l ++ m) (comp_eqToHom_heq ..).symm]
    have ih := hasValue_of_rotateBlock (S := S) (v := v) l (m ++ [a])
      (rotateBlock (endObject F) [a] (l ++ m) φ ≫
        eqToHom (congrArg (endsObject F) (List.append_assoc l m [a])))
    have hφ : φ ≫ eqToHom (congrArg (endsObject F) (List.append_assoc [a] l m)) = φ :=
      Category.comp_id φ
    have hr := Canon.rotateBlock_append (endObject F) [a] l m φ
    erw [hφ] at hr
    convert ih ?_ using 2
    · exact congrArg vertex (Block.ext' (by simp) (comp_eqToHom_heq ..).symm)
    · convert h using 2
      refine congrArg vertex (Block.ext' (by simp) ?_)
      exact (comp_eqToHom_heq ..).symm.trans (heq_of_eq hr.symm)

/-- A graph has the value of a graph whose vertices are its vertices rotated. -/
theorem hasValue_of_forall₂ {v : Vertex F} {S U : List (Block F)}
    (h : List.Forall₂ Block.IsRotation S U) :
    ∀ R : List (Vertex F), HasValue (U.map vertex ++ R) v → HasValue (S.map vertex ++ R) v := by
  induction h with
  | nil => exact fun _ h => h
  | @cons B B' S U hB _ ih =>
    intro R h
    obtain ⟨l, m, φ⟩ := hB
    refine hasValue_of_rotateBlock l m φ ?_
    refine (ih (vertex ⟨m ++ l, rotateBlock (endObject F) l m φ⟩ :: R) ?_).perm
      List.perm_middle
    exact HasValue.perm List.perm_middle.symm h

/-- A value computed by contractions of blocks is the value of the graph. -/
theorem hasValue_of_evaluates {S : List (Block F)} {z : End (𝟙_ C)} (h : Block.Evaluates S z) :
    HasValue (S.map vertex) ⟨[], z⟩ := by
  induction h with
  | scalar zs =>
    induction zs with
    | nil => exact HasValue.empty
    | cons c zs ih =>
      have hc : ((c :: zs).prod : End (𝟙_ C)) = (c : 𝟙_ C ⟶ 𝟙_ C) ≫ (zs.prod : End (𝟙_ C)) :=
        List.prod_cons.trans (Canon.HomFinrank.unit_end_comm _ _)
      rw [hc]
      convert HasValue.isolated (F := F) c ih using 2
      exact congrArg (· :: _) (vertex_eq (F := F) (w := []) (φ := c) rfl HEq.rfl)
  | step hS _ ih =>
    cases hS with
    | close u a φ S =>
      have e := eraseLoop_eq u a [] (comp_eqToHom_heq φ (lineObj_map _)).symm
      exact HasValue.loop u a [] _ (e ▸ ih)
    | join u a w φ ψ S =>
      have e := join_eq u a w (comp_eqToHom_heq φ (lineObj_map _)).symm
        (comp_eqToHom_heq ψ (lineObj_map _)).symm
      exact HasValue.join u a w _ _ (e ▸ ih)
  | similar hS _ ih =>
    obtain ⟨U, hU, hT⟩ := hS
    simpa using hasValue_of_forall₂ hU [] (by simpa using ih.perm (hT.map vertex).symm)

/-- One contraction among other blocks. -/
theorem reduces_of_step {S T : List (Block F)} (h : Block.Step S T) : Block.Reduces S T := by
  cases h with
  | close u a φ S => exact fun R _ h => .step (.close u a φ (S ++ R)) h
  | join u a w φ ψ S => exact fun R _ h => .step (.join u a w φ ψ (S ++ R)) h

/-- An empty block is a factor of the value. -/
theorem evaluates_cons {S : List (Block F)} {z : End (𝟙_ C)} (h : Block.Evaluates S z)
    (c : End (𝟙_ C)) :
    Block.Evaluates (⟨[], c⟩ :: S) ((c : 𝟙_ C ⟶ 𝟙_ C) ≫ (z : 𝟙_ C ⟶ 𝟙_ C)) := by
  induction h with
  | scalar zs =>
    have hc : ((c :: zs).prod : End (𝟙_ C)) = (c : 𝟙_ C ⟶ 𝟙_ C) ≫ (zs.prod : End (𝟙_ C)) :=
      List.prod_cons.trans (Canon.HomFinrank.unit_end_comm _ _)
    rw [← hc]
    exact .scalar (c :: zs)
  | @step S T z hS _ ih =>
    simpa using (reduces_of_step hS).cons ⟨[], c⟩ [] _ (by simpa using ih)
  | similar hS _ ih => exact .similar (hS.cons _) ih

/-- The value of a graph without legs is computed by contractions of blocks. -/
theorem evaluates_of_hasValue {S : List (Vertex F)} {z : 𝟙_ C ⟶ 𝟙_ C} (h : HasValue S ⟨[], z⟩) :
    Block.Evaluates (S.map block) (z : End (𝟙_ C)) := by
  refine HasValue.induction_closed (P := fun S z => Block.Evaluates (S.map block) (z : End (𝟙_ C)))
    (.scalar []) (fun {S z} c _ ih => ?_) (fun h _ ih => .similar (.of_perm (h.map block).symm) ih)
    (fun a L c _ ih => ?_) (fun U a W c d _ ih => ?_) (fun U a W c _ ih => ?_) h
  · convert evaluates_cons ih c using 1
    exact congrArg (· :: S.map block) (Block.ext' rfl (comp_eqToHom_heq ..))
  · have e := congrArg block (rotate_eq a L (comp_eqToHom_heq c (lineObj_map (a :: L)).symm))
    exact .similar (.of_isRotation (.rotate [a] L _) _) ((block_vertex _).symm.trans e ▸ ih)
  · have e := congrArg block (join_eq U a W (comp_eqToHom_heq c (lineObj_map (U ++ [a])).symm)
      (comp_eqToHom_heq d (lineObj_map (otherHalf a :: W)).symm))
    exact .step (.join U a W _ _ _) ((block_vertex _).symm.trans e ▸ ih)
  · have e := congrArg block
      (eraseLoop_eq U a W (comp_eqToHom_heq c (lineObj_map (U ++ a :: otherHalf a :: W)).symm))
    exact Block.reduces_close U W a _ _ _ ((block_vertex _).symm.trans e ▸ ih)

/-- Contractions of blocks compute the official value of the graph with these vertices. The graphs
of the proofs have no legs. -/
theorem evaluates_iff (S : List (Block F)) (z : 𝟙_ C ⟶ 𝟙_ C) :
    Block.Evaluates S z ↔ HasValue (S.map vertex) ⟨[], z⟩ :=
  ⟨hasValue_of_evaluates, fun h => by
    simpa [Function.comp_def, block_vertex] using evaluates_of_hasValue h⟩

end Published3.Links.PlanarGraph
