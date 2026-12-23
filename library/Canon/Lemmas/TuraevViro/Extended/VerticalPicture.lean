/-
The pictures of the two sides of a vertical 2-cell.
-/
import Canon.Lemmas.TuraevViro.Extended.CellValue
import Canon.Lemmas.TuraevViro.Extended.VerticalPair

/-!
# The values of the pictures at a vertical 2-cell

The vertex inside a vertical 2-cell of the cylinder over an extended surface, with a loop on each
side of the strand, has the morphism of `TuraevViro.Cylinder.strandUp` as its value, or that of
`TuraevViro.Cylinder.strandFlip` when the strand is directed the other way.

## Main results

* `TuraevViro.Cylinder.strandAux_true`, `TuraevViro.Cylinder.strandAux_false`: the morphisms of the
  strands on the two sides of a vertical 2-cell.
* `TuraevViro.Cylinder.denote_map_pairAux_true`: the value of the graph that pairs the two sides.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram Autonomous StringNet

section Pictures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

/-- The value of the vertex inside a vertical 2-cell, for a strand of either direction. -/
theorem denote_map_vertical (s x z t : L) (b : Bool)
    {c : signedEnd obj (x, b) ⊗ signedEnd obj (x, !b) ⟶ 𝟙_ C}
    (hc : (denote K).map (capRight K x b) = c)
    (v : 𝟙_ C ⟶ signedEnd obj (x, !b) ⊗ obj s ⊗ signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C)) :
    (denote K).map ((leftStrands [(s, false), (x, b)]).map
        (vertexLayer K [(x, !b), (s, true), (z, b), (t, false)] v) ≫
      (leftStrands [(s, false)]).map
        ((rightStrands [(s, true), (z, b), (t, false)]).map (capRight K x b)) ≫
      (rightStrands [(z, b), (t, false)]).map (capRight K s false)) =
      ((𝟙 (((obj s)ᘁ : C) ⊗ signedEnd obj (x, b)) ⊗≫
          (((obj s)ᘁ : C) ⊗ signedEnd obj (x, b)) ◁ v ⊗≫
          ((obj s)ᘁ : C) ◁ c ▷ (obj s ⊗ signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C)) ⊗≫
          ε_ (obj s) ((obj s)ᘁ : C) ▷ (signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C)) ⊗≫
          𝟙 (signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C))) :
        (((obj s)ᘁ : C) ⊗ signedEnd obj (x, b)) ⟶ signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C)) := by
  refine (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·)
    ((denote_map_leftStrands [(s, false), (x, b)] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
      (denote_map_vertexLayer (K := K) [(x, !b), (s, true), (z, b), (t, false)] v)))
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      ((denote_map_leftStrands [(s, false)] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
        ((denote_map_rightStrands [(s, true), (z, b), (t, false)] _).trans
          (congrArg (fun t => _ ≫ t ▷ _ ≫ _) hc))))
      ((denote_map_rightStrands [(z, b), (t, false)] _).trans
          (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_turn_false (K := K) s).2.2.2))))).trans ?_)
  change ((𝟙 _ ≫ ((obj s)ᘁ : C) ◁ (ρ_ (signedEnd obj (x, b))).inv ≫ (α_ _ _ _).inv) ≫
      (((obj s)ᘁ : C) ⊗ signedEnd obj (x, b)) ◁ v ≫
        (((α_ _ _ _).hom ≫ ((obj s)ᘁ : C) ◁ 𝟙 _) ≫ 𝟙 _)) ≫
    ((𝟙 _ ≫ 𝟙 _) ≫ ((obj s)ᘁ : C) ◁ ((𝟙 _ ≫ signedEnd obj (x, b) ◁ 𝟙 _ ≫ (α_ _ _ _).inv) ≫
      c ▷ _ ≫ ((λ_ _).hom ≫ 𝟙 _)) ≫ (𝟙 _ ≫ 𝟙 _)) ≫
    ((𝟙 _ ≫ ((obj s)ᘁ : C) ◁ 𝟙 _ ≫ (α_ _ _ _).inv) ≫ ε_ (obj s) ((obj s)ᘁ : C) ▷ _ ≫
      ((λ_ _).hom ≫ 𝟙 _)) = _
  monoidal

/-- The value of the vertices inside the two sides of a vertical 2-cell, joined by strands. -/
theorem denote_map_verticals (s x z t : L) (b : Bool)
    {c : signedEnd obj (x, b) ⊗ signedEnd obj (x, !b) ⟶ 𝟙_ C}
    {c' : signedEnd obj (z, b) ⊗ signedEnd obj (z, !b) ⟶ 𝟙_ C}
    (hc : (denote K).map (capRight K x b) = c) (hc' : (denote K).map (capRight K z b) = c')
    (v : 𝟙_ C ⟶ signedEnd obj (x, !b) ⊗ obj s ⊗ signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C))
    (w : 𝟙_ C ⟶ signedEnd obj (x, b) ⊗ obj t ⊗ signedEnd obj (z, !b) ⊗ ((obj s)ᘁ : C)) :
    (denote K).map (vertexLayer K [(x, b), (t, true), (z, !b), (s, false)] w ≫
        drawingLayer K [(x, b)] (.inl ⟨[(x, !b), (s, true), (z, b), (t, false)], v⟩)
          [(t, true), (z, !b), (s, false)] [(x, b), (t, true), (z, !b), (s, false)]
          [(x, b), (x, !b), (s, true), (z, b), (t, false), (t, true), (z, !b), (s, false)]
          rfl rfl ≫
        (rightStrands [(s, true), (z, b), (t, false), (t, true), (z, !b), (s, false)]).map
          (capRight K x b) ≫
        (leftStrands [(s, true), (z, b)]).map ((rightStrands [(z, !b), (s, false)]).map
          (capRight K t false)) ≫
        (leftStrands [(s, true)]).map ((rightStrands [(s, false)]).map (capRight K z b)) ≫
        capRight K s true) =
      (w ⊗≫ signedEnd obj (x, b) ◁ v ▷ (obj t ⊗ signedEnd obj (z, !b) ⊗ ((obj s)ᘁ : C)) ⊗≫
        c ▷ (obj s ⊗ signedEnd obj (z, b) ⊗ ((obj t)ᘁ : C) ⊗ obj t ⊗ signedEnd obj (z, !b) ⊗
          ((obj s)ᘁ : C)) ⊗≫
        (obj s ⊗ signedEnd obj (z, b)) ◁ ε_ (obj t) ((obj t)ᘁ : C) ▷
          (signedEnd obj (z, !b) ⊗ ((obj s)ᘁ : C)) ⊗≫
        obj s ◁ c' ▷ ((obj s)ᘁ : C) ⊗≫ pivotalEvaluation (obj s) : 𝟙_ C ⟶ 𝟙_ C) := by
  have hv : (denote K).map (drawingLayer K [(x, b)]
        (.inl ⟨[(x, !b), (s, true), (z, b), (t, false)], v⟩)
          [(t, true), (z, !b), (s, false)] [(x, b), (t, true), (z, !b), (s, false)]
          [(x, b), (x, !b), (s, true), (z, b), (t, false), (t, true), (z, !b), (s, false)]
          rfl rfl) = _ :=
    (denote_map_leftStrands [(x, b)] ((rightStrands [(t, true), (z, !b), (s, false)]).map
      (vertexLayer K [(x, !b), (s, true), (z, b), (t, false)] v))).trans
        (congrArg (fun t => _ ≫ _ ◁ t ≫ _) ((denote_map_rightStrands _ _).trans
          (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_vertexLayer (K := K)
            [(x, !b), (s, true), (z, b), (t, false)] v))))
  refine (Functor.map_comp _ _ _).trans ((congrArg₂ (· ≫ ·)
    (denote_map_vertexLayer (K := K) [(x, b), (t, true), (z, !b), (s, false)] w)
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hv
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_rightStrands _ _).trans (congrArg (fun t => _ ≫ t ▷ _ ≫ _) hc))
        ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
          ((denote_map_leftStrands [(s, true), (z, b)] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
            ((denote_map_rightStrands _ _).trans (congrArg (fun t => _ ≫ t ▷ _ ≫ _)
              (denote_map_turn_false (K := K) t).2.2.2))))
          ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
            ((denote_map_leftStrands [(s, true)] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
              ((denote_map_rightStrands _ _).trans (congrArg (fun t => _ ≫ t ▷ _ ≫ _) hc'))))
            (denote_map_capRight_true (K := K) s)))))))))).trans ?_)
  change w ≫ ((𝟙 _ ≫ 𝟙 _) ≫ signedEnd obj (x, b) ◁ ((𝟙 _ ≫ (λ_ _).inv) ≫ v ▷ _ ≫
      (((α_ _ _ _).hom ≫ signedEnd obj (x, !b) ◁ ((α_ _ _ _).hom ≫ obj s ◁ ((α_ _ _ _).hom ≫
        signedEnd obj (z, b) ◁ 𝟙 _))) ≫ 𝟙 _)) ≫ (𝟙 _ ≫ 𝟙 _)) ≫
    ((𝟙 _ ≫ signedEnd obj (x, b) ◁ 𝟙 _ ≫ (α_ _ _ _).inv) ≫ c ▷ _ ≫ ((λ_ _).hom ≫ 𝟙 _)) ≫
    ((𝟙 _ ≫ obj s ◁ 𝟙 _ ≫ (α_ _ _ _).inv) ≫ (obj s ⊗ signedEnd obj (z, b)) ◁
      ((𝟙 _ ≫ ((obj t)ᘁ : C) ◁ 𝟙 _ ≫ (α_ _ _ _).inv) ≫ ε_ (obj t) ((obj t)ᘁ : C) ▷ _ ≫
        ((λ_ _).hom ≫ 𝟙 _)) ≫ (((α_ _ _ _).hom ≫ obj s ◁ 𝟙 _) ≫ 𝟙 _)) ≫
    ((𝟙 _ ≫ 𝟙 _) ≫ obj s ◁ ((𝟙 _ ≫ signedEnd obj (z, b) ◁ 𝟙 _ ≫ (α_ _ _ _).inv) ≫
      c' ▷ _ ≫ ((λ_ _).hom ≫ 𝟙 _)) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ pivotalEvaluation (obj s) = _
  monoidal

end Pictures

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {X S Z T : C}

/-- The strand between two loops that a vector at the vertex inside a vertical 2-cell gives, for
either direction of the strand. -/
def strandAux (b : Bool) (x s x' t : C)
    (v : VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)]) :
    ((sᘁ : C) ⊗ signed b x) ⊗ t ⟶ signed b x' :=
  ((sᘁ : C) ◁ (signedIso x b).hom ≫
    (denote (crossingCoupons C)).map
      ((leftStrands [(.inl s, false), (.inl x, b)]).map (vertexLayer (crossingCoupons C)
          [(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)] v) ≫
        (leftStrands [(.inl s, false)]).map ((rightStrands
          [(.inl s, true), (.inl x', b), (.inl t, false)]).map
            (capRight (crossingCoupons C) (.inl x) b)) ≫
        (rightStrands [(.inl x', b), (.inl t, false)]).map
          (capRight (crossingCoupons C) (.inl s) false)) ≫
      (signedIso x' b).inv ▷ (tᘁ : C)) ▷ t ≫ (α_ _ _ _).hom ≫
    signed b x' ◁ ε_ t (tᘁ : C) ≫ (ρ_ _).hom

theorem strandAux_true (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C)))) :
    strandAux true X S Z T v = strandUp v := by
  refine (congrArg (fun t => (_ ≫ t ≫ _) ▷ _ ≫ _) (denote_map_vertical (crossingCoupons C)
    (.inl S) (.inl X) (.inl Z) (.inl T) true (denote_map_capRight_true _) v)).trans ?_
  change ((Sᘁ : C) ◁ 𝟙 X ≫ (𝟙 ((Sᘁ : C) ⊗ X) ⊗≫ ((Sᘁ : C) ⊗ X) ◁ v ⊗≫
      (Sᘁ : C) ◁ pivotalEvaluation X ▷ (S ⊗ Z ⊗ (Tᘁ : C)) ⊗≫ ε_ S (Sᘁ : C) ▷ (Z ⊗ (Tᘁ : C)) ⊗≫
        𝟙 (Z ⊗ (Tᘁ : C))) ≫ 𝟙 Z ▷ (Tᘁ : C)) ▷ T ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ T (Tᘁ : C) ≫
          (ρ_ _).hom = _
  calc _ = 𝟙 _ ⊗≫ ((Sᘁ : C) ⊗ X) ◁ v ▷ T ⊗≫
        (Sᘁ : C) ◁ pivotalEvaluation X ▷ (S ⊗ Z ⊗ (Tᘁ : C) ⊗ T) ⊗≫
          (ε_ S (Sᘁ : C) ▷ (Z ⊗ (Tᘁ : C) ⊗ T) ≫ 𝟙_ C ◁ Z ◁ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      unfold strandUp across
      monoidal

theorem strandAux_false (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    strandAux false X T Z S w = strandFlip w := by
  refine (congrArg (fun t => (_ ≫ t ≫ _) ▷ _ ≫ _) (denote_map_vertical (crossingCoupons C)
    (.inl T) (.inl X) (.inl Z) (.inl S) false (denote_map_turn_false _).2.2.2 w)).trans ?_
  change ((Tᘁ : C) ◁ 𝟙 (Xᘁ : C) ≫ (𝟙 ((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁ w ⊗≫
      (Tᘁ : C) ◁ ε_ X (Xᘁ : C) ▷ (T ⊗ (Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
        ε_ T (Tᘁ : C) ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫ 𝟙 ((Zᘁ : C) ⊗ (Sᘁ : C))) ≫
          𝟙 (Zᘁ : C) ▷ (Sᘁ : C)) ▷ S ≫ (α_ _ _ _).hom ≫ (Zᘁ : C) ◁ ε_ S (Sᘁ : C) ≫ (ρ_ _).hom = _
  unfold strandFlip
  monoidal

/-- The vertices inside the two sides of a vertical 2-cell, joined by strands, for either direction
of the strand. -/
def pairAux (b : Bool) (x s x' t : C) {l : List (End C)}
    (hl : l = [(.inl x, b), (.inl t, true), (.inl x', !b), (.inl s, false)])
    (v : VertexSpace (C := C) [(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)])
    (w : VertexSpace l) :
    drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [] :=
  vertexLayer (crossingCoupons C) l w ≫
    drawingLayer (crossingCoupons C) [(.inl x, b)]
      (.inl ⟨[(.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false)], v⟩)
      [(.inl t, true), (.inl x', !b), (.inl s, false)] l
      [(.inl x, b), (.inl x, !b), (.inl s, true), (.inl x', b), (.inl t, false), (.inl t, true),
        (.inl x', !b), (.inl s, false)] hl.symm rfl ≫
    (rightStrands [(.inl s, true), (.inl x', b), (.inl t, false), (.inl t, true), (.inl x', !b),
      (.inl s, false)]).map (capRight (crossingCoupons C) (.inl x) b) ≫
    (leftStrands [(.inl s, true), (.inl x', b)]).map ((rightStrands
      [(.inl x', !b), (.inl s, false)]).map (capRight (crossingCoupons C) (.inl t) false)) ≫
    (leftStrands [(.inl s, true)]).map ((rightStrands [(.inl s, false)]).map
      (capRight (crossingCoupons C) (.inl x') b)) ≫
    capRight (crossingCoupons C) (.inl s) true

/-- The value of the graph that pairs the two sides of a vertical 2-cell. -/
theorem denote_map_pairAux_true (v : 𝟙_ C ⟶ (Xᘁ : C) ⊗ (S ⊗ (Z ⊗ (Tᘁ : C))))
    (w : 𝟙_ C ⟶ X ⊗ (T ⊗ ((Zᘁ : C) ⊗ (Sᘁ : C)))) :
    (denote (crossingCoupons C)).map (pairAux true X S Z T rfl v w) =
      innerPair v w ≫ pivotalEvaluation S := by
  refine (denote_map_verticals (crossingCoupons C) (.inl S) (.inl X) (.inl Z) (.inl T) true
    (denote_map_capRight_true _) (denote_map_capRight_true _) v w).trans ?_
  change (w ⊗≫ X ◁ v ▷ (T ⊗ (Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
      pivotalEvaluation X ▷ (S ⊗ Z ⊗ (Tᘁ : C) ⊗ T ⊗ (Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
      (S ⊗ Z) ◁ ε_ T (Tᘁ : C) ▷ ((Zᘁ : C) ⊗ (Sᘁ : C)) ⊗≫
      S ◁ pivotalEvaluation Z ▷ (Sᘁ : C) ⊗≫ pivotalEvaluation S : 𝟙_ C ⟶ 𝟙_ C) = _
  unfold innerPair across
  monoidal

end Strands

section Cell

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (X : E → C) (a : V → C) (X' : E → C) (d : D)

/-- The graph that pairs the two sides of a vertical 2-cell, in terms of the direction of its strand
and of the colours. -/
theorem verticalPair_eq_pairAux (v : VertexSpace (verticalEnds M o X a X' d))
    (w : VertexSpace (verticalEnds M o X a X' (M.flip d))) :
    verticalPair M o X a X' d v w = pairAux (o.1 d) (X (M.edge d)) (a (M.vert d)) (X' (M.edge d))
      (a (M.vert ((M.rot⁻¹ * M.flip) d))) (verticalEnds_flip M o X a X' d) v w :=
  rfl

/-- The strand between two loops that a vector at the vertex inside a vertical 2-cell gives, in
terms of the direction of the strand and of the colours. -/
theorem strandMap_eq_strandAux [PivotalCategoryB C]
    (v : VertexSpace (verticalEnds M o X a X' d)) :
    strandMap M o X a X' d v = strandAux (o.1 d) (X (M.edge d)) (a (M.vert d)) (X' (M.edge d))
      (a (M.vert ((M.rot⁻¹ * M.flip) d))) v :=
  rfl

end Cell

end TuraevViro.Cylinder
