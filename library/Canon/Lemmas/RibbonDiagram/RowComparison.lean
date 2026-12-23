/-
Comparisons of rows of signed colours that have the same boundary, and of the evaluations of
expressions between such rows.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.EmptyFigure

/-!
# Comparing rows with one boundary

The boundary of a row of signed colours determines the row up to units: two rows with the same
points differ by a morphism of the free monoidal category, and there is only one such morphism.
This file proves this, shows that the rebracketing `RibbonDiagramB.rowIso` of a row commutes
with these morphisms, and introduces the relation `RibbonDiagramB.EvalAgrees` between
expressions whose values under the functor of Reshetikhin and Turaev are the same once their
rows are compared in this way.

## Main results

* `RibbonDiagramB.nonempty_hom_of_boundary_pts_eq`: rows with one boundary are rebracketings of
  one another.
* `RibbonDiagramB.rowIso_hom_comp_rowMap`: the rebracketing of a row is natural.
* `RibbonDiagramB.EvalAgrees`: expressions with the same value up to the comparison of rows,
  with its compatibility with composition, juxtaposition, crossings, twists and coupons.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {C : Type u}

/-- The pieces of a juxtaposition of boundaries lie on the two sides of the middle line. -/
theorem snd_ne_half_of_mem_tensor {A B : Boundary C} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (A.tensor B).pts) : a.1.2 ≠ 1 / 2 := by
  rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨-, h1, h2⟩ := A.mem_openSquare b hb
    simp only [Boundary.movePt, Block.lHalf, Block.app_rect]
    intro h
    linarith
  · obtain ⟨-, h1, h2⟩ := B.mem_openSquare b hb
    simp only [Boundary.movePt, Block.rHalf, Block.app_rect]
    intro h
    linarith

/-- Moving points by a block of non-zero determinant is injective. -/
theorem movePt_injective {m : Block} (h : m.det ≠ 0) :
    Function.Injective (Boundary.movePt (C := C) m) := by
  intro a b e
  simp only [Boundary.movePt, Prod.mk.injEq] at e
  exact Prod.ext (Block.app_injective h e.1)
    (Prod.ext (Block.lin_injective h e.2.1) e.2.2)

/-- The two factors of a juxtaposition of boundaries are determined by its points. -/
theorem pts_eq_of_tensor_pts_eq {A B A' B' : Boundary C}
    (h : (A.tensor B).pts = (A'.tensor B').pts) : A.pts = A'.pts ∧ B.pts = B'.pts := by
  have hl : (Block.lHalf).det ≠ 0 := by norm_num [Block.lHalf, Block.det_rect]
  have hr : (Block.rHalf).det ≠ 0 := by norm_num [Block.rHalf, Block.det_rect]
  have key : ∀ {A B A' B' : Boundary C}, (A.tensor B).pts = (A'.tensor B').pts →
      A.pts ⊆ A'.pts ∧ B.pts ⊆ B'.pts := by
    intro A B A' B' h
    constructor
    · intro a ha
      have hm : Boundary.movePt Block.lHalf a ∈ (A'.tensor B').pts := h ▸ Or.inl ⟨a, ha, rfl⟩
      rcases hm with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exact movePt_injective hl e ▸ hb
      · exfalso
        have h1 := (A.mem_openSquare a ha).2.2
        have h2 := (B'.mem_openSquare b hb).2.1
        have e2 := congrArg (fun z => z.1.2) e
        simp only [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect] at e2
        linarith
    · intro a ha
      have hm : Boundary.movePt Block.rHalf a ∈ (A'.tensor B').pts := h ▸ Or.inr ⟨a, ha, rfl⟩
      rcases hm with ⟨b, hb, e⟩ | ⟨b, hb, e⟩
      · exfalso
        have h1 := (A'.mem_openSquare b hb).2.2
        have h2 := (B.mem_openSquare a ha).2.1
        have e2 := congrArg (fun z => z.1.2) e
        simp only [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect] at e2
        linarith
      · exact movePt_injective hr e ▸ hb
  exact ⟨Subset.antisymm (key h).1 (key h.symm).1, Subset.antisymm (key h).2 (key h.symm).2⟩

/-- A row whose boundary has no point has no entry, also when it is compared with the empty
row. -/
theorem boundary_pts_unit :
    (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).pts = ∅ := rfl

/-- The boundary of a single signed colour has a point at the centre of the square. -/
theorem centre_mem_boundary_of (a : C × Bool) :
    (((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), a.1, a.2) ∈
      (boundary (FreeMonoidalCategory.of a)).pts := rfl

/-- Rows with the same boundary points differ by a rebracketing. -/
theorem nonempty_hom_of_boundary_pts_eq : ∀ (X X' : FreeMonoidalCategory (C × Bool)),
    (boundary X).pts = (boundary X').pts → Nonempty (X ⟶ X')
  | FreeMonoidalCategory.of a, FreeMonoidalCategory.of a', h => by
    have hm := h ▸ centre_mem_boundary_of a
    have e : a = a' := by
      simp only [boundary, point, mem_singleton_iff, Prod.mk.injEq] at hm
      exact Prod.ext hm.2.2.1 hm.2.2.2
    exact ⟨eqToHom (congrArg FreeMonoidalCategory.of e)⟩
  | FreeMonoidalCategory.of a, FreeMonoidalCategory.unit, h => by
    exact absurd (h ▸ centre_mem_boundary_of a) (Set.notMem_empty _)
  | FreeMonoidalCategory.of a, FreeMonoidalCategory.tensor _ _, h =>
    absurd rfl (snd_ne_half_of_mem_tensor (h ▸ centre_mem_boundary_of a))
  | FreeMonoidalCategory.tensor _ _, FreeMonoidalCategory.of a, h =>
    absurd rfl (snd_ne_half_of_mem_tensor (h.symm ▸ centre_mem_boundary_of a))
  | FreeMonoidalCategory.unit, FreeMonoidalCategory.of a, h => by
    exact absurd (h.symm ▸ centre_mem_boundary_of a) (Set.notMem_empty _)
  | FreeMonoidalCategory.unit, FreeMonoidalCategory.unit, _ => ⟨𝟙 _⟩
  | FreeMonoidalCategory.unit, FreeMonoidalCategory.tensor X Y, h =>
    ⟨inv (toUnit _ (ends_eq_nil_of_boundary_pts (X.tensor Y) h.symm))⟩
  | FreeMonoidalCategory.tensor X Y, FreeMonoidalCategory.unit, h =>
    ⟨toUnit _ (ends_eq_nil_of_boundary_pts (X.tensor Y) h)⟩
  | FreeMonoidalCategory.tensor X Y, FreeMonoidalCategory.tensor X' Y', h => by
    obtain ⟨h1, h2⟩ := pts_eq_of_tensor_pts_eq h
    obtain ⟨a⟩ := nonempty_hom_of_boundary_pts_eq X X' h1
    obtain ⟨b⟩ := nonempty_hom_of_boundary_pts_eq Y Y' h2
    exact ⟨a ⊗ₘ b⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism of `C` that a rebracketing of rows gives. -/
def rowMap {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) : obj X ⟶ obj Y :=
  (FreeMonoidalCategory.project signedObj).map s

/-- A composite of rebracketings gives the composite. -/
theorem rowMap_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) (s' : Y ⟶ Z) :
    rowMap (s ≫ s') = rowMap s ≫ rowMap s' :=
  (FreeMonoidalCategory.project signedObj).map_comp s s'

/-- The trivial rebracketing gives the identity. -/
theorem rowMap_id (X : FreeMonoidalCategory (C × Bool)) : rowMap (𝟙 X) = 𝟙 (obj X) :=
  (FreeMonoidalCategory.project signedObj).map_id X

/-- A juxtaposition of rebracketings gives the tensor product. -/
theorem rowMap_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (s : X₁ ⟶ Y₁)
    (s' : X₂ ⟶ Y₂) :
    rowMap (s ⊗ₘ s') = (rowMap s ⊗ₘ rowMap s' : obj X₁ ⊗ obj X₂ ⟶ obj Y₁ ⊗ obj Y₂) :=
  project_map_tensorHom s s'

/-- All rebracketings between two rows give one morphism. -/
theorem rowMap_eq {X Y : FreeMonoidalCategory (C × Bool)} (s s' : X ⟶ Y) :
    rowMap s = rowMap s' :=
  congrArg rowMap (Subsingleton.elim s s')

instance isIso_rowMap {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    IsIso (rowMap s) :=
  inferInstanceAs (IsIso ((FreeMonoidalCategory.project signedObj).map s))

/-! ### The rebracketing of a row is natural -/

/-- The row of a list of signed colours, bracketed to the right. -/
def listRow : List (C × Bool) → FreeMonoidalCategory (C × Bool)
  | [] => FreeMonoidalCategory.unit
  | [a] => FreeMonoidalCategory.of a
  | a :: b :: l => (FreeMonoidalCategory.of a).tensor (listRow (b :: l))

/-- The object of the row of a list is the product of the objects of its entries. -/
theorem obj_listRow : ∀ l : List (C × Bool), obj (listRow l) = tensorList (l.map signedObj)
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => congrArg (signedObj a ⊗ ·) (obj_listRow (b :: l))

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The row of a list has the entries of the list. -/
theorem ends_listRow : ∀ l : List (C × Bool), ends (listRow l) = l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => congrArg ([a] ++ ·) (ends_listRow (b :: l))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Composites of morphisms that are equal as arrows are equal as arrows. -/
theorem arrow_comp_congr {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'}
    {g' : B' ⟶ D'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain rfl : A = A' := congrArg (fun φ : Arrow C => φ.left) hf
  obtain rfl : B = B' := congrArg (fun φ : Arrow C => φ.right) hf
  obtain rfl : D = D' := congrArg (fun φ : Arrow C => φ.right) hg
  obtain rfl : f = f' := Arrow.mk_injective _ _ hf
  obtain rfl : g = g' := Arrow.mk_injective _ _ hg
  rfl

omit [RightRigidCategory C] in
/-- Tensor products of morphisms that are equal as arrows are equal as arrows. -/
theorem arrow_tensor_congr {A B D E A' B' D' E' : C} {f : A ⟶ B} {g : D ⟶ E} {f' : A' ⟶ B'}
    {g' : D' ⟶ E'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g') :
    Arrow.mk (f ⊗ₘ g) = Arrow.mk (f' ⊗ₘ g') := by
  obtain rfl : A = A' := congrArg (fun φ : Arrow C => φ.left) hf
  obtain rfl : B = B' := congrArg (fun φ : Arrow C => φ.right) hf
  obtain rfl : D = D' := congrArg (fun φ : Arrow C => φ.left) hg
  obtain rfl : E = E' := congrArg (fun φ : Arrow C => φ.right) hg
  obtain rfl : f = f' := Arrow.mk_injective _ _ hf
  obtain rfl : g = g' := Arrow.mk_injective _ _ hg
  rfl

/-- The comparison of a concatenation comes from a rebracketing of rows. -/
theorem exists_rowMap_eq_tensorListAppend : ∀ l m : List (C × Bool),
    ∃ r : listRow (l ++ m) ⟶ (listRow l).tensor (listRow m), Arrow.mk (rowMap r) =
      Arrow.mk (tensorListAppend (l.map signedObj) (m.map signedObj)).hom
  | [], m => ⟨(λ_ (listRow m)).inv,
      congrArg (fun Z => Arrow.mk (λ_ Z).inv) (obj_listRow m)⟩
  | [a], [] => ⟨(ρ_ (FreeMonoidalCategory.of a)).inv, rfl⟩
  | [a], b :: m => ⟨𝟙 _, (congrArg Arrow.mk (rowMap_id _)).trans
      (congrArg (fun Z => Arrow.mk (𝟙 (signedObj a ⊗ Z))) (obj_listRow (b :: m)))⟩
  | a :: b :: l, m => by
    obtain ⟨r, hr⟩ := exists_rowMap_eq_tensorListAppend (b :: l) m
    refine ⟨((𝟙 (FreeMonoidalCategory.of a) ⊗ₘ r) ≫
      (α_ (FreeMonoidalCategory.of a) (listRow (b :: l)) (listRow m)).inv : _), ?_⟩
    refine (congrArg Arrow.mk (rowMap_comp _ _)).trans ?_
    show _ = Arrow.mk (signedObj a ◁ (tensorListAppend ((b :: l).map signedObj)
      (m.map signedObj)).hom ≫ (α_ (signedObj a) (tensorList ((b :: l).map signedObj))
        (tensorList (m.map signedObj))).inv)
    refine arrow_comp_congr ?_ ?_
    · refine (congrArg Arrow.mk (rowMap_tensor _ _)).trans ?_
      rw [← id_tensorHom]
      exact arrow_tensor_congr (congrArg Arrow.mk (rowMap_id _)) hr
    · exact congrArg₂ (fun U W => Arrow.mk (α_ (signedObj a) U W).inv)
        (obj_listRow (b :: l)) (obj_listRow m)

/-- The rebracketing of a row comes from a rebracketing of rows. -/
theorem exists_rowMap_eq_rowIso : ∀ X : FreeMonoidalCategory (C × Bool),
    ∃ r : listRow (ends X) ⟶ X, Arrow.mk (rowMap r) = Arrow.mk (rowIso X).hom
  | FreeMonoidalCategory.of a => ⟨𝟙 _, (congrArg Arrow.mk (rowMap_id _)).trans rfl⟩
  | FreeMonoidalCategory.unit => ⟨𝟙 _, (congrArg Arrow.mk (rowMap_id _)).trans rfl⟩
  | FreeMonoidalCategory.tensor X Y => by
    obtain ⟨r, hr⟩ := exists_rowMap_eq_tensorListAppend (ends X) (ends Y)
    obtain ⟨s, hs⟩ := exists_rowMap_eq_rowIso X
    obtain ⟨s', hs'⟩ := exists_rowMap_eq_rowIso Y
    refine ⟨(r ≫ (s ⊗ₘ s') : _), ?_⟩
    refine (congrArg Arrow.mk (rowMap_comp _ _)).trans ?_
    show _ = Arrow.mk ((tensorListAppend (endObjs X) (endObjs Y)).hom ≫
      ((rowIso X).hom ⊗ₘ (rowIso Y).hom))
    refine arrow_comp_congr ?_ ?_
    · exact hr.trans (by rw [endObjs_eq_map, endObjs_eq_map])
    · exact (congrArg Arrow.mk (rowMap_tensor _ _)).trans (arrow_tensor_congr hs hs')

/-- Rows that differ by a rebracketing have the same attached objects. -/
theorem endObjs_eq_of_hom {X X' : FreeMonoidalCategory (C × Bool)} (s : X ⟶ X') :
    endObjs X = endObjs X' := by
  rw [endObjs_eq_map, endObjs_eq_map, ends_eq_of_hom s]

/-- **The rebracketing of a row is natural** in the rebracketings of rows. -/
theorem rowIso_hom_comp_rowMap {X X' : FreeMonoidalCategory (C × Bool)} (s : X ⟶ X') :
    (rowIso X).hom ≫ rowMap s =
      eqToHom (congrArg tensorList (endObjs_eq_of_hom s)) ≫ (rowIso X').hom := by
  obtain ⟨r, hr⟩ := exists_rowMap_eq_rowIso X
  obtain ⟨r', hr'⟩ := exists_rowMap_eq_rowIso X'
  have h : r ≫ s = eqToHom (congrArg listRow (ends_eq_of_hom s)) ≫ r' := Subsingleton.elim _ _
  have e := congrArg rowMap h
  rw [rowMap_comp, rowMap_comp] at e
  have e0 : rowMap (eqToHom (congrArg listRow (ends_eq_of_hom s))) =
      eqToHom (congrArg (fun l => obj (listRow l)) (ends_eq_of_hom s)) :=
    eqToHom_map (FreeMonoidalCategory.project signedObj) _
  have key : ∀ {A A' B B' T T' : C} (f : A ⟶ B) (f' : A' ⟶ B') (g : B ⟶ B') (i : T ⟶ B)
      (i' : T' ⟶ B') (ea : A = A') (et : T = T'), f ≫ g = eqToHom ea ≫ f' →
      Arrow.mk f = Arrow.mk i → Arrow.mk f' = Arrow.mk i' → i ≫ g = eqToHom et ≫ i' := by
    intro A A' B B' T T' f f' g i i' ea et he hf hf'
    obtain rfl : A = T := congrArg (fun φ : Arrow C => φ.left) hf
    obtain rfl : A' = T' := congrArg (fun φ : Arrow C => φ.left) hf'
    obtain rfl : f = i := Arrow.mk_injective _ _ hf
    obtain rfl : f' = i' := Arrow.mk_injective _ _ hf'
    exact he
  rw [e0] at e
  exact key _ _ _ _ _ _ _ e hr hr'

/-! ### Values compared along rebracketings -/

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The expressions `D` and `D'` have the same value under the functor of Reshetikhin and Turaev
when their rows are compared by rebracketings. -/
def EvalAgrees {X Y X' Y' : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y)
    (D' : RibbonDiagramB C X' Y') : Prop :=
  ∃ (a : X ⟶ X') (b : Y ⟶ Y'), eval θ D ≫ rowMap b = rowMap a ≫ eval θ D'

variable {θ} {X Y Z X' Y' Z' X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : FreeMonoidalCategory (C × Bool)}

/-- Agreeing expressions between the same rows have the same value. -/
theorem EvalAgrees.eval_eq {D D' : RibbonDiagramB C X Y} (h : EvalAgrees θ D D') :
    eval θ D = eval θ D' := by
  obtain ⟨a, b, e⟩ := h
  rw [rowMap_eq a (𝟙 X), rowMap_eq b (𝟙 Y), rowMap_id, rowMap_id, Category.comp_id,
    Category.id_comp] at e
  exact e

variable (θ) in
/-- Agreement is reflexive. -/
theorem EvalAgrees.refl (D : RibbonDiagramB C X Y) : EvalAgrees θ D D :=
  ⟨𝟙 X, 𝟙 Y, by rw [rowMap_id, rowMap_id, Category.comp_id, Category.id_comp]⟩

/-- Agreement is symmetric. -/
theorem EvalAgrees.symm {D : RibbonDiagramB C X Y} {D' : RibbonDiagramB C X' Y'}
    (h : EvalAgrees θ D D') : EvalAgrees θ D' D := by
  obtain ⟨a, b, e⟩ := h
  refine ⟨inv a, inv b, ?_⟩
  have ha : rowMap (inv a) ≫ rowMap a = 𝟙 (obj X') := by
    rw [← rowMap_comp, IsIso.inv_hom_id, rowMap_id]
  have hb : rowMap b ≫ rowMap (inv b) = 𝟙 (obj Y) := by
    rw [← rowMap_comp, IsIso.hom_inv_id, rowMap_id]
  calc eval θ D' ≫ rowMap (inv b)
      = rowMap (inv a) ≫ (rowMap a ≫ eval θ D') ≫ rowMap (inv b) := by
        simp [reassoc_of% ha]
    _ = rowMap (inv a) ≫ (eval θ D ≫ rowMap b) ≫ rowMap (inv b) := by rw [e]
    _ = rowMap (inv a) ≫ eval θ D := by simp [hb]

/-- Agreement is transitive. -/
theorem EvalAgrees.trans {X'' Y'' : FreeMonoidalCategory (C × Bool)} {D : RibbonDiagramB C X Y}
    {D' : RibbonDiagramB C X' Y'} {D'' : RibbonDiagramB C X'' Y''} (h : EvalAgrees θ D D')
    (h' : EvalAgrees θ D' D'') : EvalAgrees θ D D'' := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨a', b', e'⟩ := h'
  refine ⟨a ≫ a', b ≫ b', ?_⟩
  rw [rowMap_comp, rowMap_comp, reassoc_of% e, e', Category.assoc]

/-- Composites of agreeing expressions agree. -/
theorem EvalAgrees.comp {f : RibbonDiagramB C X Y} {f' : RibbonDiagramB C X' Y'}
    {g : RibbonDiagramB C Y Z} {g' : RibbonDiagramB C Y' Z'} (hf : EvalAgrees θ f f')
    (hg : EvalAgrees θ g g') : EvalAgrees θ (f.comp g) (f'.comp g') := by
  obtain ⟨a, b, e⟩ := hf
  obtain ⟨b', c, e'⟩ := hg
  refine ⟨a, c, ?_⟩
  rw [eval_comp, eval_comp, Category.assoc, e', rowMap_eq b' b, reassoc_of% e]

/-- Juxtapositions of agreeing expressions agree. -/
theorem EvalAgrees.tensor {f : RibbonDiagramB C X₁ Y₁} {f' : RibbonDiagramB C X₁' Y₁'}
    {g : RibbonDiagramB C X₂ Y₂} {g' : RibbonDiagramB C X₂' Y₂'} (hf : EvalAgrees θ f f')
    (hg : EvalAgrees θ g g') : EvalAgrees θ (f.tensor g) (f'.tensor g') := by
  obtain ⟨a, b, e⟩ := hf
  obtain ⟨a', b', e'⟩ := hg
  refine ⟨(a ⊗ₘ a' : X₁.tensor X₂ ⟶ X₁'.tensor X₂'),
    (b ⊗ₘ b' : Y₁.tensor Y₂ ⟶ Y₁'.tensor Y₂'), ?_⟩
  rw [rowMap_tensor, rowMap_tensor, eval_tensor, eval_tensor]
  show (eval θ f ⊗ₘ eval θ g) ≫ (rowMap b ⊗ₘ rowMap b') =
    (rowMap a ⊗ₘ rowMap a') ≫ (eval θ f' ⊗ₘ eval θ g')
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e, e']

/-- Two expressions whose values are rebracketings agree when their sources can be compared. -/
theorem EvalAgrees.of_rowMap {D : RibbonDiagramB C X Y} {D' : RibbonDiagramB C X' Y'}
    {s : X ⟶ Y} {s' : X' ⟶ Y'} (a : X ⟶ X') (h : eval θ D = rowMap s)
    (h' : eval θ D' = rowMap s') : EvalAgrees θ D D' :=
  ⟨a, inv s ≫ a ≫ s', by rw [h, h', ← rowMap_comp, ← rowMap_comp]; exact rowMap_eq _ _⟩

/-- Crossings of rebracketed rows agree. -/
theorem evalAgrees_crossing (a : X ⟶ X') (b : Y ⟶ Y') :
    EvalAgrees θ (RibbonDiagramB.crossing X Y) (RibbonDiagramB.crossing X' Y') := by
  refine ⟨(a ⊗ₘ b : X.tensor Y ⟶ X'.tensor Y'), (b ⊗ₘ a : Y.tensor X ⟶ Y'.tensor X'), ?_⟩
  rw [rowMap_tensor, rowMap_tensor, eval_crossing, eval_crossing]
  exact (BraidedCategory.braiding_naturality (rowMap a) (rowMap b)).symm

/-- Opposite crossings of rebracketed rows agree. -/
theorem evalAgrees_crossingInv (a : X ⟶ X') (b : Y ⟶ Y') :
    EvalAgrees θ (RibbonDiagramB.crossingInv X Y) (RibbonDiagramB.crossingInv X' Y') := by
  refine ⟨(b ⊗ₘ a : Y.tensor X ⟶ Y'.tensor X'), (a ⊗ₘ b : X.tensor Y ⟶ X'.tensor Y'), ?_⟩
  rw [rowMap_tensor, rowMap_tensor, eval_crossingInv, eval_crossingInv]
  show (β_ (obj X) (obj Y)).inv ≫ (rowMap a ⊗ₘ rowMap b) =
    (rowMap b ⊗ₘ rowMap a) ≫ (β_ (obj X') (obj Y')).inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, BraidedCategory.braiding_naturality]

/-- Full twists of rebracketed rows agree. -/
theorem evalAgrees_twist (a : X ⟶ X') :
    EvalAgrees θ (RibbonDiagramB.twist X) (RibbonDiagramB.twist X') :=
  ⟨a, a, (θ.hom.naturality (rowMap a)).symm⟩

/-- Opposite full twists of rebracketed rows agree. -/
theorem evalAgrees_twistInv (a : X ⟶ X') :
    EvalAgrees θ (RibbonDiagramB.twistInv X) (RibbonDiagramB.twistInv X') :=
  ⟨a, a, (θ.inv.naturality (rowMap a)).symm⟩

/-- Coupons on rebracketed rows that are drawn with one colour agree. -/
theorem evalAgrees_coupon (a : X ⟶ X') (b : Y ⟶ Y') (f : obj X ⟶ obj Y) (f' : obj X' ⟶ obj Y')
    (h : Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) =
      Arrow.mk ((rowIso X').hom ≫ f' ≫ (rowIso Y').inv)) :
    EvalAgrees θ (RibbonDiagramB.coupon X Y f) (RibbonDiagramB.coupon X' Y' f') := by
  refine ⟨a, b, ?_⟩
  rw [eval_coupon, eval_coupon]
  have key : ∀ {T S T' S' : C} (iX : T ≅ obj X) (iY : S ≅ obj Y) (iX' : T' ≅ obj X')
      (iY' : S' ≅ obj Y') (eT : T = T') (eS : S = S'),
      iX.hom ≫ rowMap a = eqToHom eT ≫ iX'.hom → iY.hom ≫ rowMap b = eqToHom eS ≫ iY'.hom →
      Arrow.mk (iX.hom ≫ f ≫ iY.inv) = Arrow.mk (iX'.hom ≫ f' ≫ iY'.inv) →
      f ≫ rowMap b = rowMap a ≫ f' := by
    intro T S T' S' iX iY iX' iY' eT eS hX hY hA
    subst eT eS
    rw [eqToHom_refl, Category.id_comp] at hX hY
    have e := Arrow.mk_injective _ _ hA
    have e' : f = iX.inv ≫ (iX'.hom ≫ f' ≫ iY'.inv) ≫ iY.hom := by simp [← e]
    rw [e']
    simp [hY, ← hX]
  exact key (rowIso X) (rowIso Y) (rowIso X') (rowIso Y') _ _ (rowIso_hom_comp_rowMap a)
    (rowIso_hom_comp_rowMap b) h

end RibbonDiagramB

end
