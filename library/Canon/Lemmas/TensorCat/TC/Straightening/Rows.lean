import Canon.Lemmas.Links3.HigherCategory.DuskinNerve
import Canon.Lemmas.TensorCat.TC.Straightening.PushData
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# Maps to the rows of a bicategory

The rows of a bicategory are the nerves of the bicategories with the same objects whose 1-cells are
chains of 1-cells and 2-cells.  A map from a bisimplicial set `Z` to the rows is given by a diagram
of objects, 1-cells and invertible 2-cells on the vertices of `Z` in the second direction, and by a
2-cell for every edge in the second direction.  Compatibility with the simplices of higher dimension
in the second direction costs nothing more.

## Main definitions

* `TensorCat.RowsDiagram Z B`: the diagrams of shape `Z` in the rows of `B`.
* `TensorCat.RowsDiagram.toRows`: the map to the rows that such a diagram gives.
-/

universe a v w w'

open CategoryTheory Simplicial SSet Opposite Bicategory
open Published2.DuskinNerve ComparisonTheorems.TCPresentation

namespace TensorCat

section Places

variable {X : SSet.{a}} {l : SimplexCategory} (s : X.obj (op l)) {i j k : Fin (l.len + 1)}

/-- The vertex of a simplex at a place. -/
abbrev place (i : Fin (l.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ l i).op s

/-- The edge of a simplex between two places. -/
def placeEdge (h : i ≤ j) : Edge (place s i) (place s j) :=
  .mk (X.map (SimplexCategory.mkOfLe (n := l.len) i j h).op s)
    (map_map_of_eq (SimplexCategory.Hom.ext_zero_left _ _) s)
    (map_map_of_eq (SimplexCategory.Hom.ext_zero_left _ _) s)

/-- The edge of a simplex from a place to itself is degenerate. -/
theorem placeEdge_refl (i : Fin (l.len + 1)) : placeEdge s (le_refl i) = .id (place s i) :=
  Edge.ext (map_map_of_eq (SimplexCategory.Hom.ext_one_left _ _) s).symm

/-- The triangle of a simplex between three places. -/
def placeTriangle (h : i ≤ j) (h' : j ≤ k) :
    Edge.CompStruct (placeEdge s h) (placeEdge s h') (placeEdge s (h.trans h')) :=
  .mk (X.map (SimplexCategory.mkOfLeComp (n := l.len) i j k h h').op s)
    (map_map_of_eq (SimplexCategory.Hom.ext_one_left _ _) s)
    (map_map_of_eq (SimplexCategory.Hom.ext_one_left _ _) s)
    (map_map_of_eq (SimplexCategory.Hom.ext_one_left _ _) s)

end Places

/-- A diagram of shape `Z`, a bisimplicial set, in the rows of a bicategory `B`: a diagram in `B` on
the simplices that are vertices in the second direction, with a 2-cell of `B` for every edge in the
second direction between two edges in the first direction. -/
structure RowsDiagram (Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}) (B : Type v) [Bicategory.{w, w'} B] extends
    Diagram (base Z) B where
  /-- The 2-cell of an edge in the second direction. -/
  cell {x y : (base Z) _⦋0⦌} {e e' : Edge x y} (s : Cell e e') : map e ⟶ map e'
  /-- The 2-cell of a degenerate edge is an identity. -/
  cell_id {x y : (base Z) _⦋0⦌} (e : Edge x y) : cell (.id e.edge) = 𝟙 (map e)
  /-- The 2-cells of the edges of a triangle compose. -/
  cell_comp {x y : (base Z) _⦋0⦌} {e e' e'' : Edge x y} {s : Cell e e'} {s' : Cell e' e''}
    {s'' : Cell e e''} (T : Edge.CompStruct s s' s'') : cell s ≫ cell s' = cell s''
  /-- The 2-cells are compatible with those of the triangles in the first direction. -/
  comp_cell {x y z : (base Z) _⦋0⦌} {e e' : Edge x y} {f f' : Edge y z} {g g' : Edge x z}
    {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'} (T : Prism t t') :
    (cell T.first ▷ map f ≫ map e' ◁ cell T.second) ≫ (comp t').hom = (comp t).hom ≫ cell T.third

section Rows

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}} {l : SimplexCategory}

/-- The vertices in the second direction of a simplex are natural in the first direction. -/
theorem map_place {m n : SimplexCategory} (θ : m ⟶ n) (s : (Z.obj (op n)).obj (op l))
    (i : Fin (l.len + 1)) :
    (base Z).map θ.op (place s i) = place ((Z.map θ.op).app (op l) s) i :=
  (Z.map θ.op).naturality_apply (SimplexCategory.const ⦋0⦌ l i).op s

variable (hZ : HasDiscreteObjects Z)
include hZ

/-- All vertices in the second direction of a simplex over an object are equal. -/
theorem HasDiscreteObjects.place_eq (x : (Z.obj (op ⦋0⦌)).obj (op l)) (i : Fin (l.len + 1)) :
    place x i = place x 0 := by
  have h := (placeEdge x (Fin.zero_le i)).tgt_eq
  rw [hZ.edge_eq] at h
  exact h.symm.trans (Edge.id (place x 0)).tgt_eq

variable {x y z : (Z.flip.obj (op l)) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}

/-- The edge at a place of a chain of edges. -/
def rowEdge (e : Edge x y) (i : Fin (l.len + 1)) :
    Edge (X := base Z) (place (X := Z.obj (op ⦋0⦌)) x 0) (place (X := Z.obj (op ⦋0⦌)) y 0) :=
  .mk (place (X := Z.obj (op ⦋1⦌)) e.edge i)
    ((map_place (SimplexCategory.δ 1) e.edge i).trans
      ((congrArg (place (X := Z.obj (op ⦋0⦌)) · i) e.src_eq).trans (hZ.place_eq x i)))
    ((map_place (SimplexCategory.δ 0) e.edge i).trans
      ((congrArg (place (X := Z.obj (op ⦋0⦌)) · i) e.tgt_eq).trans (hZ.place_eq y i)))

/-- The triangle at a place of a chain of triangles. -/
def rowTriangle (t : Edge.CompStruct e f g) (i : Fin (l.len + 1)) :
    Edge.CompStruct (rowEdge hZ e i) (rowEdge hZ f i) (rowEdge hZ g i) :=
  .mk (place (X := Z.obj (op ⦋2⦌)) t.simplex i)
    ((map_place (SimplexCategory.δ 2) t.simplex i).trans
      (congrArg (place (X := Z.obj (op ⦋1⦌)) · i) t.d₂))
    ((map_place (SimplexCategory.δ 0) t.simplex i).trans
      (congrArg (place (X := Z.obj (op ⦋1⦌)) · i) t.d₀))
    ((map_place (SimplexCategory.δ 1) t.simplex i).trans
      (congrArg (place (X := Z.obj (op ⦋1⦌)) · i) t.d₁))

/-- The edge between two places of a chain of edges. -/
abbrev rowCell (e : Edge x y) {i j : Fin (l.len + 1)} (h : i ≤ j) :
    Cell (rowEdge hZ e i) (rowEdge hZ e j) :=
  placeEdge (X := Z.obj (op ⦋1⦌)) e.edge h

/-- The edge between two places of a chain of triangles. -/
abbrev rowPrism (t : Edge.CompStruct e f g) {i j : Fin (l.len + 1)} (h : i ≤ j) :
    Prism (rowTriangle hZ t i) (rowTriangle hZ t j) :=
  placeEdge (X := Z.obj (op ⦋2⦌)) t.simplex h

omit hZ in
/-- Operators in the first direction send the edges of a simplex between places to those of its
image. -/
theorem placeEdge_map_ofEq {m n : SimplexCategory} (θ : m ⟶ n) (s : (Z.obj (op n)).obj (op l))
    {s' : (Z.obj (op m)).obj (op l)} (h : (Z.map θ.op).app (op l) s = s') {i j : Fin (l.len + 1)}
    (hij : i ≤ j) {a b : (Z.obj (op m)) _⦋0⦌} {ha : (Z.map θ.op).app _ (place s i) = a}
    {hb : (Z.map θ.op).app _ (place s j) = b} :
    (((placeEdge s hij).map (Z.map θ.op)).ofEq ha hb).edge = (placeEdge s' hij).edge := by
  subst h
  exact (Z.map θ.op).naturality_apply (SimplexCategory.mkOfLe (n := l.len) i j hij).op s

variable {B : Type v} [Bicategory.{w, w'} B] (D : RowsDiagram Z B)

/-- The chain of 1-cells at a chain of edges. -/
def RowsDiagram.chain (e : Edge x y) : Fin (l.len + 1) ⥤
    (D.obj (place (X := Z.obj (op ⦋0⦌)) x 0) ⟶ D.obj (place (X := Z.obj (op ⦋0⦌)) y 0)) where
  obj i := D.map (rowEdge hZ e i)
  map u := D.cell (rowCell hZ e (leOfHom u))
  map_id i := (congrArg D.cell (placeEdge_refl _ i)).trans (D.cell_id _)
  map_comp u v := (D.cell_comp (placeTriangle _ (leOfHom u) (leOfHom v))).symm

/-- The 2-cells at a chain of triangles. -/
def RowsDiagram.chainComp (t : Edge.CompStruct e f g) :
    Published.HigherCategory.ChainCategory.hcomp (D.chain hZ e) (D.chain hZ f) ≅ D.chain hZ g :=
  NatIso.ofComponents (fun i => D.comp (rowTriangle hZ t i)) fun {i j} u => by
    have h := D.comp_cell (rowPrism hZ t (leOfHom u))
    rw [show Prism.first (rowPrism hZ t (leOfHom u)) = rowCell hZ e (leOfHom u) from
        Edge.ext (placeEdge_map_ofEq (SimplexCategory.δ 2) t.simplex t.d₂ _),
      show Prism.second (rowPrism hZ t (leOfHom u)) = rowCell hZ f (leOfHom u) from
        Edge.ext (placeEdge_map_ofEq (SimplexCategory.δ 0) t.simplex t.d₀ _),
      show Prism.third (rowPrism hZ t (leOfHom u)) = rowCell hZ g (leOfHom u) from
        Edge.ext (placeEdge_map_ofEq (SimplexCategory.δ 1) t.simplex t.d₁ _)] at h
    exact h

omit hZ in
/-- The 2-cell of an edge that is degenerate is an identity. -/
theorem RowsDiagram.cell_eq_eqToHom {a b : (base Z) _⦋0⦌} {e e' : Edge a b} (s : Cell e e')
    (h : e = e') (hs : s.edge = (Z.obj (op ⦋1⦌)).σ 0 e.edge) :
    D.cell s = eqToHom (congrArg D.map h) := by
  subst h
  obtain rfl : s = .id e.edge := Edge.ext hs
  exact D.cell_id e

/-- The edge at a place of a chain of degenerate edges is degenerate. -/
theorem rowEdge_id (x : (Z.flip.obj (op l)) _⦋0⦌) (i : Fin (l.len + 1)) :
    rowEdge hZ (.id x) i = .id (X := base Z) (place (X := Z.obj (op ⦋0⦌)) x 0) := by
  refine Edge.ext ((map_place (l := l) (SimplexCategory.σ 0) x i).symm.trans ?_)
  rw [hZ.place_eq x i]
  rfl

/-- The edge between two places of a chain of degenerate edges is degenerate. -/
theorem rowCell_id (x : (Z.flip.obj (op l)) _⦋0⦌) {i j : Fin (l.len + 1)} (h : i ≤ j) :
    (rowCell hZ (.id x) h).edge = (Z.obj (op ⦋1⦌)).σ 0 (rowEdge hZ (.id x) i).edge := by
  refine ((Z.map (SimplexCategory.σ 0).op).naturality_apply
    (SimplexCategory.mkOfLe (n := l.len) i j h).op x).symm.trans ?_
  refine (congrArg _ (hZ.edge_eq (placeEdge (X := Z.obj (op ⦋0⦌)) x h))).trans ?_
  exact ((Z.map (SimplexCategory.σ 0).op).naturality_apply (SimplexCategory.σ 0).op _).trans
    (congrArg _ (map_place (l := l) (SimplexCategory.σ 0) x i))

/-- The diagram of chains at a row. -/
def RowsDiagram.row (l : SimplexCategory) : Diagram (Z.flip.obj (op l)) (Chains B l) where
  obj x := D.obj (place (X := Z.obj (op ⦋0⦌)) x 0)
  map := D.chain hZ
  comp := D.chainComp hZ
  map_id x := by
    refine CategoryTheory.Functor.ext (fun i => (congrArg D.map (rowEdge_id hZ x i)).trans
      (D.map_id _)) fun i j u => ?_
    refine (D.cell_eq_eqToHom (rowCell hZ (.id x) (leOfHom u))
      ((rowEdge_id hZ x i).trans (rowEdge_id hZ x j).symm) (rowCell_id hZ x _)).trans ?_
    change _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm
  comp_idComp e := NatTrans.ext (funext fun i => by
    refine (D.comp_of_eq_idComp (rowTriangle hZ (.idComp e) i) (rowEdge_id hZ _ i)
      (map_place (l := l) (SimplexCategory.σ 0) e.edge i).symm
      (by rw [rowEdge_id, D.map_id])).trans ?_
    rw [NatTrans.comp_app, eqToHom_app]
    rfl)
  comp_compId e := NatTrans.ext (funext fun i => by
    refine (D.comp_of_eq_compId (rowTriangle hZ (.compId e) i) (rowEdge_id hZ _ i)
      (map_place (l := l) (SimplexCategory.σ 1) e.edge i).symm
      (by rw [rowEdge_id, D.map_id])).trans ?_
    rw [NatTrans.comp_app, eqToHom_app]
    rfl)
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := NatTrans.ext (funext fun i =>
    D.comp_assoc (rowTriangle hZ t₀ i) (rowTriangle hZ t₁ i) (rowTriangle hZ t₂ i)
      (rowTriangle hZ t₃ i) (place (X := Z.obj (op ⦋3⦌)) s i)
      ((map_place (l := l) (SimplexCategory.δ 0) s i).trans
        (congrArg (place (X := Z.obj (op ⦋2⦌)) · i) h₀))
      ((map_place (l := l) (SimplexCategory.δ 1) s i).trans
        (congrArg (place (X := Z.obj (op ⦋2⦌)) · i) h₁))
      ((map_place (l := l) (SimplexCategory.δ 2) s i).trans
        (congrArg (place (X := Z.obj (op ⦋2⦌)) · i) h₂))
      ((map_place (l := l) (SimplexCategory.δ 3) s i).trans
        (congrArg (place (X := Z.obj (op ⦋2⦌)) · i) h₃)))

end Rows

section Naturality

/-- Chains of 1-cells are equal when their members are. -/
theorem chain_heq {B : Type v} [Bicategory.{w, w'} B] {J : Type*} [Category* J] {a b a' b' : B}
    (ha : a = a') (hb : b = b') {F : J ⥤ (a ⟶ b)} {F' : J ⥤ (a' ⟶ b')} (h : ∀ j, F.obj j ≍ F'.obj j)
    (h' : ∀ {i j : J} (u : i ⟶ j), F.map u ≍ F'.map u) : F ≍ F' := by
  subst ha hb
  exact heq_of_eq (CategoryTheory.Functor.hext (fun j => eq_of_heq (h j)) fun _ _ u => h' u)

/-- Chains of invertible 2-cells are equal when their members are. -/
theorem chainIso_heq {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}
    {a b c a' b' c' : B} (ha : a = a') (hb : b = b') (hc : c = c')
    {F : Fin (l.len + 1) ⥤ (a ⟶ b)} {G : Fin (l.len + 1) ⥤ (b ⟶ c)}
    {H : Fin (l.len + 1) ⥤ (a ⟶ c)} {F' : Fin (l.len + 1) ⥤ (a' ⟶ b')}
    {G' : Fin (l.len + 1) ⥤ (b' ⟶ c')} {H' : Fin (l.len + 1) ⥤ (a' ⟶ c')} (hF : F ≍ F')
    (hG : G ≍ G') (hH : H ≍ H')
    {α : Published.HigherCategory.ChainCategory.hcomp F G ≅ H}
    {α' : Published.HigherCategory.ChainCategory.hcomp F' G' ≅ H'}
    (h : ∀ j, (α.app j : F.obj j ≫ G.obj j ≅ H.obj j) ≍
      (α'.app j : F'.obj j ≫ G'.obj j ≅ H'.obj j)) : α ≍ α' := by
  subst ha hb hc hF hG hH
  exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun j =>
    congrArg Iso.hom (eq_of_heq (h j)))))

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}} (hZ : HasDiscreteObjects Z) {B : Type v}
  [Bicategory.{w, w'} B] (D : RowsDiagram Z B)

/-- The 2-cell of an edge depends only on the simplex. -/
theorem RowsDiagram.cell_heq {x y x' y' : (base Z) _⦋0⦌} {e e' : Edge x y} {f f' : Edge x' y'}
    {s : Cell e e'} {s' : Cell f f'} (h : s.edge = s'.edge) : D.cell s ≍ D.cell s' := by
  have h₀ : e.edge = f.edge := src_eq_of_edge_eq h
  have h₁ : e'.edge = f'.edge := tgt_eq_of_edge_eq h
  obtain rfl := src_eq_of_edge_eq h₀
  obtain rfl := tgt_eq_of_edge_eq h₀
  obtain rfl : e = f := Edge.ext h₀
  obtain rfl : e' = f' := Edge.ext h₁
  obtain rfl : s = s' := Edge.ext h
  rfl

/-- The diagrams of chains at the rows are compatible with the restriction of chains. -/
theorem RowsDiagram.comap_row {l m : SimplexCategory} (θ : m ⟶ l) :
    (D.row hZ m).comap (Z.flip.map θ.op) = Chains.reindex θ (D.row hZ l) := by
  have hobj (x : (Z.flip.obj (op l)) _⦋0⦌) :
      D.obj (place (X := Z.obj (op ⦋0⦌)) ((Z.flip.map θ.op).app _ x) 0) =
        D.obj (place (X := Z.obj (op ⦋0⦌)) x 0) :=
    congrArg D.obj ((map_map_of_eq (X := Z.obj (op ⦋0⦌))
      (SimplexCategory.Hom.ext_zero_left _ _) x).trans (hZ.place_eq x (θ.toOrderHom 0)))
  have hmap {x y : (Z.flip.obj (op l)) _⦋0⦌} (e : Edge x y) :
      D.chain hZ (e.map (Z.flip.map θ.op)) ≍ (Chains.restrict θ _ _).obj (D.chain hZ e) :=
    chain_heq (hobj x) (hobj y)
      (fun i => D.map_heq (map_map_of_eq (X := Z.obj (op ⦋1⦌))
        (SimplexCategory.Hom.ext_zero_left _ _) e.edge))
      (fun u => D.cell_heq (map_map_of_eq (X := Z.obj (op ⦋1⦌))
        (SimplexCategory.Hom.ext_one_left _ _) e.edge))
  exact Diagram.ext_heq hobj hmap fun {x y z e f g} t =>
    chainIso_heq (hobj x) (hobj y) (hobj z) (hmap e) (hmap f) (hmap g) fun i =>
      D.comp_heq (map_map_of_eq (X := Z.obj (op ⦋2⦌)) (SimplexCategory.Hom.ext_zero_left _ _)
        t.simplex)

end Naturality

/-- The map to the rows of a bicategory that a diagram of shape `Z` in the rows is. -/
def RowsDiagram.toRows {B : Type v} [Bicategory.{w, w'} B]
    {Z : SimplexCategoryᵒᵖ ⥤ SSet.{max v w w'}} (hZ : HasDiscreteObjects Z) (D : RowsDiagram Z B) :
    Z.flip ⟶ chainNerve B where
  app l := (D.row hZ l.unop).toHom
  naturality l m θ := by
    ext n s
    refine Eq.trans ?_ (congrArg (Diagram.comap (SSet.yonedaEquiv.symm s)) (D.comap_row hZ θ.unop))
    exact congrArg (fun φ => (D.row hZ m.unop).comap φ)
      (SSet.yonedaEquiv_symm_comp s (Z.flip.map θ)).symm

end TensorCat
