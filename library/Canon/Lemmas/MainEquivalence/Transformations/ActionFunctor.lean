import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# An action of the nerve of a category on homotopy categories

A map `C × N J ⟶ D` from the product with the nerve of a category `J` gives for each object of `J` a
map `C ⟶ D`, and for each arrow of `J` a transformation of the functors of homotopy categories of
these maps.  Composites go to composites.

## Main definitions

* `InfinityCat.pairedEdge`: the image of an edge and an arrow.
* `InfinityCat.actionFunctor`: the functor.

## Main results

* `InfinityCat.edge_pairedEdge_map`: naturality in the action.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- An object as a vertex of the nerve. -/
def simplexOfObject {J : Type u} [Category.{u} J] (j : J) : (nerve J) _⦋0⦌ :=
  nerveEquiv.symm j

variable {C D : SSet.{u}} {J : Type u} [Category.{u} J] {W : C ⊗ nerve J ⟶ D} {P : J → (C ⟶ D)}
  (hP : ∀ j, lift (𝟙 C) (SSet.const (simplexOfObject j)) ≫ W = P j)

include hP in
/-- The values at an object, on simplices. -/
theorem app_nerve_const (j : J) {n : SimplexCategoryᵒᵖ} (z : C.obj n) :
    W.app n (z, (nerve J).map (n.unop.const _ 0).op (simplexOfObject j)) = (P j).app n z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (hP j) n) z

include hP in
/-- The values at an object, on vertices. -/
theorem app_simplexOfObject (j : J) (z : C _⦋0⦌) :
    W.app (op ⦋0⦌) (z, simplexOfObject j) = (P j).app _ z := by
  rw [← app_nerve_const hP j z, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply]

/-- The image of an edge and an arrow. -/
def pairedEdge {x y : C _⦋0⦌} (p : Edge x y) {i j : J} (f : i ⟶ j) :
    Edge ((P i).app _ x) ((P j).app _ y) :=
  Edge.mk (W.app (op ⦋1⦌) (p.edge, (nerve.edgeMk f).edge))
    (((LocalizationExistence.pairEdge p (nerve.edgeMk f)).map W).src_eq.trans
      (app_simplexOfObject hP i x))
    (((LocalizationExistence.pairEdge p (nerve.edgeMk f)).map W).tgt_eq.trans
      (app_simplexOfObject hP j y))

/-- An edge paired with an identity. -/
theorem pairedEdge_id {x y : C _⦋0⦌} (p : Edge x y) (j : J) :
    pairedEdge hP p (𝟙 j) = p.map (P j) := by
  refine Edge.ext (Eq.trans ?_ (app_nerve_const hP j p.edge))
  refine congrArg (fun e => W.app (op ⦋1⦌) (p.edge, e)) ((congrArg Edge.edge
    (nerve.edgeMk_id j)).trans ?_)
  exact congrArg (fun f => (nerve J).map f (simplexOfObject j))
    (congrArg Quiver.Hom.op (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))

/-- The image of a triangle and a composite. -/
theorem homMk_pairedEdge_comp {x y z : C _⦋0⦌} {p : Edge x y} {q : Edge y z} {r : Edge x z}
    (c : Edge.CompStruct p q r) {i j l : J} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l} (e : f ≫ g = h) :
    HomotopyCategory.homMk (pairedEdge hP p f).toTruncated ≫
        HomotopyCategory.homMk (pairedEdge hP q g).toTruncated =
      HomotopyCategory.homMk (pairedEdge hP r h).toTruncated := by
  let d := ((nerve.nonempty_compStruct_iff f g h).2 e).some
  let t := (LocalizationExistence.pairCompStruct c d).map W
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
    (W.app (op ⦋2⦌) (c.simplex, d.simplex)) t.d₂ t.d₀ t.d₁ : Edge.CompStruct (pairedEdge hP p f)
      (pairedEdge hP q g) (pairedEdge hP r h)).toTruncated

/-- The image of an edge and an arrow under a map of the values. -/
theorem edge_pairedEdge_map {D' : SSet.{u}} {J' : Type u} [Category.{u} J'] {W' : C ⊗ nerve J' ⟶ D'}
    {P' : J' → (C ⟶ D')} (hP' : ∀ j, lift (𝟙 C) (SSet.const (simplexOfObject j)) ≫ W' = P' j)
    {q : J ⥤ J'} {g : D ⟶ D'} (h : C ◁ nerveMap q ≫ W' = W ≫ g) {x y : C _⦋0⦌} (p : Edge x y)
    {i j : J} (f : i ⟶ j) :
    (pairedEdge hP' p (q.map f)).edge = ((pairedEdge hP p f).map g).edge := by
  let z : (C ⊗ nerve J) _⦋1⦌ := (p.edge, (nerve.edgeMk f).edge)
  refine Eq.trans ?_ (congrArg (fun m : C ⊗ nerve J ⟶ D' => m.app (op ⦋1⦌) z) h)
  exact congrArg (fun e => W'.app (op ⦋1⦌) (p.edge, e))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **The functor of an action** to the functors of homotopy categories. -/
def actionFunctor : J ⥤ hoFunctor.obj C ⥤ hoFunctor.obj D where
  obj j := (hoFunctor.map (P j)).toFunctor
  map f := HomotopyCategory.mkNatTrans
    (fun x => HomotopyCategory.homMk (pairedEdge hP (Edge.id x) f).toTruncated) fun x y e => by
      obtain ⟨p, rfl⟩ : ∃ p : Edge (X := C) x y, p.toTruncated = e :=
        ⟨Edge.mk e.edge e.src_eq e.tgt_eq, rfl⟩
      have h₁ := homMk_pairedEdge_comp hP (Edge.CompStruct.compId p) (Category.id_comp f)
      have h₂ := homMk_pairedEdge_comp hP (Edge.CompStruct.idComp p) (Category.comp_id f)
      exact (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated ≫ _)
        (pairedEdge_id hP p _)).symm.trans (h₁.trans (h₂.symm.trans
          (congrArg (fun e : Edge _ _ => _ ≫ HomotopyCategory.homMk e.toTruncated)
            (pairedEdge_id hP p _))))
  map_id j := by
    ext a
    obtain ⟨(x : C _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective a
    exact (congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
      ((pairedEdge_id hP (Edge.id x) j).trans (Edge.map_id _ _))).trans
        (HomotopyCategory.homMk_id _)
  map_comp f g := by
    ext a
    obtain ⟨(x : C _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective a
    exact (homMk_pairedEdge_comp hP (Edge.CompStruct.idCompId x) rfl).symm

end InfinityCat

end
