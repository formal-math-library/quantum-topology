import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.UnitBoxes
import Canon.TangleGeneral.Values.Proofs.Exports.Boxes

/-!
# Configurations of pairs times an edge

Two cells of a diagram in three directions, with an edge in the first one and stacked in the other
two, give a configuration of a pair times the edge.

## Main definitions

* `Supplements.edgeConfiguration h`: the configuration.

## Main results

* `Supplements.edgeConfiguration_mem_range`: its old data in a subdiagram.
* `Supplements.upperLeft_edgeConfiguration`, `Supplements.long_edgeConfiguration`: its boxes.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (embFace topFace pairIndex pairCell_le pairLong_le pairRegion unitIndex
  upperLeftVertices longVertices)
open CobordismGeneral.Generation (cubeIndex cubeBox cubeOld cubePairIndex cubeRegion cubeOld_le
  cubeCell_le cubeLong_le long_mem_pairLong upperLeft_mem_pairCell)
open CobordismGeneral.Values (consIndex)
open TangleGeneral.Values
open Canon (mapSpace)

noncomputable section

namespace Supplements

/-- A map out of a shape with values over an edge, as a map out of the edge times the shape. -/
def edgeHom {N : ℕ} {K : Fin N → SimplexCategory} {s : Faces K}
    {A : TangleGeneral.Local.Diagram (N + 1)}
    (c : (shape s).toDiagram ⟶ (consIndex ⦋1⦌ N).op ⋙ A) : (shape (consFaces s)).toDiagram ⟶ A :=
  (consShapeIso s).inv ≫ ((spreadAdjunction ⦋1⦌ N).homEquiv _ A).symm c

/-- The box of the last two directions, with an edge in front. -/
def overEdge : op ((consIndex ⦋1⦌ 2).obj unitIndex) ⟶ op (cubeIndex 3) :=
  Quiver.Hom.op fun j => match j with
    | 0 => 𝟙 ⦋1⦌
    | 1 => 𝟙 ⦋1⦌
    | 2 => 𝟙 ⦋1⦌

variable {A P : TangleGeneral.Local.Diagram 3}

variable (A) in
/-- An end of the edge. -/
def edgeEnd (x : Fin 2) (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((consIndex ⦋1⦌ 2).op ⋙ A).obj k ⟶ ((consIndex ⦋0⦌ 2).op ⋙ A).obj k :=
  (Functor.whiskerRight (NatTrans.op (consIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) 2)) A).app k

variable {w : (((consIndex ⦋1⦌ 2).op ⋙ A).obj (op (cellIndex 1 2))) _⦋0⦌}
  {r : (((consIndex ⦋1⦌ 2).op ⋙ A).obj (op (cellIndex 2 1))) _⦋0⦌}

/-- The configuration of two cells, times an edge. -/
def edgeConfiguration (h : IsStacked w r) : (shape (cubeRegion 1)).toDiagram ⟶ A :=
  edgeHom (pairConfiguration h)

/-- The value of the configuration at a face is that of the configuration of the two cells at its
last two directions, at the position of its first one. -/
theorem edgeConfiguration_app (h : IsStacked w r) {d : (Fin 3 → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (f : ((shape (cubeRegion 1)).toDiagram.obj d).obj l) :
    ((edgeConfiguration h).app d).app l f = (A.map (headMapOf d (f.1.unop 0))).app l
      (((pairConfiguration h).app ((tailPart 2).obj d)).app l
        ⟨Quiver.Hom.op fun i => f.1.unop i.succ, f.2⟩) :=
  rfl

/-- The configuration of two cells whose ends lie in a subdiagram has its ends there. -/
theorem edgeEnd_pairConfiguration_mem_range (i : P ⟶ A) (h : IsStacked w r) {x : Fin 2}
    (hw : (edgeEnd A x _).app (op ⦋0⦌) w ∈ Set.range ((i.app _).app (op ⦋0⦌)))
    (hr : (edgeEnd A x _).app (op ⦋0⦌) r ∈ Set.range ((i.app _).app (op ⦋0⦌)))
    {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((shape pairRegion).toDiagram.obj d).obj l) :
    (edgeEnd A x d).app l (((pairConfiguration h).app d).app l f) ∈
      Set.range ((i.app ((consIndex ⦋0⦌ 2).op.obj d)).app l) := by
  have key {k : (Fin 2 → SimplexCategory)ᵒᵖ} {z : (((consIndex ⦋1⦌ 2).op ⋙ A).obj k) _⦋0⦌}
      (hz : (edgeEnd A x k).app (op ⦋0⦌) z ∈ Set.range ((i.app _).app (op ⦋0⦌))) (g : k ⟶ d) :
      (edgeEnd A x d).app l (((elementHom z).app d).app l g) ∈
        Set.range ((i.app ((consIndex ⦋0⦌ 2).op.obj d)).app l) := by
    obtain ⟨y, hy⟩ := hz
    let y' : (((consIndex ⦋0⦌ 2).op ⋙ P).obj k) _⦋0⦌ := y
    refine ⟨((elementHom y').app d).app l g, ?_⟩
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (elementHom_comp y' (Functor.whiskerLeft (consIndex ⦋0⦌ 2).op i)) d) l) g
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (elementHom_comp z (Functor.whiskerRight (NatTrans.op (consIndexMap
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) 2)) A)) d) l) g
    exact e₁.trans ((congrArg (fun t => ((elementHom t).app d).app l g) hy).trans e₂.symm)
  obtain ⟨f, hR⟩ := f
  rcases shape_pairRegion_le (l := l) f hR with hl | hu
  · rw [pairConfiguration_lower h f hR hl]
    exact key hw _
  · rw [pairConfiguration_upper h f hR hu]
    exact key hr _

/-- **The old data of the configuration** lie in a subdiagram when those over the edge and the ends
of both cells do. -/
theorem edgeConfiguration_mem_range (i : P ⟶ A) (h : IsStacked w r)
    (hf : IsFilled w r (Functor.whiskerLeft (consIndex ⦋1⦌ 2).op i))
    (hw : ∀ x, (edgeEnd A x _).app (op ⦋0⦌) w ∈ Set.range ((i.app _).app (op ⦋0⦌)))
    (hr : ∀ x, (edgeEnd A x _).app (op ⦋0⦌) r ∈ Set.range ((i.app _).app (op ⦋0⦌)))
    {d : (Fin 3 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((shape (cubeOld 1)).toDiagram.obj d).obj l) :
    ((shapeMap ((cubeOld_le 1).trans (cubeCell_le 1)) ≫ edgeConfiguration h).app d).app l f ∈
      Set.range ((i.app d).app l) := by
  obtain ⟨f, hR, hO⟩ := f
  refine Set.mem_of_eq_of_mem (edgeConfiguration_app h ⟨f, hR⟩) ?_
  rcases hO with hO | hE
  · obtain ⟨y, hy⟩ := hf.mem_range h (d := (tailPart 2).obj d)
      ⟨Quiver.Hom.op fun i => f.unop i.succ, hO⟩
    let a := headMapOf (q := ⦋1⦌) d (f.unop 0)
    exact ⟨(P.map a).app l y, (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a) l)
      y).trans (congrArg ((A.map a).app l) hy :)⟩
  · let x : Fin 2 := (f.unop 0).toOrderHom 0
    have hx (u : Fin ((d.unop 0).len + 1)) : (f.unop 0).toOrderHom u = x := by
      by_contra hne
      refine (hE.resolve_right id) ?_
      have h₁ := Finset.mem_image_of_mem (f.unop 0).toOrderHom (Finset.mem_univ u)
      have h₂ := Finset.mem_image_of_mem (f.unop 0).toOrderHom
        (Finset.mem_univ (0 : Fin ((d.unop 0).len + 1)))
      rcases (by decide : ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) _ _ hne with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha ▸ h₁, hb ▸ h₂⟩
      · exact ⟨hb ▸ h₂, ha ▸ h₁⟩
    let a := headMapOf (q := ⦋0⦌) d (SimplexCategory.const (d.unop 0) ⦋0⦌ 0)
    have e : headMapOf (q := ⦋1⦌) d (f.unop 0) =
        (NatTrans.op (consIndexMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ x) 2)).app ((tailPart 2).obj d) ≫
          a := by
      refine Quiver.Hom.unop_inj (funext fun j => ?_)
      induction j using Fin.cases with
      | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hx))
      | succ j => exact (Category.id_comp _).symm
    obtain ⟨y, hy⟩ := edgeEnd_pairConfiguration_mem_range i h (hw x) (hr x) (l := l)
      ⟨Quiver.Hom.op fun i => f.unop i.succ, hR⟩
    refine ⟨(P.map a).app l y, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a) l) y).trans
      ((congrArg ((A.map a).app l) hy).trans ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg A.map e).trans
      (A.map_comp _ _)) l) _).symm

/-- A box of the configuration of two cells, times the edge. -/
theorem faceBox_edgeConfiguration (h : IsStacked w r)
    {v : ∀ i : Fin 2, Fin 2 ↪o Fin ((pairIndex i).len + 1)} {s : Faces pairIndex}
    {t : Faces (cubePairIndex 1)} (hs : s ≤ pairRegion) (ht : t ≤ cubeRegion 1)
    (hv : embFace v (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈ s)
    (hv' : embFace (cubeBox 1 v) (Function.Embedding.refl (Fin 1)) (topFace 1 (cubeIndex 3)) ∈ t)
    {z : (((consIndex ⦋1⦌ 2).op ⋙ A).obj (op unitIndex)) _⦋0⦌}
    (hz : shapeBox v hv ≫ shapeMap hs ≫ pairConfiguration h = elementHom z) :
    faceBox (cubeBox 1 v) hv' ≫ shapeMap ht ≫ edgeConfiguration h =
      elementHom ((A.map overEdge).app (op ⦋0⦌) z) := by
  ext d l g
  let a : d.unop 0 ⟶ ⦋1⦌ := g.unop 0
  let g' : op unitIndex ⟶ (tailPart 2).obj d := Quiver.Hom.op fun i => g.unop i.succ
  refine Eq.trans (b := (A.map (headMapOf d a)).app l
    (((elementHom z).app ((tailPart 2).obj d)).app l g')) ?_ ?_
  · rw [← hz]
    exact (edgeConfiguration_app h _).trans (congrArg (fun a : d.unop 0 ⟶ ⦋1⦌ =>
      (A.map (headMapOf d a)).app l (((shapeBox v hv ≫ shapeMap hs ≫ pairConfiguration h).app
        _).app l g')) (Category.comp_id a))
  · change (A.map _).app l ((A.obj _).map _ ((A.map _).app _ z)) =
      (A.obj d).map _ ((A.map g).app _ ((A.map overEdge).app _ z))
    rw [NatTrans.naturality_apply, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      ← A.map_comp, ← A.map_comp]
    refine congrArg (fun f => (A.obj d).map _ ((A.map f).app _ z))
      (Quiver.Hom.unop_inj (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The upper left box of the configuration. -/
theorem upperLeft_edgeConfiguration (h : IsStacked w r) :
    faceBox (cubeBox 1 upperLeftVertices) cubeBox_upperLeft.1 ≫ shapeMap (cubeCell_le 1) ≫
      edgeConfiguration h = elementHom ((A.map overEdge).app (op ⦋0⦌) (firstBox r)) :=
  faceBox_edgeConfiguration h pairCell_le _ upperLeft_mem_pairCell _ (upperLeft_pairConfiguration h)

/-- The long box of the configuration. -/
theorem long_edgeConfiguration (h : IsStacked w r) :
    faceBox (cubeBox 1 longVertices) cubeBox_long.1 ≫ shapeMap (cubeLong_le 1) ≫
      edgeConfiguration h = elementHom ((A.map overEdge).app (op ⦋0⦌) (longBox w)) :=
  faceBox_edgeConfiguration h pairLong_le _ long_mem_pairLong _ (long_pairConfiguration h)

end Supplements
