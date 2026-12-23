/-
Equivalences between finite families of locally presentable linear categories.
-/
import Canon.Lemmas.PrOperad.CellMap.Cells
import Canon.InfinityCat.Equivalence

/-!
# Equivalences of families

A morphism of families is an equivalence when it has an inverse up to isomorphism.

* `PrOp.Fam.IsEquiv.desc`, `PrOp.Fam.IsEquiv.cell_ext`: an isomorphism of morphisms out of the
  target of an equivalence is the same as one of their composites with the equivalence.
* `PrOp.Fam.IsEquiv.isInvertibleEdge`: the edge of an equivalence is invertible.
-/

universe w

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace PrTensor.PrOp.Fam

open FactorizationHomology.Bridge FactorizationHomology.Bridge.CellMap

variable {k : Type w} [CommRing k] {X Y Z W : PrOp.Fam.{w} k}

/-- Composition with a morphism of families on the left. -/
def precomp (L : X ⟶ Y) (Z : PrOp.Fam.{w} k) : (Y ⟶ Z) ⥤ (X ⟶ Z) where
  obj f := L ≫ f
  map c := whiskerLeft L c
  map_id f := hcomp_id L f
  map_comp {f g h} a b := cell_ext fun x => by
    rw [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerLeft, cellApp_whiskerLeft]
    exact cellApp_comp a b _

/-- A morphism of families with an inverse up to isomorphism. -/
def IsEquiv (L : X ⟶ Y) : Prop :=
  ∃ M : Y ⟶ X, Nonempty (L ≫ M ⟶ 𝟙 X) ∧ Nonempty (M ≫ L ⟶ 𝟙 Y)

theorem isEquiv_id (X : PrOp.Fam.{w} k) : IsEquiv (𝟙 X) :=
  ⟨𝟙 X, ⟨𝟙 _⟩, ⟨𝟙 _⟩⟩

/-- Composition with a morphism and with an inverse of it. -/
def precompCompIso {L : X ⟶ Y} {M : Y ⟶ X} (c : M ≫ L ⟶ 𝟙 Y) (Z : PrOp.Fam.{w} k) :
    precomp L Z ⋙ precomp M Z ≅ 𝟭 (Y ⟶ Z) :=
  NatIso.ofComponents (fun f => (Groupoid.isoEquivHom ((M ≫ L) ≫ f) f).symm (whiskerRight c f))
    fun {f g} a => cell_ext fun x => by
      have h₁ : cellApp (whiskerLeft M (whiskerLeft L a)) x =
          cellApp a ((Hom.functor (M ≫ L)).obj x) :=
        (cellApp_whiskerLeft M (whiskerLeft L a) x).trans (cellApp_whiskerLeft L a _)
      refine (cellApp_comp (whiskerLeft M (whiskerLeft L a)) (whiskerRight c g) x).trans
        (((congrArg₂ (· ≫ ·) h₁ (cellApp_whiskerRight c g x)).trans
          (cellApp_naturality a (cellApp c x)).symm).trans
          ((congrArg (· ≫ cellApp a x) (cellApp_whiskerRight c f x).symm).trans
            (cellApp_comp (whiskerRight c f) a x).symm))

theorem IsEquiv.isEquivalence_precomp {L : X ⟶ Y} (h : IsEquiv L) (Z : PrOp.Fam.{w} k) :
    (precomp L Z).IsEquivalence :=
  let ⟨_, ⟨a⟩, ⟨b⟩⟩ := h
  (CategoryTheory.Equivalence.mk (precomp L Z) (precomp _ Z) (precompCompIso b Z).symm
    (precompCompIso a Z)).isEquivalence_functor

/-- Isomorphisms of morphisms out of the target of an equivalence are equal when their values
at the objects that come from the source are. -/
theorem IsEquiv.cell_ext {L : X ⟶ Y} (h : IsEquiv L) {f g : Y ⟶ Z} {a b : f ⟶ g}
    (hab : ∀ x, cellApp a ((Hom.functor L).obj x) = cellApp b ((Hom.functor L).obj x)) : a = b :=
  have := h.isEquivalence_precomp Z
  (precomp L Z).map_injective (PrOp.Fam.cell_ext fun x => (cellApp_whiskerLeft L a x).trans
    ((hab x).trans (cellApp_whiskerLeft L b x).symm))

/-- The isomorphism with given composite with an equivalence on the left. -/
def IsEquiv.desc {L : X ⟶ Y} (h : IsEquiv L) {f g : Y ⟶ Z} (c : L ≫ f ⟶ L ≫ g) : f ⟶ g :=
  have := h.isEquivalence_precomp Z
  (precomp L Z).preimage c

theorem IsEquiv.cellApp_desc {L : X ⟶ Y} (h : IsEquiv L) {f g : Y ⟶ Z} (c : L ≫ f ⟶ L ≫ g)
    (x : X.total) : cellApp (h.desc c) ((Hom.functor L).obj x) = cellApp c x :=
  have := h.isEquivalence_precomp Z
  (cellApp_whiskerLeft L (h.desc c) x).symm.trans
    (congrArg (cellApp · x) ((precomp L Z).map_preimage c))

/-- The edge of a morphism with an inverse up to isomorphism is invertible. -/
theorem IsEquiv.isInvertibleEdge {L : X ⟶ Y} (h : IsEquiv L) :
    IsInvertibleEdge (SSet.Edge.mk (PrOp.edge L) (PrOp.δ_one_edge L) (PrOp.δ_zero_edge L)) := by
  obtain ⟨M, ⟨a⟩, ⟨b⟩⟩ := h
  refine ⟨SSet.Edge.mk (PrOp.edge M) (PrOp.δ_one_edge M) (PrOp.δ_zero_edge M),
    SSet.Edge.mk (PrOp.edge M) (PrOp.δ_one_edge M) (PrOp.δ_zero_edge M),
    ⟨SSet.Edge.CompStruct.mk (PrOp.triangle L M (Groupoid.inv a)) (PrOp.δ_two_triangle _ _ _)
      (PrOp.δ_zero_triangle _ _ _) ((PrOp.δ_one_triangle _ _ _).trans ?_)⟩,
    ⟨SSet.Edge.CompStruct.mk (PrOp.triangle M L (Groupoid.inv b)) (PrOp.δ_two_triangle _ _ _)
      (PrOp.δ_zero_triangle _ _ _) ((PrOp.δ_one_triangle _ _ _).trans ?_)⟩⟩
  · exact (PrOp.σ_zero_vertex X).symm
  · exact (PrOp.σ_zero_vertex Y).symm

end PrTensor.PrOp.Fam

end
