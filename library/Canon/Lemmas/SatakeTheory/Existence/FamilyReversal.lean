import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.SatakeTheory.Existence.OrderReversal

/-!
# Turning orders round in the homotopy category of a family

An involution of a family over the operators that turns the orders of all operations round, and
fixes the simplices over chains without orders, acts on the arrows of the homotopy category of the
family.

## Main definitions and results

* `SatakeTheory.familyReversal`: the involution of the homotopy category.
* `SatakeTheory.familyReversal_map`: its value on the class of an edge.
-/

universe w

open CategoryTheory Simplicial Opposite SSet InfinityCat LanglandsStatement FactorisationOperad
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {X : SSet.{w}} {q : X ⟶ nerve FactorisationOperad.{w}} {r : X ⟶ X}
  (hr : r ≫ q = q ≫ nerveMap reverseOrders) (hinv : r ≫ r = 𝟙 X)
  (hfix : ∀ {d : SimplexCategoryᵒᵖ} (x : X.obj d),
    (nerveMap reverseOrders).app d (q.app d x) = q.app d x → r.app d x = x)

include hfix in
/-- The vertices are fixed. -/
theorem app_vertex_eq (x : X _⦋0⦌) : r.app _ x = x :=
  hfix x (ComposableArrows.ext₀ rfl)

/-- The image of an edge. -/
def reverseEdge {x y : X _⦋0⦌} (e : Edge x y) : Edge x y :=
  Edge.mk (r.app _ e.edge) ((e.map r).src_eq.trans (app_vertex_eq hfix x))
    ((e.map r).tgt_eq.trans (app_vertex_eq hfix y))

theorem reverseEdge_id (x : X _⦋0⦌) : reverseEdge hfix (Edge.id x) = Edge.id x :=
  Edge.ext ((r.naturality_apply (SimplexCategory.σ 0).op x).trans
    (congrArg (X.map _) (app_vertex_eq hfix x)))

/-- The image of a triangle. -/
def reverseCompStruct {x y z : X _⦋0⦌} {e : Edge x y} {e' : Edge y z} {e'' : Edge x z}
    (h : Edge.CompStruct e e' e'') :
    Edge.CompStruct (reverseEdge hfix e) (reverseEdge hfix e') (reverseEdge hfix e'') :=
  Edge.CompStruct.mk (r.app _ h.simplex) (h.map r).d₂ (h.map r).d₀ (h.map r).d₁

/-- The functor of the homotopy category. -/
def reverseFunctor :
    ((truncation 2).obj X).HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory :=
  HomotopyCategory.lift (fun v => .mk v)
    (fun e => HomotopyCategory.homMk (reverseEdge hfix (Edge.ofTruncated e)).toTruncated)
    (fun v => (congrArg (fun e : Edge v v => HomotopyCategory.homMk e.toTruncated)
      (reverseEdge_id hfix v)).trans (HomotopyCategory.homMk_id v))
    (fun h => HomotopyCategory.homMk_comp_homMk
      (reverseCompStruct hfix (Edge.CompStruct.ofTruncated h)).toTruncated)

theorem reverseFunctor_map {x y : X _⦋0⦌} (e : Edge x y) :
    (reverseFunctor hfix).map (HomotopyCategory.homMk e.toTruncated) =
      HomotopyCategory.homMk (reverseEdge hfix e).toTruncated := by
  unfold reverseFunctor
  exact Category.id_comp _

/-- The edge of an operation with its orders turned round. -/
theorem mk₁_comp_reverseOrders {Y Z : FactorisationOperad.{w}} (f : Y ⟶ Z) :
    ComposableArrows.mk₁ f ⋙ reverseOrders = ComposableArrows.mk₁ (reverseHom f) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Quasicategory X]

/-- **The involution of the homotopy category.** -/
def familyReversal : OrderReversal (indexFunctor q) where
  map φ := (reverseFunctor hfix).map φ
  map_comp φ ψ := (reverseFunctor hfix).map_comp φ ψ
  map_map {x y} φ := by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (x := x.as.as) (y := y.as.as) φ
    refine (congrArg (reverseFunctor hfix).map (reverseFunctor_map hfix e)).trans
      ((reverseFunctor_map hfix _).trans (congrArg (fun e : Edge x.as.as y.as.as =>
        HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hinv _) e.edge
  map_index {x y} φ := by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (x := x.as.as) (y := y.as.as) φ
    refine (congrArg (indexFunctor q).map (reverseFunctor_map hfix e)).trans
      ((indexFunctor_map q _).trans (Eq.trans ?_ (congrArg reverseHom (indexFunctor_map q e)).symm))
    refine Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective ?_)
    refine (mk₁_arrowBelow q _).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app hr _)
      e.edge).trans (Eq.trans ?_ (mk₁_comp_reverseOrders (arrowBelow q e))))
    exact congrArg ((nerveMap reverseOrders).app _) (mk₁_arrowBelow q e).symm
  map_eq {x y} φ h := by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (x := x.as.as) (y := y.as.as) φ
    refine (reverseFunctor_map hfix e).trans (congrArg (fun e : Edge x.as.as y.as.as =>
        HomotopyCategory.homMk e.toTruncated) (Edge.ext (hfix _ ?_)))
    have h' : reverseHom (arrowBelow q e) = arrowBelow q e :=
      (congrArg reverseHom (indexFunctor_map q e)).symm.trans (h.trans (indexFunctor_map q e))
    refine (congrArg ((nerveMap reverseOrders).app _) (mk₁_arrowBelow q e).symm).trans
      ((mk₁_comp_reverseOrders (arrowBelow q e)).trans (Eq.trans ?_ (mk₁_arrowBelow q e)))
    exact congrArg ComposableArrows.mk₁ h'

/-- The image of the class of an edge is the class of its image. -/
theorem familyReversal_map {x y : X _⦋0⦌} (e e' : Edge x y) (h : r.app _ e.edge = e'.edge) :
    (familyReversal hr hinv hfix).map (HomotopyCategory.homMk e.toTruncated) =
      HomotopyCategory.homMk e'.toTruncated :=
  (reverseFunctor_map hfix e).trans
    (congrArg (fun e : Edge x y => HomotopyCategory.homMk e.toTruncated) (Edge.ext h))

end SatakeTheory

end
