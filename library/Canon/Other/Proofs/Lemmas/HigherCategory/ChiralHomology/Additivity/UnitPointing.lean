import Canon.Other.Proofs.HigherCategory.Quasicategory.PointedObjects
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeSpaceHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReflection
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointCocone

/-!
# Pointing a symmetric monoidal quasicategory by a unit

A vertex of the value at a finite pointed set without points gives compatible vertices of all
values, the units. The images of the objects under them along maps with no point in the range are
initial among the objects under them.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isEquivalenceEdge_of_proj`
* `Canon.SymmetricMonoidalQuasicategory.isInitialVertex_map_zeroHom`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

universe u

namespace Canon

/-- The map of finite pointed sets collapsing everything. -/
def SegalGamma.zeroHom (X Y : SegalGamma) : X ⟶ Y := ⟨fun _ ↦ none⟩

theorem SegalGamma.zeroHom_comp (X : SegalGamma) {Y Z : SegalGamma} (f : Y ⟶ Z) :
    zeroHom X Y ≫ f = zeroHom X Z := rfl

namespace SymmetricMonoidalQuasicategory

variable (S : SymmetricMonoidalQuasicategory.{u})

/-- An edge is an equivalence when its images at all points are. -/
theorem isEquivalenceEdge_of_proj (X : SegalGamma) (w : (S.diagram.obj X) _⦋1⦌)
    (h : ∀ β : Fin X.card, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((S.diagram.map (SegalGamma.proj X.card β)).app _ w))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w) := by
  have := S.isQuasicategory X
  refine (S.segal X.card).isEquivalenceEdge_of_app _ (SSet.isEquivalenceEdge_pi _ fun β ↦ ?_)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (h β)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Pi.lift_π (fun β : Fin X.card ↦ S.diagram.map (SegalGamma.proj X.card β)) β) _) w).symm

variable (O : SegalGamma) (e : (S.diagram.obj O) _⦋0⦌)

/-- The images of a vertex along the collapsing maps, as points of the diagram. -/
noncomputable def pointing : (Functor.const SegalGamma).obj Δ[0] ⟶ S.diagram where
  app X := SSet.yonedaEquiv.symm ((S.diagram.map (SegalGamma.zeroHom O X)).app _ e)
  naturality X Y f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine congrArg SSet.yonedaEquiv.symm ?_
    rw [← SegalGamma.zeroHom_comp O f]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _) e

/-- The objects under the units, over finite pointed sets. -/
noncomputable abbrev pointed : SegalGamma ⥤ SSet.{u} :=
  SSet.pointedDiagram S.diagram (S.pointing O e)

variable {O e}

/-- Collapsing everything gives initial objects under the unit. -/
theorem isInitialVertex_map_zeroHom (hO : O.card = 0) {X : SegalGamma} (Y : SegalGamma)
    (x : ((S.pointed O e).obj X) _⦋0⦌) :
    SSet.IsInitialVertex_o (((S.pointed O e).map (SegalGamma.zeroHom X Y)).app _ x) := by
  have := S.isQuasicategory Y
  let x₀ : ((S.pointed O e).obj O) _⦋0⦌ :=
    ((S.pointed O e).map (SegalGamma.zeroHom X O)).app _ x
  let g := S.diagram.map (SegalGamma.zeroHom O Y)
  obtain ⟨H, hH⟩ := SSet.coconeSpace_o.exists_ofHomotopy_eq (d := (S.pointing O e).app O) x₀
  have hg : (S.pointing O e).app O ≫ g = (S.pointing O e).app Y :=
    ((S.pointing O e).naturality (SegalGamma.zeroHom O Y)).symm.trans (Category.id_comp _)
  let H' : SSet.Homotopy ((S.pointing O e).app Y)
      (SSet.const (g.app _ (x₀ : SSet.CoconeSimplex _ _).apex)) :=
    SSet.Homotopy.ofCylinder (H.h ≫ g) (by rw [← Category.assoc, H.h₀, hg])
      (by rw [← Category.assoc, H.h₁, SSet.const_comp])
  have e' : ((S.pointed O e).map (SegalGamma.zeroHom X Y)).app _ x =
      SSet.coconeSpace_o.ofHomotopy H' := by
    rw [← SegalGamma.zeroHom_comp X (SegalGamma.zeroHom O Y)]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((S.pointed O e).map_comp _ _) _) x).trans ?_
    show ((S.pointed O e).map (SegalGamma.zeroHom O Y)).app _ x₀ = _
    refine SSet.CoconeSimplex.ext rfl ?_
    show (x₀ : SSet.CoconeSimplex _ _).hom ≫ g = fst _ _ ▷ Δ[1] ≫ H.h ≫ g
    exact (congrArg (fun s : SSet.CoconeSimplex _ _ ↦ s.hom ≫ g) hH).symm.trans
      (Category.assoc _ _ _)
  rw [e']
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine SSet.isColimitCocone_ofHomotopy_of_isTerminal SSet.stdSimplex.isTerminalObj₀ H' pt ?_
  have hw := SSet.isEquivalenceEdge_mk'_app
    (S.isEquivalenceEdge_of_proj O (H.track pt).edge fun β ↦ (hO ▸ β : Fin 0).elim0) g
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' (g.app _ (H.track pt).edge)) ?_ hw
  rfl

end SymmetricMonoidalQuasicategory

end Canon
