import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.FurtherTheory.ClassifyingArrows.PathComponents
import Canon.Lemmas.FurtherTheory.InfinityCat.EdgeValueClasses
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The homotopy category of an infinity-category, in its classifying diagram

The simplices of a simplicial set read as points of a Segal space give a functor from its homotopy
category to that of the Segal space.  For the classifying diagram of an infinity-category this is an
equivalence.

## Main definitions and results

* `Supplements.pointsFunctor`: the functor.
* `Supplements.isEquivalence_pointsFunctor_constantPoints`: the equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat
open AdditionalLemmas.SegalCompletion (constantFamily constantFamily_mem_core)
open AdditionalLemmas.InfinityTwo (homValue_ext homValue_pre)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace Supplements

variable {C C' : SSet.{u}} {Z Z' : SimplicialObject SSet.{u}}

/-- The source of an edge read as a point of a simplicial space. -/
theorem edgeSource_edge (u : C ⟶ Z.flip.obj (op ⦋0⦌)) {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    edgeSource Z (u.app (op ⦋1⦌) e.edge) = u.app (op ⦋0⦌) x := by
  have h := NatTrans.naturality_apply u (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge
  refine h.symm.trans (congrArg _ ?_)
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide]
  exact e.src_eq

/-- The target of an edge read as a point of a simplicial space. -/
theorem edgeTarget_edge (u : C ⟶ Z.flip.obj (op ⦋0⦌)) {x y : C _⦋0⦌} (e : SSet.Edge x y) :
    edgeTarget Z (u.app (op ⦋1⦌) e.edge) = u.app (op ⦋0⦌) y := by
  have h := NatTrans.naturality_apply u (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge
  refine h.symm.trans (congrArg _ ?_)
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide]
  exact e.tgt_eq

/-- The class of an edge read as a point of a Segal space. -/
def pointsHom (hZ : IsSegalSpace Z) (u : C ⟶ Z.flip.obj (op ⦋0⦌)) {x y : C _⦋0⦌}
    (e : SSet.Edge x y) :
    (⟨u.app (op ⦋0⦌) x⟩ : HoPoint hZ) ⟶ ⟨u.app (op ⦋0⦌) y⟩ :=
  SSet.π₀.mk (mapSpace.point Z (u.app (op ⦋1⦌) e.edge) (edgeSource_edge u e) (edgeTarget_edge u e))

/-- The class of an edge is that of its point. -/
theorem arrow_pointsHom (hZ : IsSegalSpace Z) (u : C ⟶ Z.flip.obj (op ⦋0⦌)) {x y : C _⦋0⦌}
    (e : SSet.Edge x y) :
    HoPoint.arrow (pointsHom hZ u e) = HoArrow.ofEdge (u.app (op ⦋1⦌) e.edge) :=
  HoArrow.mk_point_eq_ofEdge _ _ _

/-- The class of a long edge is the composite of those of the short ones. -/
theorem pointsHom_comp (hZ : IsSegalSpace Z) (u : C ⟶ Z.flip.obj (op ⦋0⦌)) {x y z : C _⦋0⦌}
    {e : SSet.Edge x y} {e' : SSet.Edge y z} {e'' : SSet.Edge x z} (h : e.CompStruct e' e'') :
    pointsHom hZ u e ≫ pointsHom hZ u e' = pointsHom hZ u e'' := by
  have H := HoArrow.isComposite_of_triangle (X := Z) (u.app (op ⦋2⦌) h.simplex)
  have hδ (i : Fin 3) : (Z.δ i).app (op ⦋0⦌) (u.app (op ⦋2⦌) h.simplex) =
      u.app (op ⦋1⦌) (C.δ i h.simplex) :=
    (NatTrans.naturality_apply u (SimplexCategory.δ i).op h.simplex).symm
  rw [hδ, hδ, hδ, h.d₀, h.d₁, h.d₂] at H
  rwa [← HoPoint.isComposite_arrow_iff, arrow_pointsHom, arrow_pointsHom, arrow_pointsHom]

/-- The functor of homotopy categories given by simplices read as points of a Segal space. -/
def pointsFunctor (hZ : IsSegalSpace Z) (u : C ⟶ Z.flip.obj (op ⦋0⦌)) :
    SSet.hoFunctor.obj C ⥤ HoPoint hZ :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj C)
    (fun x => ⟨u.app (op ⦋0⦌) x⟩) (fun e => pointsHom hZ u (.ofTruncated e))
    (fun x => HoPoint.arrow_injective ((arrow_pointsHom hZ u (SSet.Edge.id x)).trans
      ((congrArg HoArrow.ofEdge (NatTrans.naturality_apply u (SimplexCategory.σ 0).op x)).trans
        (HoArrow.id_eq_ofEdge _).symm)))
    (fun h => pointsHom_comp hZ u (.ofTruncated h))

/-- The image of the class of an edge. -/
theorem pointsFunctor_map (hZ : IsSegalSpace Z) (u : C ⟶ Z.flip.obj (op ⦋0⦌)) {x y : C _⦋0⦌}
    (e : SSet.Edge x y) : (pointsFunctor hZ u).map (homMk e.toTruncated) = pointsHom hZ u e :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj C) _ _ _
    (fun {_ _ _ e e' e''} h => pointsHom_comp hZ u (e := .ofTruncated e) (e' := .ofTruncated e')
      (e'' := .ofTruncated e'') h) e.toTruncated

/-- Morphisms with the same arrow are equal up to the identifications of their ends. -/
theorem eq_eqToHom_of_arrow_eq {hZ : IsSegalSpace Z} {a b a' b' : HoPoint hZ} (ha : a = a')
    (hb : b = b') {s : a ⟶ b} {t : a' ⟶ b'} (h : HoPoint.arrow s = HoPoint.arrow t) :
    s = eqToHom ha ≫ t ≫ eqToHom hb.symm := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, HoPoint.arrow_injective h]

/-- The functor is natural in both simplicial objects. -/
theorem hoFunctor_map_comp_pointsFunctor {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}
    {u : C ⟶ Z.flip.obj (op ⦋0⦌)} {u' : C' ⟶ Z'.flip.obj (op ⦋0⦌)} (φ : C ⟶ C') (ψ : Z ⟶ Z')
    (h : ∀ k x, u'.app k (φ.app k x) = (ψ.app k).app (op ⦋0⦌) (u.app k x)) :
    (SSet.hoFunctor.map φ).toFunctor ⋙ pointsFunctor hZ' u' =
      pointsFunctor hZ u ⋙ HoPoint.map ψ := by
  have h₀ (x : C _⦋0⦌) : ((SSet.hoFunctor.map φ).toFunctor ⋙ pointsFunctor hZ' u').obj
      (SSet.hoObj x) = (pointsFunctor hZ u ⋙ HoPoint.map ψ).obj (SSet.hoObj x) :=
    congrArg HoPoint.mk (h _ x)
  refine SSet.Truncated.HomotopyCategory.functor_ext h₀ fun x y e =>
    eq_eqToHom_of_arrow_eq (h₀ x) (h₀ y) ?_
  refine (congrArg HoPoint.arrow (pointsFunctor_map hZ' u' ((SSet.Edge.ofTruncated e).map φ))).trans
    ((arrow_pointsHom _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t => (HoPoint.arrow t).map ψ)
    (pointsFunctor_map hZ u (SSet.Edge.ofTruncated e))).symm
  refine Eq.trans ?_ (congrArg (HoArrow.map ψ) (arrow_pointsHom hZ u (.ofTruncated e))).symm
  exact (congrArg HoArrow.ofEdge (h _ _)).trans (HoArrow.map_ofEdge ψ _).symm

/-- The simplices of a simplicial set, as points of its classifying diagram. -/
def constantPoints (C : SSet.{u}) : C ⟶ (classifyingDiagram C).flip.obj (op ⦋0⦌) where
  app _ := ↾fun x => ⟨constantFamily x (op ⦋0⦌), constantFamily_mem_core x _⟩
  naturality _ _ h := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (homValue_ext fun _ f y =>
    (C.map_comp_apply h (SSet.stdSimplex.objEquiv y).op x).symm.trans
      (homValue_pre (SSet.stdSimplex.map h.unop) (constantFamily x (op ⦋0⦌)) f y).symm)

/-- These points are natural. -/
theorem constantPoints_naturality (φ : C ⟶ C') (k : SimplexCategoryᵒᵖ) (x : C.obj k) :
    (constantPoints C').app k (φ.app k x) =
      ((classifyingDiagramMap φ).app k).app (op ⦋0⦌) ((constantPoints C).app k x) :=
  Subtype.ext (homValue_ext fun _ _ y =>
    (NatTrans.naturality_apply φ (SSet.stdSimplex.objEquiv y).op x).symm)

/-- The point of a simplex is that of its map. -/
theorem constantPoints_eq_homVertexEquiv (k : ℕ) (x : C _⦋k⦌) :
    ((constantPoints C).app (op ⦋k⦌) x).1 = homVertexEquiv _ C (SSet.yonedaEquiv.symm x) :=
  rfl

/-- Every point of the classifying diagram is given by a simplex. -/
theorem constantPoints_yonedaEquiv (k : ℕ) (z : ((classifyingDiagram C) _⦋k⦌) _⦋0⦌) :
    (constantPoints C).app (op ⦋k⦌) (SSet.yonedaEquiv ((homVertexEquiv _ C).symm z.1)) = z :=
  Subtype.ext ((constantPoints_eq_homVertexEquiv _ _).trans (by
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]))

/-- A simplex is the value of its point. -/
theorem yonedaEquiv_constantPoints (k : ℕ) (x : C _⦋k⦌) :
    x = SSet.yonedaEquiv ((homVertexEquiv _ C).symm ((constantPoints C).app (op ⦋k⦌) x).1) := by
  rw [constantPoints_eq_homVertexEquiv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- For an infinity-category the functor to the homotopy category of the classifying diagram is an
equivalence. -/
theorem isEquivalence_pointsFunctor_constantPoints [SSet.Quasicategory C]
    (hC : IsSegalSpace (classifyingDiagram C)) :
    (pointsFunctor hC (constantPoints C)).IsEquivalence where
  faithful := by
    refine ⟨fun {X Y f g} h => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := C) f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq (E := C) g
    exact classifyingSegalSpace.homMk_eq_of_π₀_mk_point_eq _ _ _ _
      ((pointsFunctor_map hC _ e).symm.trans (h.trans (pointsFunctor_map hC _ e')))
      (yonedaEquiv_constantPoints 1 _) (yonedaEquiv_constantPoints 1 _)
  full := by
    refine ⟨fun {X Y} c => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨l, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨g, hs, ht, hg⟩ := FurtherTheory.exists_point_classifying (T := C) l
    obtain ⟨z, rfl⟩ : ∃ z, (constantPoints C).app (op ⦋1⦌) z = g :=
      ⟨_, constantPoints_yonedaEquiv 1 g⟩
    have hinj : Function.Injective ((constantPoints C).app (op ⦋0⦌)) := fun a b h => by
      rw [yonedaEquiv_constantPoints 0 a, h, ← yonedaEquiv_constantPoints 0 b]
    let e : SSet.Edge x y := SSet.Edge.mk z
      (hinj ((edgeSource_edge (constantPoints C) (SSet.Edge.mk' z)).symm.trans hs))
      (hinj ((edgeTarget_edge (constantPoints C) (SSet.Edge.mk' z)).symm.trans ht))
    exact ⟨homMk e.toTruncated, (pointsFunctor_map hC _ e).trans hg.symm⟩
  essSurj := ⟨fun z => ⟨SSet.hoObj (SSet.yonedaEquiv ((homVertexEquiv _ C).symm z.point.1)),
    ⟨eqToIso (congrArg HoPoint.mk (constantPoints_yonedaEquiv 0 z.point))⟩⟩⟩

end Supplements

end
