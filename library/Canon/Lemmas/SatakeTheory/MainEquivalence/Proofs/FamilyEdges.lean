import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints
import Canon.Lemmas.InfinityCat.ClassesOver
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemBaseChange

/-!
# Base changes of affine families along edges

An edge between the points of two affine families over a map of algebras makes one of them a base
change of the other along this map.

* `SatakeTheory.MainEquivalence.AffineFamily.exists_point_over`
* `SatakeTheory.MainEquivalence.AffineFamily.isBaseChange_of_edge`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence.AffineFamily

variable {k : Type u} [Field k] [CharZero k] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {Y : Prestack k}

/-- If the point of a family is isomorphic to another point over the same algebra, then the latter
is the point of the family, up to a change of the strongly initial point of the base. -/
theorem exists_point_over (F : AffineFamily Y R) {z : Y.points _⦋0⦌}
    (hz : Y.proj.app _ z = DerivedGeometry.discreteVertex (CommAlgCat.of k R))
    {E : Edge ((Hom.points F.map).app _ F.point) z} (hE : IsInvertibleEdge E) :
    ∃ x : F.base.points _⦋0⦌, IsStronglyInitial x ∧
      F.base.proj.app _ x = DerivedGeometry.discreteVertex (CommAlgCat.of k R) ∧
        ∃ e : Edge z ((Hom.points F.map).app _ x),
          Y.proj.app _ e.edge = (discreteEdge (𝟙 (CommAlgCat.of k R))).edge := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base F.base
  have hp (b : F.base.points _⦋0⦌) : Y.proj.app _ ((Hom.points F.map).app _ b) =
      F.base.proj.app _ b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F.map) (op ⦋0⦌)) b
  let f := (E.map Y.proj).ofEq ((hp _).trans F.proj_point) hz
  have hf : IsInvertibleEdge f :=
    isInvertibleEdge_of_edge_eq (f := E.map Y.proj) rfl (hE.map Y.proj)
  obtain ⟨x, l, hx, hxR, hl⟩ := F.base.property.exists_isStronglyInitial_of_invertible
    F.isStronglyInitial_point F.proj_point f hf.nonempty_invStruct
  have hid : edgeClass (discreteEdge (𝟙 (CommAlgCat.of k R))) = 𝟙 _ :=
    (congrArg edgeClass (Edge.ext (e' := Edge.id _) (discreteEdge_id_edge (k := k) _))).trans
      (Truncated.HomotopyCategory.homMk_id _)
  refine ⟨x, hx, hxR, exists_edge_of_classOver_comp Y.property ((hp _).trans F.proj_point) hz
    ((hp _).trans hxR) E (l.map (Hom.points F.map)) ?_⟩
  rw [classOver_edgeClass _ _ _ E f rfl, classOver_edgeClass _ _ _ (l.map (Hom.points F.map)) f
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj F.map) (op ⦋1⦌)) _).trans hl),
    hid]
  exact Category.comp_id _

/-- An edge between the points of two families over a map of algebras makes one a base change of
the other along this map. -/
theorem isBaseChange_of_edge [Algebra R R'] (F : AffineFamily Y R) (F' : AffineFamily Y R')
    {e : Edge ((Hom.points F.map).app _ F.point) ((Hom.points F'.map).app _ F'.point)}
    {f : R →ₐ[k] R'} (he : Y.proj.app _ e.edge = (discreteEdge (CommAlgCat.ofHom f)).edge)
    (h : ∀ r, ordinaryValue F'.proj_point (F'.functions (algebraMap R R' r)) =
      f (ordinaryValue F.proj_point (F.functions r))) : F.IsBaseChange F' := by
  obtain ⟨g, l, hl, hg⟩ := F.exists_baseMap F' e
  refine ⟨g, hg, fun r => ?_⟩
  have h₁ : pullFunction g (F.functions r) = F'.functions (algebraMap R R' r) :=
    (bijective_ordinaryValue F'.proj_point F'.isStronglyInitial_point).1
      ((ordinaryValue_pullFunction F.proj_point F'.proj_point g (hl.trans he) _).trans (h r).symm)
  rw [← h₁]
  exact ((conj_eqToHom_iff_heq (pullFunction g (F.functions r)) ((hoPull g).map (F.functions r))
    (hoPull_obj_unitObject g).symm (hoPull_obj_unitObject g).symm).1
      (Category.assoc _ _ _)).symm

end SatakeTheory.MainEquivalence.AffineFamily
