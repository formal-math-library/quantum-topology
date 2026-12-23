/-
Values of invariants on two colourings with one image along a fully faithful recolouring.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Forward.NaturalMap
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.BaseMaps
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.Rescale
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.General

/-!
# Transport along fully faithful recolourings

When a recolouring is full and faithful, two colourings of one shape with one image along it
differ by isomorphisms at the ribbons that carry one colour of each coupon to the other, so an
invariant takes one value on the two graphs. For the projection of compared colours to the source
this says that an invariant of compared colours only depends on the projected graph.

## Main results

* `StandardForms.SkeinBaseChange.eq_of_mapArrow_eq`: two colourings with one image have one value.
* `StandardForms.SkeinBaseChange.eq_of_mapGraph_fst_eq`: invariants of compared colours only
  depend on the projected graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u v' u' w

noncomputable section

namespace StandardForms.SkeinBaseChange

section Colourings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The maps at a base of a coupon along equalities of colours are equalities. -/
theorem baseMap_eqToHom {Γ : RibbonGraphB} {A B : Fin Γ.ribbons → C} (h : A = B)
    (c : Fin Γ.coupons) (top : Bool) :
    baseMap Γ (fun r => eqToHom (congrFun h r)) (fun r => eqToHom (congrFun h r).symm) c top =
      eqToHom (congrArg (Γ.baseColour · c top) h) := by
  subst h
  exact baseMap_id Γ c top

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {G : C ⥤ V} [G.Braided] [G.Full] [G.Faithful] {θV : 𝟭 V ≅ 𝟭 V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {W : Type*} [AddCommGroup W] [Module k W] {f : InManifold C o → W}
  {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- **Two colourings with one image along a fully faithful recolouring have one value**: the
preimages of the equalities of the carried colours of the ribbons carry one to the other. -/
theorem eq_of_mapArrow_eq (hG : LatticeConjectures.Skein.IsRecolouring G θ θV)
    (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f) (hψ : IsSpaceChart o ψ N)
    {S : Shape C} (hS : S.IsLoose) (hN : shapePoints S ⊆ N) (K : S.graph.Colouring C)
    (hribbon : ∀ r, G.obj (S.colouring.ribbon r) = G.obj (K.ribbon r))
    (hcoupon : ∀ c, G.mapArrow.obj (Arrow.mk (S.colouring.coupon c)) =
      G.mapArrow.obj (Arrow.mk (K.coupon c)))
    {T T' : InManifold C o} (hT : T.figure = Figure.image I ψ (shapeFigure S))
    (hT' : T'.figure = Figure.image I ψ
      (shapeFigure (Shape.mk S.graph K S.strand S.framing S.plaque))) :
    f T = f T' := by
  let u := fun r => G.preimage (eqToHom (hribbon r))
  let v := fun r => G.preimage (eqToHom (hribbon r).symm)
  have hu : (fun r => G.map (u r)) = fun r => eqToHom (hribbon r) :=
    funext fun r => G.map_preimage _
  have hv : (fun r => G.map (v r)) = fun r => eqToHom (hribbon r).symm :=
    funext fun r => G.map_preimage _
  have key := prod_smul_eq_recolour hθ hf hψ hS hN K u v (fun _ => 1)
    (fun r => G.map_injective (by simp [u, v]))
    (fun r => G.map_injective (by simp [u, v]))
    (fun r x y hxy => by simpa using hxy) (fun _ => 1) (fun c => ?_) hT hT'
  · simpa using key
  rw [one_smul]
  refine G.map_injective ?_
  have h : (fun r => G.obj (S.colouring.ribbon r)) = fun r => G.obj (K.ribbon r) := funext hribbon
  have hlow : G.map (baseMap S.graph v u c false) ≍
      𝟙 (G.obj (S.graph.baseColour S.colouring.ribbon c false)) := by
    refine HEq.trans ((conj_eqToHom_iff_heq' _ _ _ _).1 (baseMap_map hG v u c false)).symm ?_
    rw [hu, hv, baseMap_eqToHom h.symm]
    exact (eqToHom_heq_id_cod _ _ _).trans (id_heq (hG.obj_baseColour _ _ _ _).symm)
  have htop : G.map (baseMap S.graph u v c true) ≍
      𝟙 (G.obj (S.graph.baseColour S.colouring.ribbon c true)) := by
    refine HEq.trans ((conj_eqToHom_iff_heq' _ _ _ _).1 (baseMap_map hG u v c true)).symm ?_
    rw [hu, hv, baseMap_eqToHom h]
    exact (eqToHom_heq_id_dom _ _ _).trans (id_heq (hG.obj_baseColour _ _ _ _).symm)
  have hbase : ∀ top, G.obj (S.graph.baseColour K.ribbon c top) =
      G.obj (S.graph.baseColour S.colouring.ribbon c top) := fun top => by
    rw [hG.obj_baseColour, hG.obj_baseColour]
    exact congrArg (S.graph.baseColour · c top) h.symm
  have hmid : G.map (S.colouring.coupon c) ≍ G.map (K.coupon c) :=
    congr_arg_heq (fun a : Arrow V => a.hom) (hcoupon c)
  rw [G.map_comp, G.map_comp]
  refine eq_of_heq ((heq_comp (hbase false) rfl (hbase true) hlow
    (heq_comp rfl rfl (hbase true) HEq.rfl htop)).trans ?_)
  rw [Category.id_comp, Category.comp_id]
  exact hmid

end Colourings

section Compared

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {F : C ⥤ V} [F.Braided]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- **An invariant of compared colours only depends on the projected graph**: a graph has the
value of the lift of its projection. -/
theorem eq_of_mapGraph_fst_eq (hθ : TensorCat.IsRibbon θ) {W : Type*} [AddCommGroup W]
    [Module k W] {f : InManifold (Compared F) o → W}
    (hf : IsRegionInvariant k (Compared.twist F θ) univ f) {P P' : InManifold (Compared F) o}
    (h : mapGraph Compared.isStrictOnObjects_fst P = mapGraph Compared.isStrictOnObjects_fst P') :
    f P = f P' := by
  suffices ∀ Q, f Q = f (liftGraph F (mapGraph Compared.isStrictOnObjects_fst Q)) by
    rw [this P, this P', h]
  intro Q
  obtain rfl | ⟨D, rfl⟩ := Q.eq_void_or_exists_graph_eq
  · refine congrArg f (InManifold.ext_figure ?_)
    set T := mapGraph Compared.isStrictOnObjects_fst (InManifold.void o : InManifold (Compared F) o)
    have h0 : (InManifold.void o : InManifold (Compared F) o).figure = (∅, ∅) :=
      figure_eq_empty_of_carrier_eq_empty rfl
    have h1 : mapFigure (Compared.fst F) (liftGraph F T).figure = (∅, ∅) := by
      rw [mapFigure_fst_liftGraph, figure_mapGraph, h0]
      exact Prod.ext (image_empty _) (image_empty _)
    rw [h0]
    exact (Prod.ext (image_eq_empty.1 (congrArg Prod.fst h1))
      (image_eq_empty.1 (congrArg Prod.snd h1))).symm
  have : (Compared.fst F).Full := ⟨fun g => ⟨InducedCategory.homMk g, rfl⟩⟩
  have : (Compared.fst F).Faithful := ⟨fun h => InducedCategory.hom_ext h⟩
  have hψ := isSpaceChart_drawing D
  have hT : (mapGraph Compared.isStrictOnObjects_fst D.graph).figure = Figure.image I D.chart
      (shapeFigure (mapShape Compared.isStrictOnObjects_fst D.diagram.shape)) := by
    rw [figure_mapGraph, figure_graph_drawing, mapFigure_image, shapeFigure_mapShape]
  refine eq_of_mapArrow_eq (Compared.isRecolouring_fst θ) (Compared.isRibbon_twist hθ) hf hψ
    D.diagram.isLoose_shape D.support_subset_nhd
    (liftColouring F (LatticeConjectures.Skein.mapColouring Compared.isStrictOnObjects_fst
      D.diagram.shape.colouring))
    (fun _ => rfl) (fun c => ?_) (figure_graph_drawing D)
    (figure_liftGraph_of_figure_eq F hψ
      (isLoose_mapShape Compared.isStrictOnObjects_fst D.diagram.isLoose_shape)
      D.support_subset_nhd hT)
  refine
    (LatticeConjectures.Skein.mapColouring_arrow Compared.isStrictOnObjects_fst _ c).symm.trans ?_
  exact (arrow_mk_eq_of_heq (left_baseColour_lift F _ _ c false)
    (left_baseColour_lift F _ _ c true) ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))).symm

end Compared

end StandardForms.SkeinBaseChange

end
