import Canon.Lemmas.InfinityCat.ClassesOver
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.DirectImage

/-!
# The functor of direct images

A point of a prestack has an affine over it. The direct images of the structure sheaves of these
affines are a functor on the homotopy category of points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsEdgeMap`: maps of affines given by edges of points.
* `SatakeTheory.MainEquivalence.pointImages`: the functor of direct images.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat SatakeTheory.CoarseFunctor DerivedGeometry.Prestack
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

section EdgeMaps

variable {k : Type u} [CommRing k] {Z : Prestack k} {z z' z'' : Z.points _⦋0⦌}

/-- A map between the affines under two points is given by an edge of points if it takes the
identity to the end of the edge. -/
def IsEdgeMap (t : pointSlice Z z' ⟶ pointSlice Z z) (e : Edge z z') : Prop :=
  ∃ ε : Edge (pointSlice.identityPoint Z z)
      ((Hom.points t).app _ (pointSlice.identityPoint Z z')),
    (Hom.points (pointSlice.toBase Z z)).app _ ε.edge = e.edge

/-- **Edges give maps of affines.** -/
theorem exists_isEdgeMap (e : Edge z z') : ∃ t : pointSlice Z z' ⟶ pointSlice Z z,
    t ≫ pointSlice.toBase Z z = pointSlice.toBase Z z' ∧ IsEdgeMap t e := by
  have := pointSlice.quasicategory_base Z
  have hq := pointSlice.leftFibrations_points Z z
  obtain ⟨y, ε, hy, hε⟩ := hq.exists_edge_lift (pointSlice.identityPoint Z z)
    (e.ofEq (pointSlice.toBase_identityPoint Z z).symm rfl)
  obtain ⟨t₀, ht₀, rfl⟩ := hq.exists_map_of_isStronglyInitial (Hom.points (pointSlice.toBase Z z'))
    (HomInitial.isStronglyInitial_identity z') y
    (hy.trans (pointSlice.toBase_identityPoint Z z').symm)
  refine ⟨ObjectProperty.homMk (Over.homMk t₀ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Z.proj) ht₀))), ObjectProperty.hom_ext _ (Over.OverMorphism.ext ht₀), ε, hε⟩

/-- Maps of affines over `Z` given by one edge are homotopic over `Z`. -/
theorem IsEdgeMap.exists_homotopy {t t' : pointSlice Z z' ⟶ pointSlice Z z}
    (w : t ≫ pointSlice.toBase Z z = pointSlice.toBase Z z')
    (w' : t' ≫ pointSlice.toBase Z z = pointSlice.toBase Z z') {e : Edge z z'} (h : IsEdgeMap t e)
    (h' : IsEdgeMap t' e) : ∃ H : (pointSlice Z z').points ⊗ Δ[1] ⟶ (pointSlice Z z).points,
      H ≫ Hom.points (pointSlice.toBase Z z) = fst _ _ ≫ Hom.points (pointSlice.toBase Z z') ∧
        ι₀ ≫ H = Hom.points t ∧ ι₁ ≫ H = Hom.points t' := by
  have := pointSlice.quasicategory_base Z
  have hq := pointSlice.leftFibrations_points Z z
  obtain ⟨ε, hε⟩ := h
  obtain ⟨ε', hε'⟩ := h'
  have hw {s : pointSlice Z z' ⟶ pointSlice Z z}
      (w : s ≫ pointSlice.toBase Z z = pointSlice.toBase Z z') :
      Hom.points s ≫ Hom.points (pointSlice.toBase Z z) = Hom.points (pointSlice.toBase Z z') :=
    congrArg Hom.points w
  have hi : IsStronglyInitial (pointSlice.identityPoint Z z') :=
    HomInitial.isStronglyInitial_identity z'
  obtain ⟨-, H, H₀, H₁, hH, -⟩ := hq.areNaturallyEquivalentOver_of_vertex
    (pointSlice.identityPoint Z z') (yonedaEquiv_symm_zero (pointSlice.identityPoint Z z') ▸
      hi.leftAnodyne) ((hw w).trans (hw w').symm)
    (hq.areNaturallyEquivalentOver_of_edges ε ε' (hε.trans hε'.symm))
  exact ⟨H, hH.trans (congrArg (fst _ _ ≫ ·) (hw w)), H₀, H₁⟩

theorem isEdgeMap_id (z : Z.points _⦋0⦌) : IsEdgeMap (𝟙 (pointSlice Z z)) (Edge.id z) := by
  refine ⟨Edge.id _, ?_⟩
  have h (y) (hy : (Hom.points (pointSlice.toBase Z z)).app _ (pointSlice.identityPoint Z z) = y) :
      (Hom.points (pointSlice.toBase Z z)).app _ (Edge.id (pointSlice.identityPoint Z z)).edge =
        (Edge.id y).edge := by
    subst hy
    exact congrArg Edge.edge (Edge.map_id _ (Hom.points (pointSlice.toBase Z z)))
  exact h z (pointSlice.toBase_identityPoint Z z)

/-- Composites of edges give composites of maps. -/
theorem IsEdgeMap.comp {t : pointSlice Z z' ⟶ pointSlice Z z}
    {t' : pointSlice Z z'' ⟶ pointSlice Z z'}
    (w : t ≫ pointSlice.toBase Z z = pointSlice.toBase Z z') {e : Edge z z'} {e' : Edge z' z''}
    {e'' : Edge z z''} (h : IsEdgeMap t e) (h' : IsEdgeMap t' e') (σ : Edge.CompStruct e e' e'') :
    IsEdgeMap (t' ≫ t) e'' := by
  have := pointSlice.quasicategory_base Z
  have hq := pointSlice.leftFibrations_points Z z
  obtain ⟨ε, hε⟩ := h
  obtain ⟨ε', hε'⟩ := h'
  let δ := ε'.map (Hom.points t)
  have hδ : (Hom.points (pointSlice.toBase Z z)).app _ δ.edge = e'.edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points w) (op ⦋1⦌)) ε'.edge).trans
      hε'
  have := hq.innerFibration
  exact exists_edge_comp_over (Hom.points (pointSlice.toBase Z z)) ε δ σ hε hδ

end EdgeMaps

section Functor

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {z z' z'' : Z.points _⦋0⦌}
  (D : ∀ z : Z.points _⦋0⦌, DirectImage (pointSlice.toBase Z z))

/-- The map of direct images of an edge of points. -/
def edgeRestrict (e : Edge z z') : (D z).sheaf ⟶ (D z').sheaf :=
  (D z).restrict (D z') (exists_isEdgeMap e).choose (exists_isEdgeMap e).choose_spec.1

theorem edgeRestrict_eq {e : Edge z z'} {t : pointSlice Z z' ⟶ pointSlice Z z}
    (w : t ≫ pointSlice.toBase Z z = pointSlice.toBase Z z') (h : IsEdgeMap t e) :
    edgeRestrict D e = (D z).restrict (D z') t w := by
  obtain ⟨H, hH, h₀, h₁⟩ := IsEdgeMap.exists_homotopy (exists_isEdgeMap e).choose_spec.1 w
    (exists_isEdgeMap e).choose_spec.2 h
  exact (D z).restrict_eq_of_homotopy (D z') _ w hH h₀ h₁

theorem edgeRestrict_comp {e : Edge z z'} {e' : Edge z' z''} {e'' : Edge z z''}
    (σ : Edge.CompStruct e e' e'') :
    edgeRestrict D e ≫ edgeRestrict D e' = edgeRestrict D e'' := by
  obtain ⟨t, w, h⟩ := exists_isEdgeMap e
  obtain ⟨t', w', h'⟩ := exists_isEdgeMap e'
  rw [edgeRestrict_eq D w h, edgeRestrict_eq D w' h', DirectImage.restrict_comp,
    edgeRestrict_eq D (by rw [Category.assoc, w, w']) (h.comp w h' σ)]

/-- **The functor of direct images** of the structure sheaves of the affines under points. -/
def pointImages :
    ((truncation 2).obj Z.points).HomotopyCategory ⥤ StableHomotopy (isStableCategory_qcoh Z) :=
  HomotopyCategory.lift (fun z => (D z).sheaf) (fun e => edgeRestrict D (Edge.ofTruncated e))
    (fun z => (edgeRestrict_eq D (Category.id_comp _) (isEdgeMap_id z)).trans (D z).restrict_id)
    fun σ => edgeRestrict_comp D (Edge.CompStruct.ofTruncated σ)

theorem pointImages_map (e : Edge z z') : (pointImages D).map (edgeClass e) = edgeRestrict D e :=
  HomotopyCategory.lift_map_homMk (V := (truncation 2).obj Z.points) (fun z => (D z).sheaf)
    (fun e => edgeRestrict D (Edge.ofTruncated e))
    (fun z => (edgeRestrict_eq D (Category.id_comp _) (isEdgeMap_id z)).trans (D z).restrict_id)
    (fun σ => edgeRestrict_comp D (Edge.CompStruct.ofTruncated σ)) e.toTruncated

end Functor

end SatakeTheory.MainEquivalence
