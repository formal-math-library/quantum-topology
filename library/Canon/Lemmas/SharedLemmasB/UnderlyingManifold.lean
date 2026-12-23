/-
The oriented topological manifold of an oriented smooth manifold.
-/
import Canon.Lemmas.SharedLemmasB.LocalOrientation
import Canon.Lemmas.TopManifold.PreservesOnOpen
import Canon.Manifold.OrientedManifold

/-!
# Oriented smooth manifolds are oriented topological manifolds

An oriented smooth manifold of dimension `n ≠ 0` without boundary has an underlying oriented
topological manifold: the same space, oriented at every point by the class of the small simplices
with positive frames.  Every orientation of the space in local homology comes from exactly one
orientation of the tangent bundle, and an orientation preserving diffeomorphism is an orientation
preserving homeomorphism.

## Main results

* `SharedLemmasB.UnderlyingManifold.topOrientation`: the orientation in local homology.
* `SharedLemmasB.UnderlyingManifold.bijective_topOrientation`: no orientation is lost or added.
* `SharedLemmasB.UnderlyingManifold.preservesOn_topOrientation_iff`: diffeomorphisms.
* `SharedLemmasB.UnderlyingManifold.toTopological`: the oriented topological manifold.
-/

open AlgebraicTopology Module Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.UnderlyingManifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Interior

variable (I) {X : Type} [TopologicalSpace X] [ChartedSpace H X] [BoundarylessManifold I X]

include I

/-- On a manifold without boundary every point is an interior point. -/
theorem mem_manifoldInterior (x : X) : x ∈ manifoldInterior (finrank ℝ E) X := by
  intro _
  rw [boundary_eq_empty_of_forall_exists_chart (exists_euclideanChart (I := I))]
  exact notMem_empty x

/-- The interior of a manifold without boundary is open. -/
theorem isOpen_manifoldInterior : IsOpen (manifoldInterior (finrank ℝ E) X) := by
  rw [eq_univ_of_forall (mem_manifoldInterior I)]
  exact isOpen_univ

variable [T2Space X]

/-- Generators of the local homology of a manifold without boundary that are locally consistent
are those of exactly one orientation. -/
theorem existsUnique_generators (μ : ROrientation ℤ (finrank ℝ E) X) :
    ∃! o : TopManifold.Orientation (finrank ℝ E) X, ∀ x,
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x _).hom
        (o.toFun x).val = (μ.toFun x.1).val := by
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior (finrank ℝ E) X) → X) :=
    (isOpen_manifoldInterior I).isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  obtain ⟨ν, hν⟩ := ROrientation.exists_map_eq Subtype.val hemb μ
  refine ⟨⟨fun x => ν.toFun x, fun x => ?_⟩, hν, fun o ho => ?_⟩
  · obtain ⟨e₀, he₀⟩ := exists_euclideanChart (I := I) x.1
    have : Nonempty ↥(manifoldInterior (finrank ℝ E) X) := ⟨x⟩
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ
      ((hemb.toOpenPartialHomeomorph Subtype.val).trans e₀) (x := x) ⟨mem_univ x, he₀⟩
    obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
      ν.isLocallyConsistent (fun y => (ν.toFun y).span_eq_top) e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩
  · have h : o.toFun = fun x => ν.toFun x := funext fun x => by
      have h := (homologyAlong.bijective_map ℤ Subtype.val hemb x _).1 ((ho x).trans (hν x).symm)
      revert h
      cases o.toFun x
      cases ν.toFun x
      rintro rfl
      rfl
    cases o
    subst h
    rfl

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E H') [ChartedSpace H' Y] [BoundarylessManifold I' Y]

include I'

/-- Between manifolds without boundary a homeomorphism preserves orientation on the whole manifold
exactly when it carries the generators at every point to those at the image. -/
theorem preservesOn_univ_iff {μ : ROrientation ℤ (finrank ℝ E) X}
    {μ' : ROrientation ℤ (finrank ℝ E) Y} {o : TopManifold.Orientation (finrank ℝ E) X}
    {o' : TopManifold.Orientation (finrank ℝ E) Y}
    (ho : ∀ x, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x
      _).hom (o.toFun x).val = (μ.toFun x.1).val)
    (ho' : ∀ y, (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective y
      _).hom (o'.toFun y).val = (μ'.toFun y.1).val) (φ : X ≃ₜ Y) :
    o.PreservesOn o' φ univ ↔ ∀ x, Export.Manifold.PreservesOrientationAt μ μ' φ x := by
  have hX : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior (finrank ℝ E) X) → X) :=
    (isOpen_manifoldInterior I).isOpenEmbedding_subtypeVal
  have hY : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior (finrank ℝ E) Y) → Y) :=
    (isOpen_manifoldInterior I').isOpenEmbedding_subtypeVal
  have he : IsOpenEmbedding ((univ : Set X).domRestrict φ) :=
    φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  -- the two windows are the same space
  let w : {x : ↥(manifoldInterior (finrank ℝ E) X) // (x : X) ∈ (univ : Set X)} →
      ↥(univ : Set X) := fun x => ⟨x.1.1, x.2⟩
  have hv : IsOpenEmbedding (Subtype.val : {x : ↥(manifoldInterior (finrank ℝ E) X) //
      (x : X) ∈ (univ : Set X)} → ↥(manifoldInterior (finrank ℝ E) X)) :=
    (isOpen_univ.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
  have hw : IsOpenEmbedding w := IsOpenEmbedding.of_comp _
    isOpen_univ.isOpenEmbedding_subtypeVal (hX.comp hv)
  let g : {x : ↥(manifoldInterior (finrank ℝ E) X) // (x : X) ∈ (univ : Set X)} →
      ↥(manifoldInterior (finrank ℝ E) Y) := fun x => ⟨φ x.1.1, mem_manifoldInterior I' _⟩
  have hg : Continuous g := (φ.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hgi : Function.Injective g := fun a b h =>
    Subtype.ext (Subtype.ext (φ.injective (congrArg Subtype.val h)))
  -- the two images of a class of the window
  have h₁ (x) (α : homologyAlong ℤ ({x} : Set {x : ↥(manifoldInterior (finrank ℝ E) X) //
      (x : X) ∈ (univ : Set X)}) (finrank ℝ E)) :
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective (w x) _).hom
          ((homologyAlong.map ℤ w hw.continuous hw.injective x _).hom α) = (μ.toFun x.1.1).val ↔
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x _).hom α =
          (o.toFun x.1).val := by
    rw [← (homologyAlong.bijective_map ℤ _ hX x.1 _).1.eq_iff, ho, homologyAlong.map_map,
      homologyAlong.map_map]
    rfl
  have h₂ (x) (α : homologyAlong ℤ ({x} : Set {x : ↥(manifoldInterior (finrank ℝ E) X) //
      (x : X) ∈ (univ : Set X)}) (finrank ℝ E)) :
      (homologyAlong.map ℤ _ he.continuous he.injective (w x) _).hom
          ((homologyAlong.map ℤ w hw.continuous hw.injective x _).hom α) =
            (μ'.toFun (φ x.1.1)).val ↔
        (homologyAlong.map ℤ g hg hgi x _).hom α = (o'.toFun (g x)).val := by
    rw [← (homologyAlong.bijective_map ℤ _ hY (g x) _).1.eq_iff, ho', homologyAlong.map_map,
      homologyAlong.map_map]
    rfl
  rw [Orientation.preservesOn_iff_of_isOpen isOpen_univ]
  constructor
  · rintro ⟨_, _, _, h⟩ x
    obtain ⟨α, hα, hα'⟩ := h ⟨⟨x, mem_manifoldInterior I x⟩, trivial⟩
    exact (Export.preservesOrientationAt_iff_matches isOpen_univ he μ μ' (mem_univ x)).2
      ⟨_, (h₁ _ α).2 hα, (h₂ _ α).2 hα'⟩
  · refine fun h => ⟨fun x _ => mem_manifoldInterior I' _, hg, hgi, fun x => ?_⟩
    obtain ⟨β, hβ, hβ'⟩ := (Export.preservesOrientationAt_iff_matches isOpen_univ he μ μ'
      (mem_univ x.1.1)).1 (h x.1.1)
    obtain ⟨α, rfl⟩ := (homologyAlong.bijective_map ℤ w hw x _).2 β
    exact ⟨α, (h₁ x α).1 hβ, (h₂ x α).1 hβ'⟩

end Interior

section Smooth

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I 1 X]
  [BoundarylessManifold I X]

/-- **The orientation in local homology** of an orientation of the tangent bundle, on a manifold of
dimension `n ≠ 0` without boundary: at every point the class of the small simplices with positive
frames. -/
def topOrientation (hn : finrank ℝ E ≠ 0) (o : Manifold.Orientation I X) :
    TopManifold.Orientation (finrank ℝ E) X :=
  (existsUnique_generators I (existsUnique_isHomologicalForm hn o).choose).choose

/-- The class at a point is that of the affine simplices of the preferred chart whose frames are
positive. -/
theorem hasSimplexClass_topOrientation (hn : finrank ℝ E ≠ 0) (o : Manifold.Orientation I X)
    (x : ↥(manifoldInterior (finrank ℝ E) X)) :
    HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := I) x.1) x.1 (o.toFun x.1)
      ((homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x _).hom
        ((topOrientation hn o).toFun x).val) := by
  have h : (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x _).hom
      ((topOrientation hn o).toFun x).val = _ :=
    (existsUnique_generators I (existsUnique_isHomologicalForm hn o).choose).choose_spec.1 x
  rw [h]
  exact (existsUnique_isHomologicalForm hn o).choose_spec.1 x.1

/-- **No orientation is lost or added.**  Every orientation in local homology is that of exactly one
orientation of the tangent bundle. -/
theorem bijective_topOrientation (hn : finrank ℝ E ≠ 0) :
    Function.Bijective (topOrientation (I := I) (X := X) hn) := by
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior (finrank ℝ E) X) → X) :=
    (isOpen_manifoldInterior I).isOpenEmbedding_subtypeVal
  have hmem : ∀ x : X, x ∈ manifoldInterior (finrank ℝ E) X := mem_manifoldInterior I
  constructor
  · intro o o' h
    have h' : o.toFun = o'.toFun := funext fun x => by
      have h₁ := hasSimplexClass_topOrientation hn o ⟨x, hmem x⟩
      rw [h] at h₁
      refine orientation_eq_of_hasSimplexClass (E := E) hn ?_ h₁
        (hasSimplexClass_topOrientation hn o' ⟨x, hmem x⟩)
      exact (span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ Subtype.val hemb ⟨x, hmem x⟩ _) _).2
          ((topOrientation hn o').toFun ⟨x, hmem x⟩).span_eq_top
    cases o
    cases o'
    cases h'
    rfl
  · intro o'
    have hc : IsLocallyConsistent ℤ (finrank ℝ E) fun x => (o'.toFun x).val := fun x => by
      obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o'.locally_consistent x
      exact ⟨e.symm '' Metric.ball (e x) r,
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
        ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB, hμB⟩
    obtain ⟨o, ho⟩ := Manifold.exists_orientation_of_isLocallyConsistent (I := I) hn
      (fun x => (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
        (⟨x, hmem x⟩ : ↥(manifoldInterior (finrank ℝ E) X)) _).hom (o'.toFun ⟨x, hmem x⟩).val)
      (fun x => (span_singleton_apply_eq_top_iff _
        (homologyAlong.bijective_map ℤ Subtype.val hemb ⟨x, hmem x⟩ _) _).2
          (o'.toFun ⟨x, hmem x⟩).span_eq_top)
      (hc.of_map_eq_of_surjective Subtype.val hemb (fun x => ⟨⟨x, hmem x⟩, rfl⟩) fun _ => rfl)
    refine ⟨o, ?_⟩
    have h : (topOrientation hn o).toFun = o'.toFun := funext fun x => by
      have h := (homologyAlong.bijective_map ℤ Subtype.val hemb x _).1
        ((hasSimplexClass_topOrientation hn o x).unique (ho x.1) isOpen_interior
          (Manifold.injOn_extChartAt_symm_interior x.1))
      revert h
      cases (topOrientation hn o).toFun x
      cases o'.toFun x
      rintro rfl
      rfl
    revert h
    cases topOrientation hn o
    cases o'
    rintro rfl
    rfl

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E H'} [ChartedSpace H' Y] [IsManifold I' 1 Y] [BoundarylessManifold I' Y]

/-- **A diffeomorphism preserves the orientations of the tangent bundles** exactly when it preserves
the orientations in local homology. -/
theorem preservesOn_topOrientation_iff (hn : finrank ℝ E ≠ 0) (o : Manifold.Orientation I X)
    (o' : Manifold.Orientation I' Y) (φ : X ≃ₘ^1⟮I, I'⟯ Y) :
    (topOrientation hn o).PreservesOn (topOrientation hn o') φ univ ↔
      ∀ x, o.PreservesAt o' φ x := by
  refine (preservesOn_univ_iff I I'
    (existsUnique_generators I (existsUnique_isHomologicalForm hn o).choose).choose_spec.1
    (existsUnique_generators I' (existsUnique_isHomologicalForm hn o').choose).choose_spec.1
    φ.toHomeomorph).trans (forall_congr' fun x => ?_)
  refine ((preservesAt_iff_preservesOrientationAt hn
    (existsUnique_isHomologicalForm hn o).choose_spec.1
    (existsUnique_isHomologicalForm hn o').choose_spec.1 (φ.contMDiff x)).trans
      (and_iff_right ?_)).symm
  exact (φ.mfderivToContinuousLinearEquiv one_ne_zero x).bijective

/-- **The oriented topological manifold** of an oriented smooth manifold of dimension `n ≠ 0`
without boundary: the same space with the orientation in local homology. -/
def toTopological (hn : finrank ℝ E ≠ 0) (M : Manifold.OrientedManifold.{0} I)
    [BoundarylessManifold I M.carrier] : TopManifold.OrientedManifold.{0} (finrank ℝ E) where
  carrier := M.carrier
  isTopologicalManifold :=
    ⟨inferInstance, inferInstance, fun x => Or.inl (exists_euclideanChart (I := I) x)⟩
  orientation := topOrientation hn M.orientation

/-- Oriented smooth manifolds that are diffeomorphic are homeomorphic as oriented topological
manifolds. -/
theorem homeomorphic_toTopological (hn : finrank ℝ E ≠ 0) {M N : Manifold.OrientedManifold.{0} I}
    [BoundarylessManifold I M.carrier] [BoundarylessManifold I N.carrier]
    (φ : M.carrier ≃ₘ^1⟮I, I⟯ N.carrier) (h : ∀ x, M.orientation.PreservesAt N.orientation φ x) :
    (toTopological hn M).Homeomorphic (toTopological hn N) :=
  ⟨φ.toHomeomorph, (preservesOn_topOrientation_iff hn M.orientation N.orientation φ).2 h⟩

end Smooth

end SharedLemmasB.UnderlyingManifold
