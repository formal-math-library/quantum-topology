/-
Components of the slices of a product with the circle.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.ProdSlice
import Canon.Lemmas.Topology.BicollarSlice
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.Clopen

/-!
# Components of a slice of a product with the circle

For a space `X` and a point `u` of the circle, the slice `X × {u}` of `X × S¹` is a copy of `X`.
This file describes its connected components: the component of `(x, u)` is the product of the
component of `x` in `X` with `{u}`, it is homeomorphic to that component, and it is incompressible
in `X × S¹`.  It also describes the components of a disjoint sum of two connected spaces, and
collects facts about the surfaces used as models: charts of the torus, the sphere and the
annulus, the boundaries of the annulus and of products with the circle, and the fact that the
torus, the closed disc and the annulus are not homeomorphic to the 2-sphere, the fact that a
product with the circle is not a projective plane, the fact that a slice is two-sided, and the
first properties of a torus with a product neighbourhood.

These facts are used to test notions about possibly disconnected surfaces in 3-manifolds.
-/

open Set Topology

namespace Manifold3

namespace Slice

variable (X : Type*) [TopologicalSpace X] (u : Circle)

/-- The component of `(x, u)` in the slice `X × {u}` is the product of the component of `x` in `X`
with `{u}`. -/
theorem connectedComponentIn_univ_prod_singleton (x : X) :
    connectedComponentIn ((univ : Set X) ×ˢ ({u} : Set Circle)) (x, u) =
      connectedComponent x ×ˢ ({u} : Set Circle) := by
  have hmem : ((x, u) : X × Circle) ∈ (univ : Set X) ×ˢ ({u} : Set Circle) := ⟨mem_univ _, rfl⟩
  apply Subset.antisymm
  · rintro ⟨a, w⟩ ha
    have hS := connectedComponentIn_subset _ _ ha
    have hw : w = u := hS.2
    refine ⟨?_, hw⟩
    have hpre : IsPreconnected (Prod.fst '' connectedComponentIn
        ((univ : Set X) ×ˢ ({u} : Set Circle)) (x, u)) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    exact hpre.subset_connectedComponent ⟨(x, u), mem_connectedComponentIn hmem, rfl⟩
      ⟨(a, w), ha, rfl⟩
  · have himage : connectedComponent x ×ˢ ({u} : Set Circle) =
        (fun a : X => (a, u)) '' connectedComponent x := by
      ext ⟨a, w⟩
      constructor
      · rintro ⟨ha, hw⟩
        have hw' : w = u := hw
        exact ⟨a, ha, by rw [hw']⟩
      · rintro ⟨b, hb, hbw⟩
        have h1 : b = a := congrArg Prod.fst hbw
        have h2 : u = w := congrArg Prod.snd hbw
        exact ⟨h1 ▸ hb, h2.symm⟩
    rw [himage]
    refine (isPreconnected_connectedComponent.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨x, mem_connectedComponent, rfl⟩ ?_
    rintro _ ⟨a, -, rfl⟩
    exact ⟨mem_univ _, rfl⟩

/-- The product of a subset `A` of `X` with `{u}`, as a subspace of `X × S¹`, is homeomorphic
to `A`. -/
def prodSingletonHomeomorph (A : Set X) : ↥(A ×ˢ ({u} : Set Circle)) ≃ₜ ↥A where
  toFun p := ⟨p.1.1, p.2.1⟩
  invFun a := ⟨(a.1, u), ⟨a.2, rfl⟩⟩
  left_inv p := Subtype.ext (Prod.ext rfl (p.2.2 : p.1.2 = u).symm)
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- Each component of the slice `X × {u}` is incompressible in `X × S¹`: the projection onto the
slice carries a compressing disc into the slice, and its image, being connected, stays in the
component of its boundary. -/
theorem isLoopContractible_connectedComponent_prod_singleton (x : X) :
    IsLoopContractible (connectedComponent x ×ˢ ({u} : Set Circle)) := by
  intro d hd hS
  have hcont : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => ((d z).1, u) := by
    have := hd.continuous
    fun_prop
  let z₀ : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hz₀ : z₀ ∈ d ⁻¹' (connectedComponent x ×ˢ ({u} : Set Circle)) := by
    rw [hS]
    change ‖(1 : ℂ)‖ = 1
    simp
  have hconn : IsPreconnected (range fun z : Metric.closedBall (0 : ℂ) 1 => (d z).1) := by
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
    exact isPreconnected_range (by have := hd.continuous; fun_prop)
  have hsub : (range fun z : Metric.closedBall (0 : ℂ) 1 => (d z).1) ⊆ connectedComponent x := by
    have h1 : (range fun z : Metric.closedBall (0 : ℂ) 1 => (d z).1) ⊆
        connectedComponent (d z₀).1 :=
      hconn.subset_connectedComponent ⟨z₀, rfl⟩
    rwa [← connectedComponent_eq hz₀.1] at h1
  refine ⟨fun z => ((d z).1, u), hcont, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨hsub ⟨z, rfl⟩, rfl⟩
  · have hz' : z ∈ d ⁻¹' (connectedComponent x ×ˢ ({u} : Set Circle)) := by
      rw [hS]
      exact hz
    exact Prod.ext rfl (hz'.2 : (d z).2 = u).symm

/-- A component of the slice `X × {u}` satisfies the loop condition in `X × S¹` when every
contractible simple closed curve of that component of `X` bounds a disc, as on a surface. -/
theorem isLoopIncompressible_connectedComponent_prod_singleton (x : X)
    (hX : ∀ C : Set (connectedComponent x), Surface.IsContractibleCurve C →
      Surface.BoundsDisk C) :
    IsLoopIncompressible (connectedComponent x ×ˢ ({u} : Set Circle)) :=
  (isLoopContractible_connectedComponent_prod_singleton X u x).isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph (prodSingletonHomeomorph X u (connectedComponent x)) hX

end Slice

section Sum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In the disjoint sum of a connected space `X` and a space `Y`, the component of a point of `X`
is the copy of `X`. -/
theorem connectedComponent_inl [ConnectedSpace X] (a : X) :
    connectedComponent (Sum.inl a : X ⊕ Y) = range Sum.inl := by
  apply Subset.antisymm
  · have h := isConnected_connectedComponent (x := (Sum.inl a : X ⊕ Y))
    rcases Sum.isConnected_iff.1 h with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · rw [ht]
      exact image_subset_range _ _
    · have hmem : (Sum.inl a : X ⊕ Y) ∈ connectedComponent (Sum.inl a : X ⊕ Y) :=
        mem_connectedComponent
      rw [ht] at hmem
      obtain ⟨b, -, hb⟩ := hmem
      exact absurd hb (by simp)
  · exact (isPreconnected_range continuous_inl).subset_connectedComponent ⟨a, rfl⟩

/-- In the disjoint sum of a space `X` and a connected space `Y`, the component of a point of `Y`
is the copy of `Y`. -/
theorem connectedComponent_inr [ConnectedSpace Y] (b : Y) :
    connectedComponent (Sum.inr b : X ⊕ Y) = range Sum.inr := by
  apply Subset.antisymm
  · have h := isConnected_connectedComponent (x := (Sum.inr b : X ⊕ Y))
    rcases Sum.isConnected_iff.1 h with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · have hmem : (Sum.inr b : X ⊕ Y) ∈ connectedComponent (Sum.inr b : X ⊕ Y) :=
        mem_connectedComponent
      rw [ht] at hmem
      obtain ⟨a, -, ha⟩ := hmem
      exact absurd ha (by simp)
    · rw [ht]
      exact image_subset_range _ _
  · exact (isPreconnected_range continuous_inr).subset_connectedComponent ⟨b, rfl⟩

/-- The copy of `X` in a disjoint sum `X ⊕ Y` is homeomorphic to `X`. -/
noncomputable def rangeInlHomeomorph : ↥(range (Sum.inl : X → X ⊕ Y)) ≃ₜ X :=
  (IsEmbedding.inl.toHomeomorph).symm

/-- The copy of `Y` in a disjoint sum `X ⊕ Y` is homeomorphic to `Y`. -/
noncomputable def rangeInrHomeomorph : ↥(range (Sum.inr : Y → X ⊕ Y)) ≃ₜ Y :=
  (IsEmbedding.inr.toHomeomorph).symm

end Sum

section NotSphere

/-- A product with the circle is not simply connected: a homotopy of paths in the product
projects to a homotopy of paths in the circle. -/
theorem not_simplyConnectedSpace_prod_circle (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ SimplyConnectedSpace (X × Circle) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine Circle.not_simplyConnectedSpace (simply_connected_iff_paths_homotopic'.2 ⟨?_, ?_⟩)
  · exact (Prod.snd_surjective (α := X) (β := Circle)).pathConnectedSpace continuous_snd
  · intro x y p₁ p₂
    have hincl : Continuous fun a : Circle => ((x₀, a) : X × Circle) := by fun_prop
    have hq := SimplyConnectedSpace.paths_homotopic (p₁.map hincl) (p₂.map hincl)
    have hr := hq.map (⟨Prod.snd, continuous_snd⟩ : C(X × Circle, Circle))
    have e₁ : (p₁.map hincl).map (continuous_snd (X := X) (Y := Circle)) = p₁ := by
      ext t; rfl
    have e₂ : (p₂.map hincl).map (continuous_snd (X := X) (Y := Circle)) = p₂ := by
      ext t; rfl
    exact e₁ ▸ e₂ ▸ hr

/-- A space that is not simply connected is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_homeomorph_sphere {S : Type*} [TopologicalSpace S]
    (h : ¬ SimplyConnectedSpace S) :
    ¬ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  exact h e.toHomotopyEquiv.simplyConnectedSpace

/-- A space homeomorphic to the torus is not homeomorphic to the 2-sphere: the torus is not
simply connected. -/
theorem not_nonempty_torus_homeomorph_sphere {A : Type*} [TopologicalSpace A]
    (e : A ≃ₜ Circle × Circle) :
    ¬ Nonempty (A ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  apply not_nonempty_homeomorph_sphere
  intro hA
  exact not_simplyConnectedSpace_prod_circle Circle e.symm.toHomotopyEquiv.simplyConnectedSpace

end NotSphere

section Charts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every point of the torus `S¹ × S¹` has a chart into the plane. -/
theorem exists_chart_torus_plane (y : Circle × Circle) :
    ∃ ψ : OpenPartialHomeomorph (Circle × Circle) (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source :=
  ⟨((chartAt (EuclideanSpace ℝ (Fin 1)) y.1).prod (chartAt (EuclideanSpace ℝ (Fin 1)) y.2)).trans
    (TopManifold.euclideanAppend 1 1).toOpenPartialHomeomorph, by simp⟩

/-- Every point of the 2-sphere has a chart into the plane. -/
theorem exists_chart_sphere_plane (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ψ : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source :=
  ⟨chartAt (EuclideanSpace ℝ (Fin 2)) y, mem_chart_source _ y⟩

/-- A disjoint sum of two spaces with charts into the plane has charts into the plane. -/
theorem exists_chart_sum
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    (z : X ⊕ Y) :
    ∃ ψ : OpenPartialHomeomorph (X ⊕ Y) (EuclideanSpace ℝ (Fin 2)), z ∈ ψ.source := by
  rcases z with x | y
  · obtain ⟨ψ, hψ⟩ := hX x
    obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_chart_of_isOpenEmbedding
      (IsOpenEmbedding.inl (X := X) (Y := Y)) (S := univ) (T := univ) ψ hψ
      (by simp [ψ.image_source_eq_target])
    exact ⟨Φ, hΦ⟩
  · obtain ⟨ψ, hψ⟩ := hY y
    obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_chart_of_isOpenEmbedding
      (IsOpenEmbedding.inr (X := X) (Y := Y)) (S := univ) (T := univ) ψ hψ
      (by simp [ψ.image_source_eq_target])
    exact ⟨Φ, hΦ⟩

/-- For a surface `X` without boundary, the slice `X × {u}` is a proper 2-dimensional submanifold
of `X × S¹`. -/
theorem isProperSubmanifold_slice
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source)
    (u : Circle) :
    TopManifold.IsProperSubmanifold 3 2 ((univ : Set X) ×ˢ ({u} : Set Circle)) :=
  TopManifold.isProperSubmanifold_prod_singleton (k := 2) (m := 1) hX
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) u, mem_chart_source _ u⟩

end Charts

section Boundary

variable {X : Type*} [TopologicalSpace X]

/-- For a surface `X` without boundary, the 3-manifold `X × S¹` has empty boundary. -/
theorem boundary_prod_circle_eq_empty
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source) :
    TopManifold.boundary 3 (X × Circle) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1) (hX p.1) (TopManifold.exists_chart_circle p.2)

/-- A surface with a boundary point is not homeomorphic to the 2-sphere, which has none. -/
theorem not_nonempty_homeomorph_sphere_of_mem_boundary {a : X}
    (ha : a ∈ TopManifold.boundary 2 X) :
    ¬ Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  have h := mem_image_of_mem e ha
  rw [TopManifold.image_boundary e,
    TopManifold.boundary_eq_empty_of_forall_exists_chart exists_chart_sphere_plane] at h
  exact h

/-- A space homeomorphic to the closed disc is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_closedBall_homeomorph_sphere (e : X ≃ₜ Metric.closedBall (0 : ℂ) 1) :
    ¬ Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      TopManifold.boundary 2 (Metric.closedBall (0 : ℂ) 1) := by
    rw [TopManifold.boundary_complexClosedBall]
    change ‖(1 : ℂ)‖ = 1
    simp
  rw [← TopManifold.image_boundary e] at h1
  obtain ⟨a, ha, -⟩ := h1
  exact not_nonempty_homeomorph_sphere_of_mem_boundary ha

/-- Every point of the annulus `S¹ × [0, 1]` has a chart into the closed half-plane. -/
theorem exists_chart_annulus_halfPlane (y : Circle × unitInterval) :
    ∃ ψ : OpenPartialHomeomorph (Circle × unitInterval) (EuclideanHalfSpace 2), y ∈ ψ.source :=
  ⟨((Homeomorph.prodComm Circle unitInterval).toOpenPartialHomeomorph.trans
      ((chartAt (EuclideanHalfSpace 1) y.2).prod (chartAt (EuclideanSpace ℝ (Fin 1)) y.1))).trans
    (TopManifold.halfSpaceAppend 1 1).toOpenPartialHomeomorph,
    by simpa using mem_chart_source (EuclideanHalfSpace 1) y.2⟩

/-- The boundary of the annulus `S¹ × [0, 1]` consists of the two circles over the ends of
`[0, 1]`. -/
theorem boundary_annulus :
    TopManifold.boundary 2 (Circle × unitInterval) =
      {y : Circle × unitInterval | y.2 = 0 ∨ y.2 = 1} := by
  ext ⟨a, t⟩
  have h := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (x := a) (y := t)
    (TopManifold.exists_chart_circle a) ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩
  change (a, t) ∈ TopManifold.boundary 2 (Circle × unitInterval) ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  rfl

/-- The boundary of `(S¹ × [0, 1]) × S¹` consists of the two tori over the ends of `[0, 1]`. -/
theorem boundary_annulus_prod_circle :
    TopManifold.boundary 3 ((Circle × unitInterval) × Circle) =
      {p : (Circle × unitInterval) × Circle | p.1.2 = 0 ∨ p.1.2 = 1} := by
  ext ⟨y, w⟩
  have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := y) (x := w)
    (exists_chart_annulus_halfPlane y) (TopManifold.exists_chart_circle w)
  change (y, w) ∈ TopManifold.boundary 3 ((Circle × unitInterval) × Circle) ↔ _ at h
  rw [h, boundary_annulus]
  rfl

/-- A space homeomorphic to the annulus `S¹ × [0, 1]` is not homeomorphic to the 2-sphere. -/
theorem not_nonempty_annulus_homeomorph_sphere (e : X ≃ₜ Circle × unitInterval) :
    ¬ Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have h1 : ((1 : Circle), (0 : unitInterval)) ∈
      TopManifold.boundary 2 (Circle × unitInterval) := by
    rw [boundary_annulus]
    exact Or.inl rfl
  rw [← TopManifold.image_boundary e] at h1
  obtain ⟨a, ha, -⟩ := h1
  exact not_nonempty_homeomorph_sphere_of_mem_boundary ha

/-- The unit circle of the closed unit disc is connected. -/
theorem isPreconnected_unitCircle_closedBall :
    IsPreconnected {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  have hrange : {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} =
      range fun u : Circle => (⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
        Metric.closedBall (0 : ℂ) 1) := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hz⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact Circle.norm_coe u
  rw [hrange]
  exact isPreconnected_range (Continuous.subtype_mk (by fun_prop) _)

end Boundary

section TwoSided

variable {X : Type*} [TopologicalSpace X]

/-- The slice `X × {u}` of `X × S¹` is two-sided when the boundary of `X × S¹` is the part
`B₀ × S¹` over a subset `B₀` of `X`. -/
theorem Slice.isTwoSided_univ_prod_singleton {B₀ : Set X}
    (hB : TopManifold.boundary 3 (X × Circle) = {p : X × Circle | p.1 ∈ B₀}) (u : Circle) :
    IsTwoSided ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  have h : (univ : Set X) ×ˢ ({u} : Set Circle) = {p : X × Circle | p.2 = u} := by
    ext p
    simp
  rw [h]
  exact (isTwoSidedRel_slice_circle X B₀ u).isTwoSided hB

/-- The slice `X × {u}` of `X × S¹` is two-sided when `X × S¹` has no boundary points. -/
theorem Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty
    (hB : TopManifold.boundary 3 (X × Circle) = ∅) (u : Circle) :
    IsTwoSided ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  refine Slice.isTwoSided_univ_prod_singleton (B₀ := ∅) ?_ u
  rw [hB]
  ext p
  simp

end TwoSided

section ProjectivePlane

/-- A space homeomorphic to the product of a nonempty space with the circle is not a projective
plane: it is not a quotient of the 2-sphere whose fibres are the pairs of antipodal points. -/
theorem not_exists_antipodal_quotient_of_homeomorph_prod_circle {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] [Nonempty Y] (e : A ≃ₜ Y × Circle) :
    ¬ ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → A, IsQuotientMap q ∧
      ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine not_exists_antipodal_quotient_of_not_log (F := fun a => ((e a).2 : ℂ)) ?_
    (fun a => Circle.coe_ne_zero _)
    (not_exists_log_of_circle (c := fun z => e.symm (y₀, z)) ?_ fun z => ?_)
  · exact continuous_subtype_val.comp (continuous_snd.comp e.continuous)
  · exact e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  · rw [e.apply_symm_apply]

end ProjectivePlane

section Collar

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A torus that is the middle level of a product neighbourhood `T² × ℝ` in a Hausdorff space is
a proper submanifold of dimension `2`, is two-sided, is connected, and is homeomorphic to the
torus. -/
theorem collaredTorus {c : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c) :
    TopManifold.IsProperSubmanifold 3 2 (c '' {p | p.2 = 0}) ∧ IsTwoSided (c '' {p | p.2 = 0}) ∧
      IsConnected (c '' {p | p.2 = 0}) ∧
      Nonempty (↥(c '' {p | p.2 = 0}) ≃ₜ Circle × Circle) := by
  have hr : c '' {p | p.2 = 0} = range fun x : Circle × Circle => c (x, 0) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.2 = 0 := hp
      exact ⟨p.1, by rw [← hp']⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
  rw [hr]
  have he : IsEmbedding fun x : Circle × Circle => c (x, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    { atlas := univ
      chartAt := fun y => (exists_chart_torus_plane y).choose
      mem_chart_source := fun y => (exists_chart_torus_plane y).choose_spec
      chart_mem_atlas := fun _ => mem_univ _ }
  exact ⟨TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc
      (isCompact_range he.continuous).isClosed,
    isTwoSided_of_isOpenEmbedding_real_of_disjoint hc (TorusBoundary.disjoint_range_boundary hc),
    isConnected_range he.continuous, ⟨he.toHomeomorph.symm⟩⟩

end Collar

end Manifold3
