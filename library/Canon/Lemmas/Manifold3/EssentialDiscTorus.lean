/-
Essential discs of a space whose boundary is a torus, such as the exterior of a knot.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Knot.TubeExteriorBoundary

/-!
# Essential discs when the boundary is a torus

Let the boundary of `X`, as a topological 3-manifold, be homeomorphic to the torus
`Circle × Circle`; this is the case of the exterior of a knot
(`Knot.Tube.nonempty_homeomorph_boundary_exterior_knot`).  For a disc `D` properly embedded in
`X` the following are equivalent:

* `D` is essential: its boundary bounds no disc in the boundary of `X`;
* the boundary of `D` is not null-homotopic in the boundary of `X`
  (`Manifold3.isEssentialDisc_iff_not_isContractibleCurve_of_homeomorph_torus`);
* the class in `ℤ²` of the boundary of `D`, read on the torus, is not zero
  (`Manifold3.isEssentialDisc_iff_loopClass_ne_zero_of_homeomorph_torus`);
* removing the boundary of `D` from the boundary of `X` leaves a connected set
  (`Manifold3.isEssentialDisc_iff_isConnected_diff_of_homeomorph_torus`).
-/

open Topology Set
open scoped Manifold

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The boundary of the exterior of a knot in a Hausdorff 3-manifold without boundary, as a
topological `3`-manifold, is homeomorphic to the torus `S¹ × S¹`. -/
theorem nonempty_homeomorph_boundary_exterior_knot [T2Space M] {K : Link (𝓡 3) M 1}
    (T : Tube K) : Nonempty (TopManifold.boundary 3 T.exterior ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus 0
  have hmem : ∀ x : TopManifold.boundary 3 T.exterior,
      ((x : T.exterior) : M) ∈ T.boundaryTorus 0 := fun x =>
    (Set.ext_iff.1 T.boundary_exterior_knot x.1).1 x.2
  let φ : TopManifold.boundary 3 T.exterior ≃ₜ T.boundaryTorus 0 :=
    { toFun := fun x => ⟨((x : T.exterior) : M), hmem x⟩
      invFun := fun y => ⟨⟨y.1, T.boundaryTorus_subset_exterior 0 y.2⟩,
        (Set.ext_iff.1 T.boundary_exterior_knot _).2 y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨φ.trans e⟩

end Knot.Tube

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- When the boundary of `X` is a torus, a disc is essential exactly when it is properly embedded
and its boundary is not a contractible curve of the boundary of `X`: a simple closed curve of the
torus bounds a disc exactly when it is null-homotopic. -/
theorem isEssentialDisc_iff_not_isContractibleCurve_of_homeomorph_torus
    (e : TopManifold.boundary 3 X ≃ₜ Circle × Circle) {D : Set X} :
    IsEssentialDisc D ↔ IsProperDisc D ∧
      ¬ Surface.IsContractibleCurve (X := TopManifold.boundary 3 X) (Subtype.val ⁻¹' D) := by
  unfold IsEssentialDisc
  rw [← Surface.isContractibleCurve_image_homeomorph e, ← Surface.boundsDisk_image_homeomorph e,
    Surface.boundsDisk_torus_iff]

/-- When the boundary of `X` is a torus, a disc is essential exactly when it is properly embedded
and the class in `ℤ²` of its boundary, for every parametrisation of the boundary read on the
torus, is not zero. -/
theorem isEssentialDisc_iff_loopClass_ne_zero_of_homeomorph_torus
    (e : TopManifold.boundary 3 X ≃ₜ Circle × Circle) {D : Set X} :
    IsEssentialDisc D ↔ IsProperDisc D ∧
      ∀ γ : C(Circle, Circle × Circle), IsEmbedding γ →
        range γ = e '' (Subtype.val ⁻¹' D) → Torus.loopClass γ ≠ 0 := by
  rw [isEssentialDisc_iff_not_isContractibleCurve_of_homeomorph_torus e]
  constructor
  · rintro ⟨hD, hC⟩
    refine ⟨hD, fun γ hγ hr h0 => hC ?_⟩
    rw [← Surface.isContractibleCurve_image_homeomorph e, ← hr]
    exact (Surface.isContractibleCurve_range_torus_iff_loopClass_eq_zero hγ).2 h0
  · rintro ⟨hD, h⟩
    refine ⟨hD, fun hC => ?_⟩
    have hC' := (Surface.isContractibleCurve_image_homeomorph e _).2 hC
    obtain ⟨γ, hγ, hr, hn⟩ := hC'
    exact h γ hγ hr (Torus.loopClass_eq_zero_iff.2 hn)

/-- When the boundary of `X` is a torus, a disc is essential exactly when it is properly embedded
and removing its boundary from the boundary of `X` leaves a connected set. -/
theorem isEssentialDisc_iff_isConnected_diff_of_homeomorph_torus
    (e : TopManifold.boundary 3 X ≃ₜ Circle × Circle) {D : Set X} :
    IsEssentialDisc D ↔ IsProperDisc D ∧ IsConnected (TopManifold.boundary 3 X \ D) := by
  have hset : TopManifold.boundary 3 X \ D =
      Subtype.val '' ((Subtype.val ⁻¹' D)ᶜ : Set (TopManifold.boundary 3 X)) := by
    ext x
    constructor
    · rintro ⟨hx, hxD⟩
      exact ⟨⟨x, hx⟩, hxD, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
  have hconn : IsConnected (TopManifold.boundary 3 X \ D) ↔
      IsConnected ((e '' (Subtype.val ⁻¹' D))ᶜ) := by
    rw [hset, ← e.image_compl]
    constructor
    · intro h
      have h' : IsConnected ((Subtype.val ⁻¹' D)ᶜ : Set (TopManifold.boundary 3 X)) :=
        ⟨h.nonempty.of_image, (IsInducing.subtypeVal.isPreconnected_image).1 h.isPreconnected⟩
      exact h'.image _ e.continuous.continuousOn
    · intro h
      have h' := h.image _ e.symm.continuous.continuousOn
      rw [← image_comp, e.symm_comp_self, image_id] at h'
      exact h'.image _ continuous_subtype_val.continuousOn
  rw [hconn, isEssentialDisc_iff_not_isContractibleCurve_of_homeomorph_torus e]
  constructor
  · rintro ⟨hD, hC⟩
    have hs : Surface.IsSimpleClosedCurve (e '' (Subtype.val ⁻¹' D)) :=
      (Surface.isSimpleClosedCurve_image_homeomorph e _).2
        (isProperDisc_iff_rel.1 hD).isSimpleClosedCurve_preimage
    refine ⟨hD, by_contra fun hn => hC ?_⟩
    exact (Surface.isContractibleCurve_image_homeomorph e _).1
      (hs.isContractibleCurve_torus_iff_not_isConnected_compl.2 hn)
  · rintro ⟨hD, hc⟩
    have hs : Surface.IsSimpleClosedCurve (e '' (Subtype.val ⁻¹' D)) :=
      (Surface.isSimpleClosedCurve_image_homeomorph e _).2
        (isProperDisc_iff_rel.1 hD).isSimpleClosedCurve_preimage
    refine ⟨hD, fun hC => ?_⟩
    exact hs.isContractibleCurve_torus_iff_not_isConnected_compl.1
      ((Surface.isContractibleCurve_image_homeomorph e _).2 hC) hc

end Manifold3
