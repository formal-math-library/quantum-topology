/-
An isotopy of balanced diagrams read on one closed surface.
-/
import Canon.Lemmas.Surface.CapOff.Isotopy
import Canon.Lemmas.Surface.CapOff.Transported
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.Isotopy.Proofs.SmoothIsotopy

/-!
# Isotopic diagrams on one closed surface

An isotopy of balanced diagrams, read on the surface of the new diagram, moves within a compact
part of it.  A capping of the new diagram around this part, carried back along the identification
of the surfaces, caps the old diagram on the same closed surface, where the two families of
circles are isotopic off the basepoint.

## Main results

* `Sutured.BalancedDiagram.IsIsotopy.exists_capping`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- **An isotopy of balanced diagrams on one closed surface.**  For every compact set of each
surface there are cappings of the two diagrams around them and an orientation preserving
diffeomorphism of the closed surfaces which respects the basepoints and the identification of the
open surfaces, and which carries each family of circles of the first to a family related to that
of the second by a smooth isotopy through disjoint circles off the basepoint. -/
theorem IsIsotopy.exists_capping [Nonempty D.Surface] (h : IsIsotopy D D') {K : Set D.Surface}
    (hK : IsCompact K) {K₁ : Set D'.Surface} (hK₁ : IsCompact K₁) :
    ∃ (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (C : D.Capping K) (C' : D'.Capping K₁)
      (f : C.Closed ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ C'.Closed),
      FloerAnalysis.IsOrientationPreservingOn e univ ∧
      (∀ x, D'.inclusion (e x) = D.inclusion x) ∧
      FloerAnalysis.IsOrientationPreservingOn f univ ∧ f C.base = C'.base ∧
      (∀ z ∈ C.map.source, e z ∈ C'.map.source ∧ f (C.map z) = C'.map (e z)) ∧
      FloerAnalysis.IsSmoothCircleIsotopy {C'.base} (fun i => f ∘ C.lower i) C'.lower ∧
      FloerAnalysis.IsSmoothCircleIsotopy {C'.base} (fun j => f ∘ C.upper j) C'.upper := by
  obtain ⟨e, hor, he, hl, hu⟩ := h.exists_smoothCircleIsotopy
  have : Nonempty D'.Surface := ⟨e (Classical.arbitrary _)⟩
  obtain ⟨L₁, hL₁, hlL, -, hL₁i⟩ :=
    Surface.CapOff.exists_isCompact_isSmoothCircleIsotopy_comp.{0} hl
  obtain ⟨L₂, hL₂, huL, -, hL₂i⟩ :=
    Surface.CapOff.exists_isCompact_isSmoothCircleIsotopy_comp.{0} hu
  have hK' : IsCompact (K₁ ∪ (e '' K ∪ (L₁ ∪ L₂))) :=
    hK₁.union ((hK.image e.continuous).union (hL₁.union hL₂))
  obtain ⟨⟨Y', map', hcap', base', hbase'⟩⟩ := D'.exists_capping hK'
  obtain ⟨Y, _, _, _, _, _, φ, ι, hdet, hι, hmap, hbase⟩ :=
    Surface.CapOff.exists_transported hcap'
      (hK'.union ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
        (D'.isCompact_iUnion_range D'.isCurveFamily_upper))) e.symm
      fun s => FloerAnalysis.BP.det_mfderiv_symm_pos e (fun x => hor x (mem_univ x)) s
  have hback : ∀ x, e x ∈ K₁ ∪ (e '' K ∪ (L₁ ∪ L₂)) → x ∈ ι.source := fun x hx => by
    simpa using hι.subset_source (mem_image_of_mem e.symm (Or.inl hx))
  let C : D.Capping K :=
    { Closed := Y
      map := ι
      isCapOff :=
        { subset_source := by
            rintro x (hx | hx | hx)
            · exact hback x (Or.inr (Or.inl (mem_image_of_mem e hx)))
            all_goals obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
            · exact hback _ (Or.inr (Or.inr (Or.inl (hlL i ⟨u, rfl⟩))))
            · exact hback _ (Or.inr (Or.inr (Or.inr (huL i ⟨u, rfl⟩))))
          isCompact_closure := hι.isCompact_closure
          mdifferentiableOn := hι.mdifferentiableOn
          mdifferentiableOn_symm := hι.mdifferentiableOn_symm
          isConnected_compl := hι.isConnected_compl
          interior_compl_nonempty := hι.interior_compl_nonempty }
      base := φ base'
      base_notMem := hbase _ hbase' }
  let C' : D'.Capping K₁ :=
    { Closed := Y'
      map := map'
      isCapOff :=
        { subset_source := fun x hx => hcap'.subset_source (hx.imp Or.inl id)
          isCompact_closure := hcap'.isCompact_closure
          mdifferentiableOn := hcap'.mdifferentiableOn
          mdifferentiableOn_symm := hcap'.mdifferentiableOn_symm
          isConnected_compl := hcap'.isConnected_compl
          interior_compl_nonempty := hcap'.interior_compl_nonempty }
      base := base'
      base_notMem := hbase' }
  have hcompat : ∀ z ∈ C.map.source, e z ∈ C'.map.source ∧ φ.symm (C.map z) = C'.map (e z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hmap (e z) (by rwa [e.symm_apply_apply])
    refine ⟨h1, ?_⟩
    rw [e.symm_apply_apply] at h2
    show φ.symm (ι z) = map' (e z)
    rw [h2, φ.symm_apply_apply]
  have hsub : L₁ ∪ L₂ ⊆ map'.source := fun x hx =>
    hcap'.subset_source (Or.inl (Or.inr (Or.inr hx)))
  refine ⟨e, C, C', φ.symm, hor, he,
    fun p _ => FloerAnalysis.BP.det_mfderiv_symm_pos φ hdet p, φ.symm_apply_apply _, hcompat, ?_, ?_⟩
  · have hrw : (fun i => φ.symm ∘ C.lower i) = fun i => map' ∘ (e ∘ D.lower i) :=
      funext fun i => funext fun u => (hcompat _ (C.lower_mem_source i ⟨u, rfl⟩)).2
    rw [hrw]
    exact hL₁i hcap' (subset_union_left.trans hsub) _ hbase'
  · have hrw : (fun j => φ.symm ∘ C.upper j) = fun j => map' ∘ (e ∘ D.upper j) :=
      funext fun j => funext fun u => (hcompat _ (C.upper_mem_source j ⟨u, rfl⟩)).2
    rw [hrw]
    exact hL₂i hcap' (subset_union_right.trans hsub) _ hbase'

end Sutured.BalancedDiagram
