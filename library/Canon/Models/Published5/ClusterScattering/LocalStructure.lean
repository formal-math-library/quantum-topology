import Canon.Models.Published5.ClusterScattering.DiagramFamily

open Filter Topology Cluster

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k]

/-- A wall contains the origin. -/
theorem zero_mem_support (W : Wall B k) : (0 : ι → ℝ) ∈ W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS]
  exact ⟨intPairing_zero_right _, Set.mem_iInter₂.2 fun a _ => (intPairing_zero_right a).ge⟩

/-- The affine span of a wall is the hyperplane of its normal. -/
theorem coe_affineSpan_support (W : Wall B k) :
    (affineSpan ℝ W.support : Set (ι → ℝ)) = wallHyperplane W.normal := by
  rw [← coe_wallSubspace, ← span_support, ← affineSpan_insert_zero,
    Set.insert_eq_of_mem (zero_mem_support W)]

/-- Near a point that does not lie on the relative boundary of a wall, the wall is the whole
hyperplane of its normal. -/
theorem eventually_mem_support {W : Wall B k} {x : ι → ℝ} (hx : x ∈ W.support)
    (hx' : x ∉ intrinsicFrontier ℝ W.support) :
    ∀ᶠ y in 𝓝 x, y ∈ wallHyperplane W.normal → y ∈ W.support := by
  filter_upwards [(notMem_intrinsicFrontier_iff hx).1 hx'] with y hy hyH
  exact hy ((Set.ext_iff.1 (coe_affineSpan_support W) y).2 hyH)

/-- At a point off the singular locus, all walls of a scattering diagram are parallel. -/
theorem normal_eq_of_notMem_singularLocus {𝔇 : ScatteringDiagram B k} {x : ι → ℝ}
    (hx : x ∉ 𝔇.singularLocus) {W₁ W₂ : Wall B k} (h₁ : W₁ ∈ 𝔇.walls) (h₂ : W₂ ∈ 𝔇.walls)
    (hx₁ : x ∈ W₁.support) (hx₂ : x ∈ W₂.support) : W₁.normal = W₂.normal := by
  by_contra hne
  have hf : ∀ W ∈ 𝔇.walls, x ∉ intrinsicFrontier ℝ W.support := fun W hW h =>
    hx (Or.inl (Set.mem_biUnion hW h))
  refine hx (Or.inr (Set.mem_biUnion h₁ (Set.mem_biUnion h₂ ⟨⟨hx₁, hx₂⟩, ?_⟩)))
  have hspan : Submodule.span ℝ (W₁.support ∩ W₂.support) =
      wallSubspace W₁.normal ⊓ wallSubspace W₂.normal := by
    refine le_antisymm (Submodule.span_le.2 fun y hy =>
      ⟨support_subset_wallHyperplane W₁ hy.1, support_subset_wallHyperplane W₂ hy.2⟩) fun v hv => ?_
    have hc : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝 x) := by
      have h3 : Continuous fun r : ℝ => x + r • v := by fun_prop
      have h4 := h3.tendsto 0
      rw [zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ := (((hc.eventually (eventually_mem_support hx₁ (hf W₁ h₁))).and
      (hc.eventually (eventually_mem_support hx₂ (hf W₂ h₂)))).and self_mem_nhdsWithin).exists
    have hmem : ∀ W : Wall B k, x ∈ W.support → v ∈ wallSubspace W.normal →
        x + r • v ∈ wallHyperplane W.normal := fun W hW hv =>
      (wallSubspace W.normal).add_mem (support_subset_wallHyperplane W hW)
        ((wallSubspace W.normal).smul_mem r hv)
    have h5 := Submodule.sub_mem _
      (Submodule.subset_span ⟨hr₁ (hmem W₁ hx₁ hv.1), hr₂ (hmem W₂ hx₂ hv.2)⟩ :
        x + r • v ∈ Submodule.span ℝ (W₁.support ∩ W₂.support))
      (Submodule.subset_span ⟨hx₁, hx₂⟩)
    rw [add_sub_cancel_left] at h5
    exact (Submodule.smul_mem_iff _ (ne_of_gt hr)).1 h5
  have hsurj := pairingMap_prod_surjective (wallNormal_ne_zero (wall_normal_ne_zero W₁))
    (wallNormal_ne_zero (wall_normal_ne_zero W₂))
    fun h => hne (eq_of_wallHyperplane_eq W₁.normal_primitive W₂.normal_primitive h)
  have hrank := LinearMap.finrank_range_add_finrank_ker
    ((pairingMap (wallNormal W₁.normal)).prod (pairingMap (wallNormal W₂.normal)))
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, LinearMap.ker_prod] at hrank
  rw [hspan]
  change Module.finrank ℝ (ℝ × ℝ) + Module.finrank ℝ
    (wallSubspace W₁.normal ⊓ wallSubspace W₂.normal : Submodule ℝ (ι → ℝ)) = _ at hrank
  simp at hrank
  omega

end Published5.Scattering
