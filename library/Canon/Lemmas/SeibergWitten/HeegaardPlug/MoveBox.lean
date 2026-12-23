/-
Heegaard plugs in other boxes.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereBox

/-!
# Plugs in other boxes

Any two boxes in a three-sphere correspond under a diffeomorphism. So a Heegaard plug that replaces
one of them replaces any other one, with the same lines, time and one-form.

## Main results

* `SeibergWitten.HeegaardPlug.Plug.exists_move`: a diffeomorphism that respects boxes moves plugs.
* `SeibergWitten.HeegaardPlug.Plug.exists_box`
-/

open Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β β' : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- Any two boxes in a three-sphere correspond under a diffeomorphism. -/
theorem exists_diffeomorph_box
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source)
    (hβ' : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β') (hβs' : cylinder 1 0 3 ⊆ β'.source) :
    ∃ G : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X, ∀ᶠ q in 𝓝ˢ (cylinder 1 0 3), G (β' q) = β q := by
  obtain ⟨G, hG⟩ := exists_diffeomorph_sphere hX hβ hβs
  obtain ⟨G', hG'⟩ := exists_diffeomorph_sphere hX hβ' hβs'
  refine ⟨G'.trans G.symm, ?_⟩
  filter_upwards [hG, hG'] with q h h'
  exact G.symm_apply_eq.2 (Subtype.ext (h'.trans h.symm))

/-- If a diffeomorphism takes one box to another one, it moves the plug. -/
theorem Plug.exists_move {X' : Type*} [TopologicalSpace X']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X'] {β' : OpenPartialHomeomorph (ℂ × ℝ) X'}
    {G : X' ≃ₘ⟮𝓡 3, 𝓡 3⟯ X} (hG : ∀ᶠ q in 𝓝ˢ (cylinder 1 0 3), G (β' q) = β q)
    (P : Plug o ι a b c μ β) : ∃ P' : Plug o ι a b c μ β',
      P'.outer = G.toHomeomorph.transOpenPartialHomeomorph P.outer ∧ P'.strip = P.strip ∧
        P'.lower = P.lower ∧ P'.upper = P.upper ∧ P'.time = P.time ∧ P'.form = P.form ∧
          core β' P'.outer = core β P.outer := by
  have h1 (q) (hq : q ∈ cylinder 1 0 3) : G (β' q) = β q := hG.self_of_nhdsSet q hq
  have h2 {r s t : ℝ} (hr : r ≤ 1) (hs : 0 ≤ s) (ht : t ≤ 3) :
      G ⁻¹' (β '' cylinder r s t)ᶜ = (β' '' cylinder r s t)ᶜ := by
    have h3 : cylinder r s t ⊆ cylinder 1 0 3 :=
      prod_mono (closedBall_subset_closedBall hr) (Icc_subset_Icc hs ht)
    rw [preimage_compl]
    refine congrArg compl (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨q, hq, hqx⟩
      exact ⟨q, hq, G.injective ((h1 q (h3 hq)).trans hqx)⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (h1 q (h3 hq)).symm⟩
  have h3 : core β' (G.toHomeomorph.transOpenPartialHomeomorph P.outer) = core β P.outer := by
    refine congrArg compl ((image_comp P.outer G _).trans (congrArg (P.outer '' ·) ?_))
    rw [← h2 le_rfl le_rfl le_rfl]
    exact image_preimage_eq _ G.surjective
  exact ⟨{
    outer := G.toHomeomorph.transOpenPartialHomeomorph P.outer
    strip := P.strip
    lower := P.lower
    upper := P.upper
    time := P.time
    form := P.form
    isSmoothChart_outer := ⟨P.isSmoothChart_outer.contMDiffOn.comp G.contMDiff.contMDiffOn
      fun x hx => hx, G.symm.contMDiff.comp_contMDiffOn P.isSmoothChart_outer.contMDiffOn_symm⟩
    outer_source := (congrArg (G ⁻¹' ·) P.outer_source).trans
      (h2 (by norm_num) (by norm_num) (by norm_num))
    isSmoothChart_strip := P.isSmoothChart_strip
    strip_source := P.strip_source
    strip_target := h3 ▸ P.strip_target
    mem_strip := h3 ▸ P.mem_strip
    strip_apply := P.strip_apply
    strip_outer w hw hw' t ht := by
      refine (P.strip_outer w hw hw' t ht).trans (congrArg P.outer (h1 _ ⟨?_, ?_⟩).symm)
      · rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_le_one_of_one_le₀ hw.le
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    contMDiff_time := P.contMDiff_time
    time_strip := P.time_strip
    time_outer p hp := (congrArg (P.time ∘ P.outer) (h1 p hp.1)).trans (P.time_outer p hp)
    isSmoothForm := P.isSmoothForm
    extDeriv_strip := P.extDeriv_strip
    form_outer p hp v := by
      have h4 : P.outer ∘ G ∘ β' =ᶠ[𝓝 p] P.outer ∘ β :=
        (hG.filter_mono (nhds_le_nhdsSet hp.1)).mono fun q hq => congrArg P.outer hq
      exact (congrArg₂ (fun (x : M) (v : EuclideanSpace ℝ (Fin 3)) => P.form x fun _ => v)
        h4.eq_of_nhds (congrArg (fun A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
          h4.mfderiv_eq)).trans (P.form_outer p hp v)
    isSmoothChart_lower := P.isSmoothChart_lower
    lower_source := P.lower_source
    lower_target := h3 ▸ P.lower_target
    time_lower := P.time_lower
    form_lower := P.form_lower
    tendsto_lower := P.tendsto_lower
    isSmoothChart_upper := P.isSmoothChart_upper
    upper_source := P.upper_source
    upper_target := h3 ▸ P.upper_target
    time_upper := P.time_upper
    form_upper := P.form_upper
    tendsto_upper := P.tendsto_upper
    pos := h3 ▸ P.pos }, rfl, rfl, rfl, rfl, rfl, rfl, h3⟩

/-- A plug for one box of a three-sphere is one for any other box. -/
theorem Plug.exists_box
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source)
    (hβ' : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β') (hβs' : cylinder 1 0 3 ⊆ β'.source)
    (P : Plug o ι a b c μ β) : ∃ P' : Plug o ι a b c μ β', P'.strip = P.strip ∧
      P'.lower = P.lower ∧ P'.upper = P.upper ∧ P'.time = P.time ∧ P'.form = P.form ∧
        core β' P'.outer = core β P.outer := by
  obtain ⟨G, hG⟩ := exists_diffeomorph_box hX hβ hβs hβ' hβs'
  obtain ⟨P', -, h⟩ := P.exists_move hG
  exact ⟨P', h⟩

end SeibergWitten.HeegaardPlug
