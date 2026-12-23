import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# Germs along a compact set extend along families

A smooth family of maps fixing a compact set pointwise, with injective differentials there, that
starts at the identity near the set, ends near the set at a diffeomorphism of the space.

## Main results

* `Canon.exists_diffeomorph_germ_ker`: the family keeps the kernel of a linear form, and so does
  the diffeomorphism;
* `Canon.exists_diffeomorph_germ`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map fixing a compact set with injective differentials there has a smooth inverse near it. -/
private theorem exists_inverse_near {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {f : E → E} (hf : ContDiffOn ℝ ∞ f V) (hfix : ∀ y ∈ K, f y = y)
    (hreg : ∀ y ∈ K, Injective (fderiv ℝ f y)) :
    ∃ (O : Set E) (ψ : E → E), IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ ψ O ∧ MapsTo ψ O V ∧
      (∀ x ∈ O, f (ψ x) = x) ∧ ∀ᶠ y in 𝓝ˢ K, ψ (f y) = y := by
  have hat : ∀ y ∈ V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f y := fun y hy =>
    (hf.contDiffAt (hV.mem_nhds hy)).contMDiffAt
  have hbij : ∀ y ∈ K, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y) := fun y hy => by
    rw [mfderiv_eq_fderiv]
    exact ⟨hreg y hy, LinearMap.surjective_of_injective (f := (fderiv ℝ f y).toLinearMap)
      (hreg y hy)⟩
  obtain ⟨W, hW, hKW, hinj⟩ := InjOn.exists_isOpen_superset (f := f)
    (fun a ha b hb h => by rwa [hfix a ha, hfix b hb] at h) hK
    (fun y hy => (hat y (hKV hy)).continuousAt) fun y hy =>
      exists_injOn_nhds_of_bijective_mfderiv ((hat y (hKV hy)).of_le (by simp)) (hbij y hy)
  set D := {y ∈ V | (fderiv ℝ f y).det ≠ 0} with hD
  have hDo : IsOpen D :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hV (by simp))).isOpen_inter_preimage hV isOpen_ne :)
  have hKD : K ⊆ D := fun y hy => ⟨hKV hy, fun h =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h (LinearMap.ker_eq_bot.2 (hreg y hy))⟩
  set U := W ∩ D
  have hUo : IsOpen U := hW.inter hDo
  have hbij' : ∀ y ∈ U, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y) := fun y hy => by
    rw [mfderiv_eq_fderiv]
    have h := LinearMap.ker_eq_bot.1 (not_not.1 fun h =>
      hy.2.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
    exact ⟨h, LinearMap.surjective_of_injective (f := (fderiv ℝ f y).toLinearMap) h⟩
  have hfU : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f U := fun y hy => (hat y hy.2.1).contMDiffWithinAt
  have hi : InjOn f U := hinj.mono inter_subset_left
  have hmap := fun y (hy : y ∈ U) => map_nhds_and_contMDiffAt_invFunOn hUo hfU hi hy (hbij' y hy)
  refine ⟨f '' U, invFunOn f U, ?_, fun y hy => ⟨y, ⟨hKW hy, hKD hy⟩, hfix y hy⟩, ?_, ?_, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← (hmap y hy).1]
    exact image_mem_map (hUo.mem_nhds hy)
  · rintro _ ⟨y, hy, rfl⟩
    exact (contMDiffAt_iff_contDiffAt.1 (hmap y hy).2).contDiffWithinAt
  · exact fun x hx => (invFunOn_mem hx).2.1
  · exact fun x hx => invFunOn_eq hx
  · filter_upwards [hUo.mem_nhdsSet.2 fun y hy => ⟨hKW hy, hKD hy⟩] with y hy
    exact hi.leftInvOn_invFunOn hy

/-- A smooth family of maps which fix a compact set, have injective differentials at its points,
keep near it the kernel of a linear form, and start at the identity near it ends near the set at a
diffeomorphism of the space which keeps that kernel. -/
theorem exists_diffeomorph_germ_ker {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {φ : ℝ × E → E} (hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ V))
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, φ (t, y) = y)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Injective (fderiv ℝ (fun z => φ (t, z)) y))
    (h0 : ∀ᶠ y in 𝓝ˢ K, φ (0, y) = y) (ℓ : E →L[ℝ] ℝ)
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, ℓ (φ (t, y)) = 0 ↔ ℓ y = 0) :
    ∃ H : E ≃ₘ[ℝ] E, (∀ᶠ y in 𝓝ˢ K, H y = φ (1, y)) ∧ ∀ y, ℓ (H y) = 0 ↔ ℓ y = 0 := by
  let S : Icc (0 : ℝ) 1 → Prop := fun t => ∃ H : E ≃ₘ[ℝ] E,
    (∀ᶠ y in 𝓝ˢ K, H y = φ (t, y)) ∧ ∀ y, ℓ (H y) = 0 ↔ ℓ y = 0
  have hloc : ∀ t : Icc (0 : ℝ) 1, ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 t, S s = S t := by
    intro t
    have ht : ContDiffOn ℝ ∞ (fun z => φ ((t : ℝ), z)) V :=
      hφ.comp (contDiffOn_const.prodMk contDiffOn_id) fun z hz => ⟨trivial, hz⟩
    obtain ⟨O, ψ, hO, hKO, hψ, hψV, hinv, hleft⟩ :=
      exists_inverse_near hK hV hKV ht (hfix t t.2) (hreg t t.2)
    have hd : ContDiffOn ℝ ∞ (fun q : ℝ × E => φ (q.1, ψ q.2) - q.2) (univ ×ˢ O) :=
      (hφ.comp (contDiffOn_fst.prodMk (hψ.comp contDiffOn_snd fun q hq => hq.2))
        fun q hq => ⟨trivial, hψV hq.2⟩).sub contDiffOn_snd
    have hstep := exists_diffeomorph_step (isOpen_univ.prod hO) hd (t₀ := (t : ℝ)) hK hO hKO
      (fun x hx => ⟨trivial, hx⟩) (fun x hx => sub_eq_zero.2 (hinv x hx)) ℓ
    filter_upwards [continuous_subtype_val.continuousAt.eventually hstep] with s hs
    obtain ⟨H, hH, -, hHker⟩ := hs fun x hx hx0 => by
      have h1 : ℓ (ψ x) = 0 := (hker t t.2 _ (hψV hx.2)).1 (by rw [hinv x hx.2]; exact hx0)
      rw [map_sub, (hker s s.2 _ (hψV hx.2)).2 h1, hx0, sub_zero]
    have hcont : ∀ y ∈ K, Tendsto (fun z => φ ((t : ℝ), z)) (𝓝 y) (𝓝 y) := fun y hy => by
      have h := (ht.continuousOn.continuousAt (hV.mem_nhds (hKV hy))).tendsto
      rwa [hfix t t.2 y hy] at h
    have hH' : ∀ᶠ y in 𝓝ˢ K, H (φ ((t : ℝ), y)) = φ ((s : ℝ), y) := by
      have h2 : ∀ᶠ y in 𝓝ˢ K, H (φ ((t : ℝ), y)) =
          φ ((t : ℝ), y) + (φ ((s : ℝ), ψ (φ ((t : ℝ), y))) - φ ((t : ℝ), y)) :=
        eventually_nhdsSet_iff_forall.2 fun y hy =>
          (hcont y hy).eventually (eventually_nhdsSet_iff_forall.1 hH y hy)
      filter_upwards [h2, hleft] with y hy hy'
      rw [hy, hy', add_sub_cancel]
    refine propext ⟨fun ⟨G, hG, hGker⟩ => ⟨G.trans H.symm, ?_, fun y => ?_⟩,
      fun ⟨G, hG, hGker⟩ => ⟨G.trans H, ?_, fun y => (hHker (G y)).trans (hGker y)⟩⟩
    · filter_upwards [hG, hH'] with y h1 h2
      show H.symm (G y) = _
      rw [h1, ← h2, H.symm_apply_apply]
    · show ℓ (H.symm (G y)) = 0 ↔ _
      rw [← hGker y, ← hHker (H.symm (G y)), H.apply_symm_apply]
    · filter_upwards [hG, hH'] with y h1 h2
      show H (G y) = _
      rw [h1, h2]
  have := ((IsLocallyConstant.iff_eventually_eq S).2 hloc).apply_eq_of_preconnectedSpace
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  refine this.mp ⟨Diffeomorph.refl _ E ∞, ?_, fun y => Iff.rfl⟩
  filter_upwards [h0] with y hy using hy.symm

/-- A smooth family of maps which fix a compact set, have injective differentials at its points
and start at the identity near it ends near the set at a diffeomorphism of the space. -/
theorem exists_diffeomorph_germ {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {φ : ℝ × E → E} (hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ V))
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, φ (t, y) = y)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Injective (fderiv ℝ (fun z => φ (t, z)) y))
    (h0 : ∀ᶠ y in 𝓝ˢ K, φ (0, y) = y) :
    ∃ H : E ≃ₘ[ℝ] E, ∀ᶠ y in 𝓝ˢ K, H y = φ (1, y) :=
  (exists_diffeomorph_germ_ker hK hV hKV hφ hfix hreg h0 0 fun _ _ _ _ => Iff.rfl).imp
    fun _ h => h.1

end Canon

end
