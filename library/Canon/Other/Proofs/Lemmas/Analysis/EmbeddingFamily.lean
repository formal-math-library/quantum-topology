import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Families of embeddings of a vector space that squeeze along radii

A smooth family of injective immersions of a vector space starting at the identity is called an
embedding family. Squeezing the distance to a centre gives such a family which is supported in an
annulus around that centre, and such families can be composed.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth family of injective immersions of a vector space which starts at the identity. -/
structure IsEmbeddingFamily (g : ℝ → V → V) : Prop where
  /-- The family is smooth in the parameter and the point together. -/
  smooth : ContDiff ℝ ∞ fun q : ℝ × V => g q.1 q.2
  /-- Each member is injective. -/
  injective : ∀ s, Function.Injective (g s)
  /-- Each member is an immersion. -/
  injective_fderiv : ∀ s z, Function.Injective (fderiv ℝ (g s) z)
  /-- The family starts at the identity. -/
  zero : g 0 = id

namespace IsEmbeddingFamily

/-- Each member of an embedding family is smooth. -/
lemma contDiff_member {g : ℝ → V → V} (hg : IsEmbeddingFamily g) (s : ℝ) : ContDiff ℝ ∞ (g s) :=
  hg.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- The constant family at the identity is an embedding family. -/
lemma const_id : IsEmbeddingFamily fun _ : ℝ => (id : V → V) :=
  ⟨contDiff_snd, fun _ => Function.injective_id, fun _ _ => by
    rw [fderiv_id]; exact Function.injective_id, rfl⟩

/-- The composite, time by time, of two embedding families is an embedding family. -/
lemma comp {g h : ℝ → V → V} (hg : IsEmbeddingFamily g) (hh : IsEmbeddingFamily h) :
    IsEmbeddingFamily fun s => g s ∘ h s where
  smooth := hg.smooth.comp (contDiff_fst.prodMk hh.smooth)
  injective s := (hg.injective s).comp (hh.injective s)
  injective_fderiv s z := by
    rw [fderiv_comp z ((hg.contDiff_member s).differentiable (by simp) _)
      ((hh.contDiff_member s).differentiable (by simp) _)]
    exact (hg.injective_fderiv s _).comp (hh.injective_fderiv s z)
  zero := by simp [hg.zero, hh.zero]

/-- An embedding family which fixes the complement of a set keeps that set in itself. -/
lemma mem_of_mem {g : ℝ → V → V} (hg : IsEmbeddingFamily g) {S : Set V}
    (h : ∀ s, ∀ z ∉ S, g s z = z) {s : ℝ} {z : V} (hz : z ∈ S) : g s z ∈ S := by
  by_contra hn
  exact hn ((hg.injective s (h s _ hn)).symm ▸ hz)

end IsEmbeddingFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For radii `0 < l < r` and an increasing change of radius `f` that fixes every radius outside
`(l, r)` there is an embedding family that fixes every point at distance outside `(l, r)` from the
centre `c`, keeps the rays from `c`, and at time one changes the distance by `f`. -/
theorem exists_radial_family (c : E) {l r : ℝ} (hl0 : 0 < l) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ t, 0 < deriv f t) (hfix : ∀ t, t ∉ Ioo l r → f t = t) :
    ∃ g : ℝ → E → E, IsEmbeddingFamily g ∧
      (∀ s z, ‖z - c‖ ∉ Ioo l r → g s z = z) ∧
      (∀ z, ‖g 1 z - c‖ = f ‖z - c‖) ∧
      ∀ z, g 1 z = c + (f ‖z - c‖ / ‖z - c‖) • (z - c) := by
  let F : ℝ → ℝ → ℝ := fun s t => t + smoothTransition s * (f t - t)
  have hF0 : ∀ s t, t ∉ Ioo l r → F s t = t := fun s t ht => by simp [F, hfix t ht]
  have hFmono : ∀ s, StrictMono (F s) := fun s => (strictMono_squeeze_family hf hfd s).1
  have hFpos : ∀ s t, 0 < t → 0 < F s t := fun s t ht => by
    have := hFmono s ht
    rwa [hF0 s 0 (fun h => by linarith [h.1])] at this
  let κ : ℝ × E → ℝ := fun q => smoothTransition q.1 * ((f ‖q.2 - c‖ - ‖q.2 - c‖) / ‖q.2 - c‖)
  let g : ℝ → E → E := fun s z => z + κ (s, z) • (z - c)
  have hg : ∀ s z, g s z = z + κ (s, z) • (z - c) := fun s z => rfl
  have hκ : ContDiff ℝ ∞ κ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨s, z⟩
    by_cases hz : ‖z - c‖ < l
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hc : Continuous fun q : ℝ × E => ‖q.2 - c‖ := by fun_prop
      filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hz] with q hq
      simp [κ, hfix _ (fun h => (lt_asymm hq h.1))]
    · have hne : z - c ≠ 0 := fun h => hz (by simpa [h] using hl0)
      have hn : ContDiffAt ℝ ∞ (fun q : ℝ × E => ‖q.2 - c‖) (s, z) :=
        (contDiffAt_norm ℝ hne).comp (s, z) (contDiffAt_snd.sub contDiffAt_const)
      exact (smoothTransition.contDiff.contDiffAt.comp _ contDiffAt_fst).mul
        (((hf.contDiffAt.comp (s, z) hn).sub hn).div hn (norm_ne_zero_iff.2 hne))
  have hnorm : ∀ s z, ‖g s z - c‖ = F s ‖z - c‖ := fun s z => by
    rcases eq_or_ne (z - c) 0 with h | h
    · rw [hg, h, smul_zero, add_zero, h, norm_zero, hF0 s 0 (fun h' => by linarith [h'.1])]
    · have hρ := norm_pos_iff.2 h
      have e : g s z - c = (F s ‖z - c‖ / ‖z - c‖) • (z - c) := by
        rw [hg, add_sub_right_comm]
        have : F s ‖z - c‖ / ‖z - c‖ = 1 + κ (s, z) := by
          simp only [F, κ]; field_simp
        rw [this, add_smul, one_smul]
      rw [e, norm_smul, Real.norm_of_nonneg (div_nonneg (hFpos s _ hρ).le hρ.le),
        div_mul_cancel₀ _ hρ.ne']
  have hfix' : ∀ s z, ‖z - c‖ ∉ Ioo l r → g s z = z := fun s z hz => by
    simp [hg, κ, hfix _ hz]
  refine ⟨g, ⟨?_, fun s z w h => ?_, fun s z => ?_, ?_⟩, hfix', fun z => ?_, fun z => ?_⟩
  · exact contDiff_snd.add (hκ.smul (contDiff_snd.sub contDiff_const))
  · have hρ : ‖z - c‖ = ‖w - c‖ := (hFmono s).injective (by rw [← hnorm, ← hnorm, h])
    rcases eq_or_ne (z - c) 0 with h0 | h0
    · rw [h0, norm_zero] at hρ
      rw [sub_eq_zero.1 h0, sub_eq_zero.1 (norm_eq_zero.1 hρ.symm)]
    · have hk : κ (s, z) = κ (s, w) := by simp [κ, hρ]
      have hpos : 1 + κ (s, z) ≠ 0 := fun hk0 => by
        have h1 : g s z - c = (1 + κ (s, z)) • (z - c) := by
          rw [hg, add_smul, one_smul, add_sub_right_comm]
        rw [hk0, zero_smul] at h1
        have := hFpos s _ (norm_pos_iff.2 h0)
        rw [← hnorm, h1, norm_zero] at this
        exact lt_irrefl _ this
      have h2 : (1 + κ (s, z)) • (z - c) = (1 + κ (s, z)) • (w - c) := by
        have := congrArg (fun x => x - c) h
        simp only [hg, ← hk, add_sub_right_comm _ _ c] at this
        rwa [add_smul, add_smul, one_smul, one_smul]
      simpa using smul_right_injective E hpos h2
  · by_cases hz : ‖z - c‖ < l
    · have he : g s =ᶠ[𝓝 z] id := by
        filter_upwards [(by fun_prop : Continuous fun q : E => ‖q - c‖).continuousAt.eventually_lt
          continuousAt_const hz] with q hq
        exact hfix' s q fun h => lt_asymm hq h.1
      rw [he.fderiv_eq, fderiv_id]
      exact Function.injective_id
    · have hne : z - c ≠ 0 := fun h => hz (by simpa [h] using hl0)
      set ρ := ‖z - c‖ with hρ
      have hρ0 : 0 < ρ := norm_pos_iff.2 hne
      let u : ℝ → ℝ := fun t => smoothTransition s * ((f t - t) / t)
      have hu : HasDerivAt u (smoothTransition s *
          (((deriv f ρ - 1) * ρ - (f ρ - ρ) * 1) / ρ ^ 2)) ρ :=
        ((((hf.differentiable (by simp) ρ).hasDerivAt.sub (hasDerivAt_id' ρ)).div
          (hasDerivAt_id' ρ) hρ0.ne').const_mul _)
      set u' := smoothTransition s * (((deriv f ρ - 1) * ρ - (f ρ - ρ) * 1) / ρ ^ 2)
      have hdn : DifferentiableAt ℝ (fun x : E => ‖x‖) (z - c) :=
        (contDiffAt_norm (n := 1) ℝ hne).differentiableAt one_ne_zero
      set N := fderiv ℝ (fun x : E => ‖x‖) (z - c)
      have hN : HasFDerivAt (fun y : E => ‖y - c‖) N z :=
        hdn.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
      have hk : HasFDerivAt (fun y : E => κ (s, y)) (u' • N) z :=
        HasDerivAt.comp_hasFDerivAt (h₂ := u) z hu hN
      have hD : HasFDerivAt (g s) (ContinuousLinearMap.id ℝ E +
          (κ (s, z) • ContinuousLinearMap.id ℝ E + (u' • N).smulRight (z - c))) z :=
        (hasFDerivAt_id z).add
          (hk.smul ((hasFDerivAt_id z).sub_const c))
      rw [hD.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      simp only [add_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hv
      have hE : N (z - c) = ρ := hdn.fderiv_norm_self
      have h1 := congrArg N hv
      simp only [map_add, map_smul, smul_eq_mul, hE, map_zero] at h1
      have hF : 0 < deriv (F s) ρ := (strictMono_squeeze_family hf hfd s).2 ρ
      have hFd : deriv (F s) ρ = 1 + smoothTransition s * (deriv f ρ - 1) :=
        ((hasDerivAt_id' ρ).add (((hf.differentiable (by simp) ρ).hasDerivAt.sub
          (hasDerivAt_id' ρ)).const_mul _)).deriv
      have hsum : 1 + κ (s, z) + u' * ρ = deriv (F s) ρ := by
        rw [hFd]
        simp only [κ, u', ← hρ]
        field_simp
        ring
      have hNv : N v = 0 := by
        have : (1 + κ (s, z) + u' * ρ) * N v = 0 := by linear_combination h1
        rw [hsum] at this
        exact (mul_eq_zero.1 this).resolve_left hF.ne'
      rw [hNv, mul_zero, zero_smul, add_zero] at hv
      have hk : (1 + κ (s, z)) • v = 0 := by rwa [add_smul, one_smul]
      refine (smul_eq_zero.1 hk).resolve_left fun h0 => ?_
      have : F s ρ = (1 + κ (s, z)) * ρ := by
        simp only [F, κ, ← hρ]; field_simp
      rw [h0, zero_mul] at this
      exact (hFpos s ρ hρ0).ne' this
  · funext z
    simp [hg, κ, smoothTransition.zero_of_nonpos le_rfl]
  · rw [hnorm]
    simp [F, smoothTransition.one_of_one_le le_rfl]
  · rcases eq_or_ne (z - c) 0 with h | h
    · rw [hg, h, smul_zero, smul_zero, add_zero, add_zero, sub_eq_zero.1 h]
    · have := norm_ne_zero_iff.2 h
      have e : f ‖z - c‖ / ‖z - c‖ = 1 + κ (1, z) := by
        simp only [κ, smoothTransition.one_of_one_le le_rfl, one_mul]
        field_simp
        ring
      rw [hg, e, add_smul, one_smul]
      abel

/-- For radii `0 < l < l' ≤ m ≤ r' < r` and `δ > 0` there is an embedding family that fixes every
point at distance outside `(l, r)` from the centre `c`, keeps the distance from `c` increasing,
and at time one brings the distances in `[l', r']` to within `δ` of `m`. -/
theorem exists_radial_squeeze (c : E) {l l' m r' r δ : ℝ} (hl0 : 0 < l) (hl : l < l')
    (hl' : l' ≤ m) (hr' : m ≤ r') (hr : r' < r) (hδ : 0 < δ) :
    ∃ g : ℝ → E → E, IsEmbeddingFamily g ∧
      (∀ s z, ‖z - c‖ ∉ Ioo l r → g s z = z) ∧
      (∀ z w, ‖z - c‖ ≤ ‖w - c‖ → ‖g 1 z - c‖ ≤ ‖g 1 w - c‖) ∧
      ∀ z, ‖z - c‖ ∈ Icc l' r' → |‖g 1 z - c‖ - m| < δ := by
  obtain ⟨f, hf, hfd, hfix, hfm⟩ := exists_increasing_squeeze hl hl' hr' hr hδ
  obtain ⟨g, hg, hout, hn, -⟩ := exists_radial_family c hl0 hf hfd hfix
  refine ⟨g, hg, hout, fun z w h => ?_, fun z hz => hn z ▸ hfm _ hz⟩
  rw [hn, hn]
  exact (strictMono_of_deriv_pos hfd).monotone h

end Canon
