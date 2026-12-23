/-
Stabilisations along one arc are isotopic.
-/
import Canon.Lemmas.Manifold3.ArcStabilisation.Proofs.Rounding
import Canon.Lemmas.Manifold3.ArcStabilisation.ThinTube

/-!
# Stabilisations along one arc

A closed tubular neighbourhood of an arc is added to a domain and the corners are smoothed.  Up to
isotopy the result depends on the arc alone.  First the smoothing is replaced by a fixed rounding,
then the tube by a thin one.  Between two thin tubes about the same arc the two distances from the
arc increase in a common direction.

## Main results

* `Manifold3.ArcStabilisation.isotopicSets_of_isArcTube`: stabilisations along one arc are isotopic.
-/

open Set Filter Function Metric Topology
open Bridge.HeegaardStable Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ A : Set M} {O Q : Set (ℝ × ℂ)} {n : ℝ × ℂ → M} {u q : M → ℝ} {p : ℝ × ℂ}

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : ℝ → ℝ}

/-- **The smoothed sum is a rounded union** up to isotopy. -/
theorem isotopicSets_of_isSmoothedSum (hh : IsRamp h) {f : M → ℝ} {C : Set (ℝ × ℂ)}
    (hn : IsArcTube H₁ A O n) (huq : IsTubeFunctions H₁ n Q u q) (hQO : Q ⊆ O) (hCQ : C ⊆ Q)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hC : IsCompact C) (hcorner : {0, 1} ×ˢ sphere 0 1 ⊆ C)
    (hout : ∀ x ∉ n '' C, f x ≤ 0 ↔ x ∈ H₁ ∪ n '' tubeCylinder)
    (hin : ∀ p ∈ C, ∃ e : ℝ × ℂ, 0 < (1 - 2 * p.1) * e.1 ∧ 0 < inner ℝ p.2 e.2 ∧
      0 < fderiv ℝ (f ∘ n) p e) :
    ∃ N : ℝ, 0 < N ∧ ∀ Λ μ, N ≤ Λ → N ≤ μ → IsotopicSets (𝓡 3) {x | f x ≤ 0}
      {x | rounded h (fun y => Λ * u y) (fun y => μ * (q y - 1)) x ≤ 0} := by
  have hnd : ∀ p ∈ Q, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p := fun p hp =>
    (hn.isLocalDiffeomorphAt p (hQO hp)).contMDiffAt.mdifferentiableAt (by simp)
  have hqd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q x := fun x =>
    huq.contMDiff_snd.mdifferentiableAt (by simp)
  have hrim : ∀ x, q x - 1 = 0 → 0 ≤ u x → ∃ p ∈ tubeCylinder, ‖p.2‖ = 1 ∧ n p = x := by
    intro x hx hu
    obtain ⟨p, hp, rfl⟩ := huq.mem_image x hu (by linarith)
    rw [(huq.eventually_eq p (huq.subset hp)).self_of_nhds.2] at hx
    exact ⟨p, hp, by nlinarith [norm_nonneg p.2], rfl⟩
  refine isotopicSets_rounded hh huq.contMDiff_fst (huq.contMDiff_snd.sub contMDiff_const) hf
    (fun x hx _ => huq.mfderiv_ne_zero x hx) (fun x hx hu => ?_) hf0
    (hC.image_of_continuousOn fun p hp => (hnd p (hCQ hp)).continuousAt.continuousWithinAt).isClosed
    (fun x hx hx' => ?_) ?_ fun x hx => (hout x hx).trans ⟨?_, ?_⟩
  · obtain ⟨p, hp, hp1, rfl⟩ := hrim x hx hu
    refine mfderiv_ne_zero_iff.2 ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p ((0, p.2) : ℝ × ℂ), ?_⟩
    rw [rate_sub_const (hqd _), huq.rate_snd (huq.subset hp) (hnd p (huq.subset hp)),
      real_inner_self_eq_norm_sq, hp1]
    norm_num
  · obtain ⟨p, hp, hp1, rfl⟩ := hrim x hx' hx.ge
    rw [(huq.eventually_eq p (huq.subset hp)).self_of_nhds.1] at hx
    refine ⟨p, hcorner ⟨(mul_eq_zero.1 hx).imp id fun h => ?_, mem_sphere_zero_iff_norm.2 hp1⟩, rfl⟩
    exact (sub_eq_zero.1 h).symm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, h1, h2, h3⟩ := hin p hp
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p e, ?_⟩
    rintro k (rfl | rfl | rfl)
    · rwa [huq.rate_fst (hCQ hp) (hnd p (hCQ hp))]
    · rw [rate_sub_const (hqd _), huq.rate_snd (hCQ hp) (hnd p (hCQ hp))]
      linarith
    · rwa [rate_mfderiv (hf.mdifferentiableAt (by simp)) (hnd p (hCQ hp))]
  · rintro (h | ⟨p, hp, rfl⟩)
    · exact .inl ((huq.nonpos_iff x).2 h)
    · refine .inr ?_
      rw [(huq.eventually_eq p (huq.subset hp)).self_of_nhds.2]
      nlinarith [norm_nonneg p.2, mem_closedBall_zero_iff.1 hp.2]
  · rintro (h | h)
    · exact .inl ((huq.nonpos_iff x).1 h)
    · rcases le_total (u x) 0 with h1 | h1
      · exact .inl ((huq.nonpos_iff x).1 h1)
      · exact .inr (huq.mem_image x h1 (by linarith))

/-- **The radius does not matter**: the rounded unions with the tubes of two radii are isotopic. -/
theorem isotopicSets_rounded_radius (hh : IsRamp h) (hn : IsArcTube H₁ A O n)
    (huq : IsTubeFunctions H₁ n Q u q) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ, N ≤ μ → ∃ N' : ℝ, 0 < N' ∧ ∀ Λ, N' ≤ Λ → IsotopicSets (𝓡 3)
      {x | rounded h (fun y => Λ * u y) (fun y => μ * (q y - 1)) x ≤ 0}
      {x | rounded h (fun y => Λ * u y) (fun y => μ * (q y - r)) x ≤ 0} := by
  have hqd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q x := fun x =>
    huq.contMDiff_snd.mdifferentiableAt (by simp)
  refine isotopicSets_rounded_rounded hh (u := fun _ => u)
    (v := ![fun y => q y - 1, fun y => q y - r]) (fun _ => huq.contMDiff_fst) (fun i => ?_)
    (fun _ => Iff.rfl) (fun _ => huq.mfderiv_ne_zero)
    fun x hx hqx => ?_
  · fin_cases i
    exacts [huq.contMDiff_snd.sub contMDiff_const, huq.contMDiff_snd.sub contMDiff_const]
  · have hqx' : (q x - 1) * (q x - r) ≤ 0 := hqx
    obtain ⟨p, hp, rfl⟩ := huq.mem_image x hx (by nlinarith)
    have hpQ := huq.subset hp
    have hnp : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p :=
      (hn.isLocalDiffeomorphAt p (hn.subset hp)).contMDiffAt.mdifferentiableAt (by simp)
    have hp0 : p.2 ≠ 0 := fun h0 => by
      rw [(huq.eventually_eq p hpQ).self_of_nhds.2, h0] at hqx'
      norm_num at hqx'
      linarith
    have hpos : 0 < rate (𝓡 3) q (n p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p ((0, p.2) : ℝ × ℂ)) := by
      rw [huq.rate_snd hpQ hnp, real_inner_self_eq_norm_sq]
      positivity
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) n p ((0, p.2) : ℝ × ℂ), fun i => ?_, fun _ _ => ?_⟩
    · fin_cases i
      exacts [(rate_sub_const (hqd _) _ _).symm ▸ hpos, (rate_sub_const (hqd _) _ _).symm ▸ hpos]
    · simp [huq.rate_fst hpQ hnp]

/-- Every smoothed sum is the rounded union with a tube of any small radius, up to isotopy. -/
theorem exists_isotopicSets_rounded (hh : IsRamp h) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hH : ∀ x, f x ≤ 0 ↔ x ∈ H₁) {K : Set M}
    (hn : IsArcTube H₁ A O n) (hK : IsSmoothedSum H₁ O n K) :
    ∃ Q u q, IsTubeFunctions H₁ n Q u q ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ N : ℝ, 0 < N ∧ ∀ μ, N ≤ μ →
      ∃ N' : ℝ, 0 < N' ∧ ∀ Λ, N' ≤ Λ → IsotopicSets (𝓡 3) K
        {x | rounded h (fun y => Λ * u y) (fun y => μ * (q y - r)) x ≤ 0} := by
  obtain ⟨k, C, hk, hk0, rfl, hC, hCO, hcorner, hout, hin⟩ := hK
  have hQ : tubeCylinder ∪ C ⊆ O := union_subset hn.subset hCO
  obtain ⟨u, q, huq⟩ := exists_isTubeFunctions hf hf0 hH hn
    ((isCompact_Icc.prod (isCompact_closedBall 0 1)).union hC) hQ subset_union_left
  refine ⟨_, u, q, huq, fun r hr hr1 => ?_⟩
  obtain ⟨N₁, hN₁, h₁⟩ := isotopicSets_of_isSmoothedSum hh hn huq hQ subset_union_right hk hk0 hC
    hcorner hout hin
  obtain ⟨N₂, hN₂, h₂⟩ := isotopicSets_rounded_radius hh hn huq hr hr1
  refine ⟨max N₁ N₂, lt_max_of_lt_left hN₁, fun μ hμ => ?_⟩
  obtain ⟨N₃, hN₃, h₃⟩ := h₂ μ ((le_max_right _ _).trans hμ)
  exact ⟨max N₁ N₃, lt_max_of_lt_left hN₁, fun Λ hΛ =>
    (h₁ Λ μ ((le_max_left _ _).trans hΛ) ((le_max_left _ _).trans hμ)).trans
      (h₃ Λ ((le_max_right _ _).trans hΛ))⟩

/-- **Stabilisations along one arc are isotopic**: neither the tube about the arc nor the smoothing
of the corners matters. -/
theorem isotopicSets_of_isArcTube {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hH : ∀ x, f x ≤ 0 ↔ x ∈ H₁)
    {O' : Set (ℝ × ℂ)} {n' : ℝ × ℂ → M} {K K' : Set M} (hn : IsArcTube H₁ A O n)
    (hK : IsSmoothedSum H₁ O n K) (hn' : IsArcTube H₁ A O' n') (hK' : IsSmoothedSum H₁ O' n' K') :
    IsotopicSets (𝓡 3) K K' := by
  obtain ⟨Q, u, q, huq, hu⟩ := exists_isotopicSets_rounded isRamp_ramp hf hf0 hH hn hK
  obtain ⟨Q', u', q', huq', hu'⟩ := exists_isotopicSets_rounded isRamp_ramp hf hf0 hH hn' hK'
  obtain ⟨r, hr, hr1, hthin⟩ := exists_thin hn huq hn' huq'
  obtain ⟨N₁, hN₁, h₁⟩ := hu r hr hr1
  obtain ⟨N₂, hN₂, h₂⟩ := hu' r hr hr1
  obtain ⟨N₃, hN₃, h₃⟩ := isotopicSets_rounded_rounded isRamp_ramp (u := ![u, u'])
    (v := ![fun y => q y - r, fun y => q' y - r]) (fun i => by
      fin_cases i
      exacts [huq.contMDiff_fst, huq'.contMDiff_fst]) (fun i => by
      fin_cases i
      exacts [huq.contMDiff_snd.sub contMDiff_const, huq'.contMDiff_snd.sub contMDiff_const])
    (fun x => (huq.nonpos_iff x).trans (huq'.nonpos_iff x).symm) (fun i => by
      fin_cases i
      exacts [huq.mfderiv_ne_zero, huq'.mfderiv_ne_zero]) fun x hx hqx => by
      obtain ⟨w, hw, hw', hw0⟩ := hthin x hx hqx
      refine ⟨w, fun i => ?_, fun h0 i => ?_⟩
      · fin_cases i
        · exact hw.trans_eq
            (rate_sub_const (huq.contMDiff_snd.mdifferentiableAt (by simp)) r w).symm
        · exact hw'.trans_eq
            (rate_sub_const (huq'.contMDiff_snd.mdifferentiableAt (by simp)) r w).symm
      · fin_cases i
        exacts [(hw0 h0).1, (hw0 h0).2]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max N₁ (max N₂ N₃) := ⟨_, rfl⟩
  obtain ⟨L₁, -, k₁⟩ := h₁ μ (hμ ▸ le_max_left _ _)
  obtain ⟨L₂, -, k₂⟩ := h₂ μ (hμ ▸ (le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨L₃, -, k₃⟩ := h₃ μ (hμ ▸ (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max L₁ (max L₂ L₃) := ⟨_, rfl⟩
  exact (k₁ Λ (hΛ ▸ le_max_left _ _)).trans <|
    (k₃ Λ (hΛ ▸ (le_max_right _ _).trans (le_max_right _ _))).trans
      (k₂ Λ (hΛ ▸ (le_max_left _ _).trans (le_max_right _ _))).symm

end Manifold3.ArcStabilisation
