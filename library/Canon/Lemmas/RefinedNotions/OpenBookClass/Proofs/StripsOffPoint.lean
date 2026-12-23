/-
A basis of arcs across a twist annulus, off a point.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.SlidStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.DiscCut
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.TwistArc

/-!
# A basis of arcs off a point

The page of an open book has a basis of arcs with straight strips one of which crosses a given twist
annulus once, while the others miss it.  If a point of the page is not in the annulus, then the arcs
can be moved off it.

## Main results

* `RefinedNotions.OpenBookClass.exists_twistArcBasis_notMem`
-/

open Set Function Filter Topology FurtherProofs.ContactClass FarFloer.Contact
open scoped Manifold ContDiff

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **A basis of arcs across a twist annulus, off a point.**  One strip crosses the annulus once
along a radius, the others miss it, and the point is not in the middle halves of the strips. -/
theorem exists_twistArcBasis_notMem {o : Manifold.Orientation (𝓡 3) M} (hn : 0 < n)
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {A : ℂ → M} (hA : IsTwistAnnulus o L π A) {q : M} (hq : q ∉ L.carrier)
    (hqA : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → A z ≠ q) :
    ∃ (d : ℕ) (F : Fin d → ℝ × ℝ → M) (δ : ℝ) (Q : ℂ → M) (a : Fin d × Bool → ℝ → ℂ) (i₀ : Fin d)
      (e : ℝ), IsStripSystem π T δ F ∧
        IsPageCut (⋃ i, range (L i)) π Q a (fun i σ => F i ((σ + 1) / 2, 0)) ∧
        (∃ g, d + 1 = 2 * g + n ∧
          Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0) ∧
        IsAnnulusStrip A F i₀ (1 / 3) (2 / 3) e (fun s => 3 * s) ∧
        q ∉ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
  obtain ⟨d, F, δ, Q, a, i₀, e, hF, hQ, hg, hAF⟩ := exists_twistArcBasis hn hT hsm hπ hA
  by_cases h0 : ∃ i₁, ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i₁ p = q
  swap
  · refine ⟨d, F, δ, Q, a, i₀, e, hF, hQ, hg, hAF, fun h1 => h0 ?_⟩
    obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.1 h1
    exact ⟨i, p, ⟨hp.1, Icc_subset_Icc (by norm_num) (by norm_num) hp.2⟩, hpq⟩
  obtain ⟨i₁, ⟨s₀, u₀⟩, hp, rfl⟩ := h0
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    by_contra h1
    exact hq ((hF.mem_binding_iff i₁ hp).2 h1)
  have hs₁ : i₁ = i₀ → s₀ ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun h1 h2 => by
    subst h1
    refine hqA _ ?_ ?_ (hAF.apply_eq s₀ h2 u₀ hp.2).symm
    all_goals
      rw [norm_mul_exp (by linarith [h2.1])]
      linarith [h2.1, h2.2]
  -- move the arc sideways near the point
  obtain ⟨f, hfs, -, hf, hf1, hf0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (show Ioo (s₀ / 2) ((1 + s₀) / 2) ∩ {s | i₁ = i₀ → s ∉ Icc (1 / 3 : ℝ) (2 / 3)} ∈ 𝓝 s₀ from
      inter_mem (Ioo_mem_nhds (by linarith [hs₀.1]) (by linarith [hs₀.2])) (by
        by_cases h1 : i₁ = i₀
        · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (hs₁ h1)] with s hs _ using hs
        · exact Eventually.of_forall fun s h2 => absurd h2 h1))
  have hf2 : ∀ s, s ∉ Ioo (s₀ / 2) ((1 + s₀) / 2) ∨ i₁ = i₀ ∧ s ∈ Icc (1 / 3 : ℝ) (2 / 3) →
      f s = 0 := fun s hs => by
    by_contra h1
    obtain ⟨h2, h3⟩ := hfs (subset_tsupport f h1)
    exact hs.elim (fun h => h h2) fun h => h3 h.1 h.2
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℝ, |c| ≤ 1 / 2 ∧ u₀ ≠ c := by
    by_cases h1 : u₀ = 0
    · exact ⟨1 / 2, by norm_num, by rw [h1]; norm_num⟩
    · exact ⟨0, by norm_num, h1⟩
  set χ : Fin d → ℝ → ℝ := fun i s => if i = i₁ then c * f s else 0 with hχ
  have hχ1 : ∀ i s, |χ i s| ≤ 1 / 2 := fun i s => by
    by_cases h1 : i = i₁
    · rw [hχ]
      simp only [if_pos h1]
      obtain ⟨h2, h3⟩ := hf1 (mem_range_self s)
      rw [abs_mul, abs_of_nonneg h2]
      exact (mul_le_of_le_one_right (abs_nonneg c) h3).trans hc
    · rw [hχ]
      simp only [if_neg h1]
      norm_num
  have hχs : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => by
    by_cases h1 : i = i₁
    · simp only [hχ, if_pos h1]
      exact contDiff_const.mul hf
    · simp only [hχ, if_neg h1]
      exact contDiff_const
  have hχ0 : ∀ i s, f s = 0 → χ i s = 0 := fun i s h1 => by simp [hχ, h1]
  have hu : 0 < |u₀ - c| := abs_pos.2 (sub_ne_zero.2 hcu)
  set μ := min (1 / 2) |u₀ - c|
  have hμ : 0 < μ := lt_min (by norm_num) hu
  have hμ1 : μ ≤ 1 / 2 := min_le_left _ _
  have hI : ∀ i s, ∀ u ∈ Icc (-1 : ℝ) 1, χ i s + μ * u ∈ Icc (-1 : ℝ) 1 := fun i s u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hχ1 i s)
    constructor <;> nlinarith [hu.1, hu.2]
  obtain ⟨Q', hQ'⟩ := hF.exists_isPageCut_slide
    (exists_isOpen_strip_of_isStripSystem o hsm hπ hF) hQ (fun i => (hχs i).continuous) hχ1
  refine ⟨d, fun i p => F i (p.1, χ i p.1 + μ * p.2), min δ (min (s₀ / 2) ((1 - s₀) / 2)), Q', a,
    i₀, e * μ, hF.slide hμ (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2])) hχs
      (fun i s => by linarith [hχ1 i s]) fun i s hs => hχ0 i s (hf2 s (Or.inl fun h1 => ?_)), ?_,
    hg,
    { half_mem := hAF.half_mem
      pos := mul_pos hAF.pos hμ
      monotoneOn := hAF.monotoneOn
      continuousAt := hAF.continuousAt
      radius_mem := hAF.radius_mem
      apply_eq := fun s hs u hu => ?_
      radius_mem_domain := hAF.radius_mem_domain
      eq_of_apply_eq := fun i p hp z h1 h2 h3 =>
        hAF.eq_of_apply_eq i (p.1, χ i p.1 + μ * p.2) ⟨hp.1, hI i _ _ hp.2⟩ z h1 h2 h3 },
    fun h1 => ?_⟩
  · rcases hs with hs | hs
    · linarith [h1.1, min_le_left (s₀ / 2) ((1 - s₀) / 2)]
    · linarith [h1.2, min_le_right (s₀ / 2) ((1 - s₀) / 2)]
  · simpa only [mul_zero, add_zero] using hQ'
  · have h1 : χ i₀ s = 0 := by
      by_cases h1 : i₁ = i₀
      · exact hχ0 _ _ (hf2 s (Or.inr ⟨h1, hs⟩))
      · simp [hχ, Ne.symm h1]
    simp only [h1, zero_add]
    rw [hAF.apply_eq s hs _ (by simpa [h1] using hI i₀ s u hu), mul_assoc]
  · obtain ⟨i, ⟨s, u⟩, ⟨hs, hu1⟩, h2⟩ := mem_iUnion.1 h1
    obtain ⟨rfl, h3⟩ := hF.eq_of_apply_eq (p := (s, χ i s + μ * u)) ⟨hs, hI i s u
      (Icc_subset_Icc (by norm_num) (by norm_num) hu1)⟩ hp h2
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    obtain rfl : s = s₀ := h4
    simp only [hχ, if_true, hf0, mul_one] at h5
    have h6 : |u₀ - c| = μ * |u| := by
      rw [← h5, add_sub_cancel_left, abs_mul, abs_of_pos hμ]
    have h7 : |u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu1.1], hu1.2⟩
    nlinarith [min_le_right (1 / 2) |u₀ - c|]

end RefinedNotions.OpenBookClass
