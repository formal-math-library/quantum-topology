/-
The components of the smoothings at a box.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BraidSmoothing

/-!
# The components of a smoothing at a box

A component of a smoothing that stays out of the window is a component of the link other than the
two of the box, with its direction, and each of the two turns lies in one component.

## Main results

* `Kirby.CrossingCircle.IsSmoothing.exists_component_eq`
* `Kirby.CrossingCircle.IsSmoothing.exists_component_turn`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle.IsSmoothing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {m m₀ : ℕ} {L : Knot.Link (𝓡 3) M m} {a b : Fin m} {Φ : ℝ × ℂ → M}
  {L₀ : Knot.Link (𝓡 3) M m₀}

/-- A component of a smoothing that misses the window is, with its direction, a component of the
link other than the two of the box. -/
theorem exists_component_eq (h : IsSmoothing L Φ L₀) (hbox : IsBox L a b Φ) (c : Fin m₀)
    (hc : ∀ t, L₀ c t ∉ Φ '' window) :
    ∃ k, k ≠ a ∧ k ≠ b ∧ range (L₀ c) = range (L k) ∧
      ∀ t, ∃ s r : ℝ, 0 < r ∧ ∀ᶠ τ in nhds t, L₀ c τ = L k (s + r * (τ - t)) := by
  have := L.t2Space
  choose k s r hr he using fun t =>
    h.locally c t fun e => hc t (image_mono core_subset_window e)
  have hself : ∀ t, L₀ c t = L (k t) (s t) := fun t => by
    simpa using (he t).self_of_nhds
  have hconst : IsLocallyConstant k := (IsLocallyConstant.iff_eventually_eq k).2 fun t =>
    (he t).mono fun τ e => (L.injective ((hself τ).symm.trans e)).1
  have hk : ∀ t, k t = k 0 := fun t => hconst.apply_eq_of_preconnectedSpace t 0
  have hrange : range (L₀ c) = range (L (k 0)) := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨s t, by rw [hself t, hk t]⟩)
      (range_subset_iff.2 fun x => ?_)
    set S := {x | L (k 0) x ∈ range (L₀ c)}
    have hclosed : IsClosed S := by
      have hcpt : IsCompact (range (L₀ c)) := (L₀.periodic c).compact_of_continuous
        Real.two_pi_pos.ne' (L₀.contMDiff c).continuous
      exact hcpt.isClosed.preimage (L.contMDiff (k 0)).continuous
    have hopen : IsOpen S := by
      rw [isOpen_iff_eventually]
      rintro x ⟨t, ht⟩
      obtain ⟨-, j, hj⟩ := L.injective (ht.symm.trans (by rw [hself t, hk t]))
      have hlim : Filter.Tendsto (fun x' => t + (x' - x) / r t) (nhds x) (nhds t) := by
        have hcont : Continuous fun x' => t + (x' - x) / r t :=
          continuous_const.add ((continuous_id.sub continuous_const).div_const _)
        simpa using hcont.tendsto x
      refine (hlim.eventually (he t)).mono fun x' e => ⟨t + (x' - x) / r t, ?_⟩
      rw [e, hk t, show s t + r t * (t + (x' - x) / r t - t) = x' - j * (2 * Real.pi) by
        rw [add_sub_cancel_left, mul_div_cancel₀ _ (hr t).ne']; linarith]
      exact (L.periodic (k 0)).sub_int_mul_eq j
    have huniv : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
      ⟨s 0, 0, by rw [hself 0]⟩
    exact huniv.ge (mem_univ x)
  have hne : ∀ (d : Fin m) (p : ℝ × ℂ), p ∈ window → Φ p ∈ range (L d) → k 0 ≠ d := by
    rintro d p hp hpd rfl
    rw [← hrange] at hpd
    obtain ⟨t, ht⟩ := hpd
    exact hc t ⟨p, hp, ht.symm⟩
  have hwin : ∀ z : ℂ, ‖z‖ = 1 → ((0 : ℝ), z) ∈ window := fun z hz =>
    ⟨by simp, by simp [hz]⟩
  obtain ⟨s₁, r₁, -, e₁⟩ := hbox.segment_one
  obtain ⟨s₂, r₂, -, e₂⟩ := hbox.segment_neg_one
  refine ⟨k 0, hne a _ (hwin (-1) (by simp)) ⟨_, (e₂ 0 (by simp)).symm⟩,
    hne b _ (hwin 1 (by simp)) ⟨_, (e₁ 0 (by simp)).symm⟩, hrange,
    fun t => ⟨s t, r t, hr t, hk t ▸ he t⟩⟩

/-- Each of the two turns lies in one component of the smoothing. -/
theorem exists_component_turn (h : IsSmoothing L Φ L₀) (hbox : IsBox L a b Φ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ c, ∀ v : ℝ, |v| < 2 →
      Φ (σ * bandWidth v, ((σ * clampProfile v : ℝ) : ℂ)) ∈ range (L₀ c) := by
  have := L.t2Space
  set g : Ioo (-2 : ℝ) 2 → ℝ × ℂ := fun v =>
    (σ * bandWidth v, ((σ * clampProfile v : ℝ) : ℂ)) with hgdef
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hmem : ∀ v, g v ∈ window := fun ⟨v, hv⟩ => by
    refine ⟨?_, ?_⟩
    · simp only [g, abs_mul, hσ', one_mul,
        abs_of_pos (SeibergWitten.TorsionSide.bandWidth_pos v)]
      rcases le_or_gt |v| 1 with h1 | h1
      · exact (SeibergWitten.TorsionSide.bandWidth_le_one h1).trans_lt (by norm_num)
      · rw [SeibergWitten.TorsionSide.bandWidth_of_one_le h1.le]
        exact abs_lt.2 hv
    · simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ', one_mul]
      linarith [SeibergWitten.TorsionSide.abs_clampProfile_le_one v]
  have hg : Continuous (Φ ∘ g) := hbox.contMDiffOn.continuousOn.comp_continuous
    ((continuous_const.mul (SeibergWitten.TorsionSide.contDiff_bandWidth.continuous.comp
      continuous_subtype_val)).prodMk (Complex.continuous_ofReal.comp
      (continuous_const.mul (contDiff_clampProfile.continuous.comp continuous_subtype_val))))
    hmem
  have hcarrier : ∀ v, ∃ c, Φ (g v) ∈ range (L₀ c) := fun v => by
    have hv : Φ (g v) ∈ L₀.carrier := (h.inside _ (hmem v)).2 ⟨hmem v, σ, v.1, hσ, rfl⟩
    rw [Knot.Link.carrier, mem_iUnion] at hv
    exact hv
  choose c hc using hcarrier
  have hfib : ∀ d, IsClosed (c ⁻¹' {d}) := fun d => by
    have : c ⁻¹' {d} = (Φ ∘ g) ⁻¹' range (L₀ d) := by
      ext v
      refine ⟨fun e => (show c v = d from e) ▸ hc v, fun ⟨t, ht⟩ => ?_⟩
      obtain ⟨t', ht'⟩ := hc v
      exact (L₀.injective (ht'.trans ht.symm)).1
    rw [this]
    exact ((L₀.periodic d).compact_of_continuous Real.two_pi_pos.ne'
      (L₀.contMDiff d).continuous).isClosed.preimage hg
  have hcont : Continuous c := continuous_iff_isClosed.2 fun s _ => by
    rw [show c ⁻¹' s = ⋃ d ∈ s, c ⁻¹' {d} by ext; simp]
    exact s.toFinite.isClosed_biUnion fun d _ => hfib d
  have : PreconnectedSpace (Ioo (-2 : ℝ) 2) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  refine ⟨c ⟨0, by norm_num⟩, fun v hv => ?_⟩
  rw [PreconnectedSpace.constant inferInstance hcont (x := ⟨0, by norm_num⟩)
    (y := ⟨v, abs_lt.1 hv⟩)]
  exact hc _

end Kirby.CrossingCircle.IsSmoothing

end
