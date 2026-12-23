/-
The segment under an arc, and its box neighbourhoods in coordinates.
-/
import Canon.Lemmas.Skein.MullerShift.ArcChart
import Mathlib.Topology.Order.IntermediateValue

/-!
# The segment between the ends of an arc

The lower side of a disc spanned by an arc and a vertical path over `x₀` runs once along the
segment between the two end heights, and in adapted coordinates every closed set which misses
this segment misses the coordinate image of a box about `{0} × [0, 1]`.

## Main statements

* `Skein.coordBox`, `Skein.IsArcChart.exists_coordBox`: the box.
* `Skein.exists_bottom_eq`: the lower side.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The box of width `σ` about `{0} × [0, 1]` in the half-space. -/
def coordBox (σ : ℝ) : Set (ℂ × ℝ) :=
  {p | 0 ≤ p.1.re ∧ ‖p.1‖ < σ ∧ p.2 ∈ Ioo (-σ) (1 + σ)}

/-- A box of smaller width is smaller. -/
theorem coordBox_subset {σ σ' : ℝ} (h : σ ≤ σ') : coordBox σ ⊆ coordBox σ' :=
  fun _ hp => ⟨hp.1, hp.2.1.trans_le h, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- **A box about the segment.**  A closed set which misses the segment over `x₀` between the
two heights misses the image of a small box about `{0} × [0, 1]`. -/
theorem IsArcChart.exists_coordBox {x₀ : S} {h₀ h₁ R : ℝ} {O : Set (S × ℝ)}
    {κ : S × ℝ → ℂ × ℝ} {χ : ℂ × ℝ → S × ℝ} (h : IsArcChart x₀ h₀ h₁ R O κ χ) {C : Set (S × ℝ)}
    (hC : IsClosed C) (hseg : ∀ u ∈ Icc (0 : ℝ) 1, (x₀, h₁ + (h₀ - h₁) * u) ∉ C) :
    ∃ σ, 0 < σ ∧ σ ≤ R ∧ ∀ p ∈ coordBox σ, χ p ∉ C := by
  have hev : ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (q.1, u + q.2) ∈ arcBox R → χ (q.1, u + q.2) ∉ C := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hmem : ((0 : ℂ), u) ∈ arcBox R := ⟨le_of_eq (by simp), by simpa using h.pos⟩
    have hn : χ ⁻¹' Cᶜ ∈ 𝓝[arcBox R] ((0 : ℂ), u) :=
      (h.contMDiffOn_ofCoord.continuousOn _ hmem).preimage_mem_nhdsWithin
        (hC.isOpen_compl.mem_nhds (by rw [mem_compl_iff, h.segment u]; exact hseg u hu))
    have hc : Continuous fun z : (ℂ × ℝ) × ℝ => (z.1.1, z.2 + z.1.2) := by fun_prop
    have ht : Tendsto (fun z : (ℂ × ℝ) × ℝ => (z.1.1, z.2 + z.1.2)) (𝓝 (0, u)) (𝓝 ((0 : ℂ),
        u)) := by
      simpa using hc.tendsto (0, u)
    exact ht.eventually (eventually_nhdsWithin_iff.1 hn)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε R / 2, by have := h.pos; positivity, by linarith [min_le_right ε R, h.pos],
    fun p hp => ?_⟩
  obtain ⟨hre, hn, hc⟩ := hp
  set u := max 0 (min 1 p.2)
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hd : |p.2 - u| < min ε R / 2 := by
    rw [abs_lt]
    rcases le_total p.2 0 with h0 | h0
    · have : u = 0 := max_eq_left (min_le_of_right_le h0)
      rw [this]
      constructor <;> linarith [hc.1, norm_nonneg p.1]
    rcases le_total 1 p.2 with h1 | h1
    · have : u = 1 := by simp only [u, min_eq_left h1, max_eq_right zero_le_one]
      rw [this]
      constructor <;> linarith [hc.2, norm_nonneg p.1]
    · have : u = p.2 := by simp only [u, min_eq_right h1, max_eq_right h0]
      rw [this]
      constructor <;> linarith [norm_nonneg p.1]
  have hq := hball (y := (p.1, p.2 - u)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, Prod.fst_zero, Prod.snd_zero, sub_zero, sub_zero,
      Real.norm_eq_abs]
    exact max_lt (by linarith [min_le_left ε R, norm_nonneg p.1])
      (by linarith [min_le_left ε R, norm_nonneg p.1])) u hu
  rw [show u + (p.2 - u) = p.2 by ring] at hq
  exact hq ⟨hre, by linarith [min_le_right ε R, norm_nonneg p.1]⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- **The lower side of the disc.**  An injective path over `x₀` from height `h₀` to height
`h₁ ≠ h₀` runs exactly over the segment, its inner points over the inner heights. -/
theorem exists_bottom_eq {x₀ : S} {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁) {γ : ℝ → S × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγx : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = x₀)
    (h0 : γ 0 = (x₀, h₀)) (h1 : γ 1 = (x₀, h₁)) (hinj : InjOn γ (Icc 0 1)) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t = (x₀, h₁ + (h₀ - h₁) * u)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, γ t = (x₀, h₁ + (h₀ - h₁) * u) ∧
        (t ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1) := by
  have hd : h₀ - h₁ ≠ 0 := sub_ne_zero.2 hne
  let c : ℝ → ℝ := fun t => ((γ t).2 - h₁) / (h₀ - h₁)
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, γ t = (x₀, h₁ + (h₀ - h₁) * c t) := fun t ht => by
    refine Prod.ext (hγx t ht) ?_
    simp only [c]
    rw [mul_div_cancel₀ _ hd]
    ring
  have hc : ContinuousOn c (Icc 0 1) :=
    ((continuous_snd.comp_continuousOn hγ).sub continuousOn_const).div_const _
  have hc0 : c 0 = 1 := by simp [c, h0, hd]
  have hc1 : c 1 = 0 := by simp [c, h1]
  have hanti : StrictAntiOn c (Icc 0 1) :=
    hc.strictAntiOn_of_injOn_Icc zero_le_one (by rw [hc0, hc1]; exact zero_le_one)
      fun s hs t ht he => hinj hs ht (by rw [hpt s hs, hpt t ht, he])
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hc1 ▸ hanti.antitoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2,
      hc0 ▸ hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1⟩
  refine ⟨fun u hu => ?_, fun t ht => ⟨c t, hrange t ht, hpt t ht, fun ht' => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc (by rwa [hc0, hc1])
    exact ⟨t, ht, by rw [hpt t ht, he]⟩
  · exact hc1 ▸ hanti ht ⟨zero_le_one, le_rfl⟩ ht'.2
  · exact hc0 ▸ hanti ⟨le_rfl, zero_le_one⟩ ht ht'.1

end Skein

end
