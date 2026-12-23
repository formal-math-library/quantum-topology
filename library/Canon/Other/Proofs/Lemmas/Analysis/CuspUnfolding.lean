import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unfolding of a cusp

A moving plane curve with a semicubical cusp at time `τ₀` has, for nearby times on one side, no
double point near the cusp and on the other side exactly one, which is transversal.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

section OneCurve

variable {l c r : ℝ} {x x₁ x₂ y y₁ y₂ : ℝ → ℝ}

/-- A function with second derivative at least `κ` lies above its quadratic at `c`. -/
lemma le_of_le_secondDeriv {κ : ℝ} {g g₁ g₂ : ℝ → ℝ} (hc : c ∈ Icc l r)
    (hg : ∀ t ∈ Icc l r, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t ∈ Icc l r, HasDerivAt g₁ (g₂ t) t)
    (hκ : ∀ t ∈ Icc l r, κ ≤ g₂ t) {t : ℝ} (ht : t ∈ Icc l r) :
    g c + g₁ c * (t - c) + κ / 2 * (t - c) ^ 2 ≤ g t := by
  let φ : ℝ → ℝ := fun u => g u - (g c + g₁ c * (u - c) + κ / 2 * (u - c) ^ 2)
  let ψ : ℝ → ℝ := fun u => g₁ u - (g₁ c + κ * (u - c))
  have hφ : ∀ u ∈ Icc l r, HasDerivAt φ (ψ u) u := fun u hu => by
    refine ((hg u hu).sub ((((hasDerivAt_id u).sub_const c).const_mul (g₁ c)).const_add (g c) |>.add
      (((((hasDerivAt_id u).sub_const c).pow 2)).const_mul (κ / 2)))).congr_deriv ?_
    simp only [ψ, id_eq]
    ring
  have hψ : ∀ u ∈ Icc l r, HasDerivAt ψ (g₂ u - κ) u := fun u hu => by
    refine ((hg₁ u hu).sub
      ((((hasDerivAt_id u).sub_const c).const_mul κ).const_add (g₁ c))).congr_deriv ?_
    ring
  have hmono : MonotoneOn ψ (Icc l r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc l r)
      (fun u hu => (hψ u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hψ u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        fun u hu => by
        rw [(hψ u (interior_subset hu)).deriv]
        linarith [hκ u (interior_subset hu)]
  have hψc : ψ c = 0 := by simp [ψ]
  have key : φ c ≤ φ t := by
    rcases le_total c t with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc c r)
        (fun u hu => (hφ u ⟨hc.1.trans hu.1, hu.2⟩).continuousAt.continuousWithinAt)
        (fun u hu => (hφ u ⟨hc.1.trans (interior_subset hu).1,
          (interior_subset hu).2⟩).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
        ⟨le_rfl, hc.2⟩ ⟨h, ht.2⟩ h
      have hu' := interior_subset hu
      rw [(hφ u ⟨hc.1.trans hu'.1, hu'.2⟩).deriv, ← hψc]
      exact hmono hc ⟨hc.1.trans hu'.1, hu'.2⟩ hu'.1
    · refine antitoneOn_of_deriv_nonpos (convex_Icc l c)
        (fun u hu => (hφ u ⟨hu.1, hu.2.trans hc.2⟩).continuousAt.continuousWithinAt)
        (fun u hu => (hφ u ⟨(interior_subset hu).1,
          (interior_subset hu).2.trans hc.2⟩).differentiableAt.differentiableWithinAt)
        (fun u hu => ?_) ⟨ht.1, h⟩ ⟨hc.1, le_rfl⟩ h
      have hu' := interior_subset hu
      rw [(hφ u ⟨hu'.1, hu'.2.trans hc.2⟩).deriv, ← hψc]
      exact hmono ⟨hu'.1, hu'.2.trans hc.2⟩ hc hu'.2
  simp only [φ, sub_self, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at key
  linarith

/-- A curve whose two branches from its leftmost point bend apart crosses itself exactly once,
transversally, if the far end of the one branch lies above the other. -/
theorem existsUnique_self_crossing (hc : c ∈ Ioo l r)
    (hx : ∀ t, HasDerivAt x (x₁ t) t) (hx₁ : ∀ t, HasDerivAt x₁ (x₂ t) t)
    (hy : ∀ t, HasDerivAt y (y₁ t) t) (hy₁ : ∀ t, HasDerivAt y₁ (y₂ t) t)
    (hx₂ : ∀ t ∈ Icc l r, 0 < x₂ t) (hxc : x₁ c = 0)
    (hN : ∀ t ∈ Icc l r, 0 < y₂ t * x₁ t - y₁ t * x₂ t) (hyc : y₁ c < 0)
    (hlr : x r ≤ x l) (htop : ∀ s ∈ Icc l c, y s < y r) :
    ∃ a b, a ∈ Ico l c ∧ b ∈ Ioc c r ∧ x a = x b ∧ y a = y b ∧
      x₁ a * y₁ b - x₁ b * y₁ a < 0 ∧
      ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → x s = x t → y s = y t → s = a ∧ t = b := by
  have hxm : StrictMonoOn x₁ (Icc l r) := strictMonoOn_of_deriv_pos (convex_Icc l r)
    (fun u _ => (hx₁ u).continuousAt.continuousWithinAt) fun u hu => by
      rw [(hx₁ u).deriv]
      exact hx₂ u (interior_subset hu)
  have hcm : c ∈ Icc l r := Ioo_subset_Icc_self hc
  have hneg : ∀ t ∈ Ico l c, x₁ t < 0 := fun t ht =>
    hxc ▸ hxm ⟨ht.1, ht.2.le.trans hc.2.le⟩ hcm ht.2
  have hpos : ∀ t ∈ Ioc c r, 0 < x₁ t := fun t ht =>
    hxc ▸ hxm hcm ⟨hc.1.le.trans ht.1.le, ht.2⟩ ht.1
  have hxl : StrictAntiOn x (Icc l c) := strictAntiOn_of_deriv_neg (convex_Icc l c)
    (fun u _ => (hx u).continuousAt.continuousWithinAt) fun u hu => by
      rw [(hx u).deriv]
      rw [interior_Icc] at hu
      exact hneg u ⟨hu.1.le, hu.2⟩
  have hxr : StrictMonoOn x (Icc c r) := strictMonoOn_of_deriv_pos (convex_Icc c r)
    (fun u _ => (hx u).continuousAt.continuousWithinAt) fun u hu => by
      rw [(hx u).deriv]
      rw [interior_Icc] at hu
      exact hpos u ⟨hu.1, hu.2.le⟩
  have hxcont : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hycont : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  -- the slope of the curve increases along each branch
  let ρ : ℝ → ℝ := fun t => y₁ t / x₁ t
  have hρ : ∀ t, x₁ t ≠ 0 → HasDerivAt ρ ((y₂ t * x₁ t - y₁ t * x₂ t) / x₁ t ^ 2) t :=
    fun t ht => (hy₁ t).div (hx₁ t) ht
  have hρl : StrictMonoOn ρ (Ico l c) := strictMonoOn_of_deriv_pos (convex_Ico l c)
    (fun u hu => (hρ u (hneg u hu).ne).continuousAt.continuousWithinAt) fun u hu => by
      have hu' := interior_subset hu
      rw [(hρ u (hneg u hu').ne).deriv]
      exact div_pos (hN u ⟨hu'.1, hu'.2.le.trans hc.2.le⟩) (pow_two_pos_of_ne_zero (hneg u hu').ne)
  have hρr : StrictMonoOn ρ (Ioc c r) := strictMonoOn_of_deriv_pos (convex_Ioc c r)
    (fun u hu => (hρ u (hpos u hu).ne').continuousAt.continuousWithinAt) fun u hu => by
      have hu' := interior_subset hu
      rw [(hρ u (hpos u hu').ne').deriv]
      exact div_pos (hN u ⟨hc.1.le.trans hu'.1.le, hu'.2⟩)
        (pow_two_pos_of_ne_zero (hpos u hu').ne')
  -- two branches with the same ends have somewhere the same slope
  have hslope : ∀ s t, s < t → ((l ≤ s ∧ t ≤ c) ∨ (c ≤ s ∧ t ≤ r)) →
      ∃ u ∈ Ioo s t, y t - y s = ρ u * (x t - x s) := by
    intro s t hst hside
    obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope y y₁ hst hycont.continuousOn
      (fun v _ => hy v) x x₁ hxcont.continuousOn (fun v _ => hx v)
    have hne : x₁ u ≠ 0 := by
      rcases hside with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (hneg u ⟨h₁.trans hu.1.le, hu.2.trans_le h₂⟩).ne
      · exact (hpos u ⟨h₁.trans_lt hu.1, hu.2.le.trans h₂⟩).ne'
    exact ⟨u, hu, by simp only [ρ]; field_simp; linarith⟩
  -- a pair with equal coordinates lies on both branches
  have hsep : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → x s = x t → s < c ∧ c < t := by
    intro s hs t ht hst he
    constructor
    · by_contra h
      exact (hxr ⟨not_lt.1 h, hs.2⟩ ⟨(not_lt.1 h).trans hst.le, ht.2⟩ hst).ne he
    · by_contra h
      exact (hxl ⟨hs.1, hst.le.trans (not_lt.1 h)⟩ ⟨ht.1, not_lt.1 h⟩ hst).ne' he
  -- the partner on the left branch
  have hex : ∀ t ∈ Icc c r, ∃ s ∈ Icc l c, x s = x t := fun t ht => by
    have hle : x t ≤ x l := (hxr.monotoneOn ht ⟨hc.2.le, le_rfl⟩ ht.2).trans hlr
    have hge : x c ≤ x t := hxr.monotoneOn ⟨le_rfl, hc.2.le⟩ ht ht.1
    exact intermediate_value_Icc' hc.1.le hxcont.continuousOn ⟨hge, hle⟩
  choose! σ hσ hσx using hex
  have hσcont : ContinuousOn σ (Icc c r) := fun t ht => by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (eventually_mem_nhdsWithin.mono fun u hu => hσ u hu) fun s hs hcl => ?_
    refine hxl.injOn hs (hσ t ht) ((?_ : x s = x t).trans (hσx t ht).symm)
    have h₁ : MapClusterPt (x s) (𝓝[Icc c r] t) (x ∘ σ) := hcl.continuousAt_comp hxcont.continuousAt
    have h₂ : Tendsto (x ∘ σ) (𝓝[Icc c r] t) (𝓝 (x t)) :=
      (hxcont.continuousWithinAt.tendsto).congr' (eventually_mem_nhdsWithin.mono fun u hu =>
        (hσx u hu).symm)
    exact eq_of_nhds_neBot (h₁.clusterPt.mono h₂)
  let G : ℝ → ℝ := fun t => y t - y (σ t)
  have hG : ContinuousOn G (Icc c r) :=
    hycont.continuousOn.sub (hycont.comp_continuousOn hσcont)
  -- just after the turning point the one branch lies below the other
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hy₁ c).continuousAt.eventually (gt_mem_nhds hyc))
  obtain ⟨δ, hδ₀, hδ₁, hδ₂, hδ₃⟩ : ∃ δ, 0 < δ ∧ δ < ε ∧ l ≤ c - δ ∧ c + δ ≤ r :=
    ⟨min (ε / 2) (min (c - l) (r - c)), by simp [hε, hc.1, hc.2],
      lt_of_le_of_lt (min_le_left _ _) (by linarith),
      by linarith [(min_le_right (ε / 2) _).trans (min_le_left (c - l) (r - c))],
      by linarith [(min_le_right (ε / 2) _).trans (min_le_right (c - l) (r - c))]⟩
  have hyanti : StrictAntiOn y (Icc (c - δ) (c + δ)) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hycont.continuousOn fun u hu => by
      rw [(hy u).deriv]
      have hu' := interior_subset hu
      exact hball u (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hu'.1, hu'.2])
  obtain ⟨t₁, ht₁, hσt₁⟩ : ∃ t ∈ Ioc c (c + δ), σ t ∈ Icc (c - δ) c := by
    have hgt : x c < x (c - δ) := hxl ⟨hδ₂, by linarith⟩ ⟨hc.1.le, le_rfl⟩ (by linarith)
    have hev : ∀ᶠ t in 𝓝[>] c, x t < x (c - δ) ∧ t ∈ Ioc c (c + δ) :=
      (eventually_nhdsWithin_of_eventually_nhds
        (hxcont.continuousAt.eventually (gt_mem_nhds hgt))).and
        (Ioc_mem_nhdsGT (by linarith))
    obtain ⟨t, hxt, ht⟩ := hev.exists
    refine ⟨t, ht, not_lt.1 fun h => ?_, (hσ t ⟨ht.1.le, ht.2.trans hδ₃⟩).2⟩
    have := hxl (hσ t ⟨ht.1.le, ht.2.trans hδ₃⟩) ⟨hδ₂, by linarith⟩ h
    rw [hσx t ⟨ht.1.le, ht.2.trans hδ₃⟩] at this
    linarith
  have ht₁' : t₁ ∈ Icc c r := ⟨ht₁.1.le, ht₁.2.trans hδ₃⟩
  have hGneg : G t₁ < 0 := sub_neg.2 <| (hyanti ⟨by linarith, by linarith⟩
    ⟨by linarith [ht₁.1], ht₁.2⟩ ht₁.1).trans_le <|
    hyanti.antitoneOn ⟨hσt₁.1, by linarith [hσt₁.2]⟩ ⟨by linarith, by linarith⟩ hσt₁.2
  have hGpos : 0 < G r := sub_pos.2 (htop _ (hσ r ⟨hc.2.le, le_rfl⟩))
  obtain ⟨b, hb, hGb⟩ := intermediate_value_Icc ht₁'.2 (hG.mono (Icc_subset_Icc_left ht₁'.1))
    ⟨hGneg.le, hGpos.le⟩
  have hb' : b ∈ Ioc c r := ⟨ht₁.1.trans_le hb.1, hb.2⟩
  have hbm : b ∈ Icc c r := Ioc_subset_Icc_self hb'
  have hyb : y (σ b) = y b := (sub_eq_zero.1 hGb).symm
  have ha : σ b ∈ Ico l c := ⟨(hσ b hbm).1, (hσ b hbm).2.lt_of_ne fun h => by
    have := hxr ⟨le_rfl, hc.2.le⟩ hbm hb'.1
    rw [← hσx b hbm, h] at this
    exact lt_irrefl _ this⟩
  -- what the slope does at the first pair
  have hfirst : ∀ a b, l ≤ a → a < c → c < b → b ≤ r → x a = x b → y a = y b →
      ∃ η ∈ Ioo a c, ∃ ξ ∈ Ioo c b, ρ η = ρ ξ := by
    intro a b ha₀ ha₁ hb₀ hb₁ he hye
    obtain ⟨ξ, hξ, h₁⟩ := hslope c b hb₀ (Or.inr ⟨le_rfl, hb₁⟩)
    obtain ⟨η, hη, h₂⟩ := hslope a c ha₁ (Or.inl ⟨ha₀, le_rfl⟩)
    refine ⟨η, hη, ξ, hξ, mul_right_cancel₀ (sub_ne_zero.2 (?_ : x b ≠ x c)) ?_⟩
    · exact (hxr ⟨le_rfl, hc.2.le⟩ ⟨hb₀.le, hb₁⟩ hb₀).ne'
    · rw [he] at h₂
      linarith
  obtain ⟨η, hη, ξ, hξ, heq⟩ := hfirst (σ b) b ha.1 ha.2 hb'.1 hb'.2 (hσx b hbm) hyb
  refine ⟨σ b, b, ha, hb', hσx b hbm, hyb, ?_, ?_⟩
  · have h₁ := hρl ha ⟨ha.1.trans hη.1.le, hη.2⟩ hη.1
    have h₂ := hρr ⟨hξ.1, hξ.2.le.trans hb'.2⟩ hb' hξ.2
    have hlt : ρ (σ b) < ρ b := by rw [heq] at h₁; linarith
    simp only [ρ] at hlt
    rw [← sub_pos] at hlt
    rw [div_sub_div _ _ (hpos b hb').ne' (hneg _ ha).ne] at hlt
    have hden : x₁ b * x₁ (σ b) < 0 := mul_neg_of_pos_of_neg (hpos b hb') (hneg _ ha)
    rw [div_pos_iff] at hlt
    rcases hlt with h' | h' <;> linarith [h'.1, h'.2]
  · -- two pairs would need the slopes to agree again further out
    have hno : ∀ a₁ b₁ a₂ b₂, l ≤ a₂ → a₂ < a₁ → a₁ < c → c < b₁ → b₁ < b₂ → b₂ ≤ r →
        x a₁ = x b₁ → y a₁ = y b₁ → x a₂ = x b₂ → y a₂ = y b₂ → False := by
      intro a₁ b₁ a₂ b₂ h0 h1 h2 h3 h4 h5 e1 f1 e2 f2
      obtain ⟨η₁, hη₁, ξ₁, hξ₁, heq₁⟩ := hfirst a₁ b₁ (by linarith) h2 h3 (by linarith) e1 f1
      obtain ⟨ξ₂, hξ₂, g1⟩ := hslope b₁ b₂ h4 (Or.inr ⟨h3.le, h5⟩)
      obtain ⟨η₂, hη₂, g2⟩ := hslope a₂ a₁ h1 (Or.inl ⟨h0, h2.le⟩)
      have hne : x b₂ - x b₁ ≠ 0 :=
        sub_ne_zero.2 (hxr ⟨h3.le, by linarith⟩ ⟨by linarith, h5⟩ h4).ne'
      have heq₂ : ρ η₂ = ρ ξ₂ := mul_right_cancel₀ hne (by rw [e1, e2, f1, f2] at g2; linarith)
      have l₁ := hρr ⟨hξ₁.1, by linarith [hξ₁.2]⟩
        ⟨by linarith [hξ₂.1], by linarith [hξ₂.2]⟩ (hξ₁.2.trans hξ₂.1)
      have l₂ := hρl ⟨by linarith [hη₂.1], by linarith [hη₂.2]⟩
        ⟨by linarith [hη₁.1], hη₁.2⟩ (hη₂.2.trans hη₁.1)
      linarith
    intro s hs t ht hst he hye
    obtain ⟨hs', ht'⟩ := hsep s hs t ht hst he
    have hmemt : t ∈ Icc c r := ⟨ht'.le, ht.2⟩
    rcases lt_trichotomy t b with h | rfl | h
    · have hxlt : x t < x b := hxr hmemt hbm h
      have hσlt : σ b < s := by
        by_contra hh
        have := hxl.antitoneOn ⟨hs.1, hs'.le⟩ ⟨ha.1, ha.2.le⟩ (not_lt.1 hh)
        rw [hσx b hbm, he] at this
        linarith
      exact (hno s t (σ b) b ha.1 hσlt hs' ht' h hb'.2 he hye (hσx b hbm) hyb).elim
    · exact ⟨hxl.injOn ⟨hs.1, hs'.le⟩ (hσ t hbm) (he.trans (hσx t hbm).symm), rfl⟩
    · have hxlt : x b < x t := hxr hbm hmemt h
      have hσlt : s < σ b := by
        by_contra hh
        have := hxl.antitoneOn ⟨ha.1, ha.2.le⟩ ⟨hs.1, hs'.le⟩ (not_lt.1 hh)
        rw [hσx b hbm, he] at this
        linarith
      exact (hno (σ b) b s t hs.1 hσlt ha.2 hb'.1 h ht.2 (hσx b hbm) hyb he hye).elim

end OneCurve

/-- A derivative with at most one zero, positive elsewhere, makes a function injective. -/
lemma strictMonoOn_of_deriv_pos_off {l c r : ℝ} {g g₁ : ℝ → ℝ} (hc : c ∈ Icc l r)
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hpos : ∀ t ∈ Icc l r, t ≠ c → 0 < g₁ t) :
    StrictMonoOn g (Icc l r) := by
  rw [← Icc_union_Icc_eq_Icc hc.1 hc.2]
  refine StrictMonoOn.union (strictMonoOn_of_deriv_pos (convex_Icc l c)
    (fun u _ => (hg u).continuousAt.continuousWithinAt) fun u hu => ?_)
    (strictMonoOn_of_deriv_pos (convex_Icc c r)
    (fun u _ => (hg u).continuousAt.continuousWithinAt) fun u hu => ?_)
    (isGreatest_Icc hc.1) (isLeast_Icc hc.2)
  all_goals rw [(hg u).deriv]; rw [interior_Icc] at hu
  · exact hpos u ⟨hu.1.le, hu.2.le.trans hc.2⟩ hu.2.ne
  · exact hpos u ⟨hc.1.trans hu.1.le, hu.2.le⟩ hu.1.ne'

lemma hasDerivAt_clm_param {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × ℝ → E} (hg : ContDiff ℝ ∞ g)
    (L : E →L[ℝ] F) (τ t : ℝ) :
    HasDerivAt (fun s => L (g (τ, s))) (L (partialParam g (τ, t))) t :=
  L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_param (hg.differentiable (by simp) _))

lemma eq_zero_of_clm_eq_zero {a v : ℝ × ℝ} (ha : a ≠ 0) (h₁ : a.1 * v.1 + a.2 * v.2 = 0)
    (h₂ : a.1 * v.2 - a.2 * v.1 = 0) : v = 0 := by
  have hpos : 0 < a.1 ^ 2 + a.2 ^ 2 := by
    rcases not_and_or.1 (fun h : a.1 = 0 ∧ a.2 = 0 => ha (Prod.ext h.1 h.2)) with h | h <;>
      positivity
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_left hpos.ne')
    ((mul_eq_zero.1 ?_).resolve_left hpos.ne')
  · linear_combination a.1 * h₁ - a.2 * h₂
  · linear_combination a.2 * h₁ + a.1 * h₂

lemma pos_of_quadratic_le {m b e u v : ℝ} (hm : 0 < m) (h : b + e * u + m / 2 * u ^ 2 ≤ v)
    (he : e ^ 2 < 2 * m * b) : 0 < v := by
  by_contra hv
  nlinarith [sq_nonneg (m * u + e), mul_le_mul_of_nonneg_left h hm.le]

/-- The slope increases on both branches next to a turning point where the curve falls. -/
lemma slope_deriv_pos {l c r m : ℝ} {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℝ → ℝ}
    (hx₁ : ∀ t, HasDerivAt x₁ (x₂ t) t) (hx₂ : ∀ t, HasDerivAt x₂ (x₃ t) t)
    (hx₃ : ∀ t, HasDerivAt x₃ (x₄ t) t)
    (hy₁ : ∀ t, HasDerivAt y₁ (y₂ t) t) (hy₂ : ∀ t, HasDerivAt y₂ (y₃ t) t)
    (hy₃ : ∀ t, HasDerivAt y₃ (y₄ t) t) (hc : c ∈ Icc l r) (hxc : x₁ c = 0) (hyc : y₁ c < 0)
    (hm : 0 < m) (hbnd : ∀ t ∈ Icc l r,
      m ≤ y₄ t * x₁ t + y₃ t * x₂ t - y₂ t * x₃ t - y₁ t * x₄ t)
    (hpinch : -y₁ c * x₃ c ^ 2 < 2 * m * x₂ c) :
    ∀ t ∈ Icc l r, 0 < y₂ t * x₁ t - y₁ t * x₂ t := by
  intro t ht
  let N : ℝ → ℝ := fun t => y₂ t * x₁ t - y₁ t * x₂ t
  let N₁ : ℝ → ℝ := fun t => y₃ t * x₁ t - y₁ t * x₃ t
  have hN : ∀ t, HasDerivAt N (N₁ t) t := fun t => by
    refine (((hy₂ t).mul (hx₁ t)).sub ((hy₁ t).mul (hx₂ t))).congr_deriv ?_
    simp only [N₁]
    ring
  have hN₁ : ∀ t, HasDerivAt N₁ (y₄ t * x₁ t + y₃ t * x₂ t - y₂ t * x₃ t - y₁ t * x₄ t) t :=
    fun t => by
      refine (((hy₃ t).mul (hx₁ t)).sub ((hy₁ t).mul (hx₃ t))).congr_deriv ?_
      ring
  have h := le_of_le_secondDeriv hc (fun u _ => hN u) (fun u _ => hN₁ u) hbnd ht
  simp only [N, N₁, hxc, mul_zero, zero_sub] at h
  have hp := mul_lt_mul_of_pos_left hpinch (neg_pos.2 hyc)
  exact pos_of_quadratic_le hm h (by linarith)

/-- Just before a turning point the coordinate is higher than at it. -/
lemma lt_of_turning {l c : ℝ} {x x₁ x₂ : ℝ → ℝ} (hlc : l < c)
    (hx : ∀ t, HasDerivAt x (x₁ t) t) (hx₁ : ∀ t, HasDerivAt x₁ (x₂ t) t) (hc : x₁ c = 0)
    (hpos : ∀ t ∈ Icc l c, 0 < x₂ t) : x c < x l := by
  have hm : StrictMonoOn x₁ (Icc l c) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u _ => (hx₁ u).continuousAt.continuousWithinAt) fun u hu => by
      rw [(hx₁ u).deriv]
      exact hpos u (interior_subset hu)
  refine strictAntiOn_of_deriv_neg (convex_Icc l c)
    (fun u _ => (hx u).continuousAt.continuousWithinAt) (fun u hu => ?_) ⟨le_rfl, hlc.le⟩
    ⟨hlc.le, le_rfl⟩ hlc
  rw [(hx u).deriv]
  rw [interior_Icc] at hu
  exact hc ▸ hm ⟨hu.1.le, hu.2.le⟩ ⟨hlc.le, le_rfl⟩ hu.2

/-- Near a cusp that the time unfolds, the side in time with a self-meeting is that where the
time difference has the sign opposite to the product of the two determinants of the cusp, and at
the meeting the two velocities turn against the first of them. -/
theorem exists_cusp_unfolding_signed {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {τ₀ t₀ : ℝ}
    {a : ℝ × ℝ} {d e : ℝ} (ha : a = partialParam (partialParam f) (τ₀, t₀))
    (h₁ : partialParam f (τ₀, t₀) = 0)
    (hd : d = a.1 * (partialParam (partialParam (partialParam f)) (τ₀, t₀)).2 -
      a.2 * (partialParam (partialParam (partialParam f)) (τ₀, t₀)).1)
    (he : e = a.1 * (partialTime (partialParam f) (τ₀, t₀)).2 -
      a.2 * (partialTime (partialParam f) (τ₀, t₀)).1)
    (h₃ : d ≠ 0) (hτ : e ≠ 0) :
    ∀ ε > 0, ∃ l r : ℝ, t₀ - ε ≤ l ∧ l < t₀ ∧ t₀ < r ∧ r ≤ t₀ + ε ∧ ∀ᶠ τ in 𝓝 τ₀,
      (0 ≤ d * e * (τ - τ₀) → InjOn (fun t => f (τ, t)) (Icc l r)) ∧
      (τ ≠ τ₀ → ∀ t ∈ Icc l r, partialParam f (τ, t) ≠ 0) ∧
      (d * e * (τ - τ₀) < 0 → ∃ u v, l ≤ u ∧ u < v ∧ v ≤ r ∧ f (τ, u) = f (τ, v) ∧
        d * ((partialParam f (τ, u)).1 * (partialParam f (τ, v)).2 -
          (partialParam f (τ, u)).2 * (partialParam f (τ, v)).1) < 0 ∧
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → f (τ, s) = f (τ, t) → s = u ∧ t = v) := by
  subst hd he
  intro ε₀ hε₀
  have ha0 : a ≠ 0 := fun h => h₃ (by simp [h])
  set f₁ := partialParam f
  set f₂ := partialParam f₁
  set f₃ := partialParam f₂
  set f₄ := partialParam f₃
  have hf₁ : ContDiff ℝ ∞ f₁ := contDiff_partialParam hf
  have hf₂ : ContDiff ℝ ∞ f₂ := contDiff_partialParam hf₁
  have hf₃ : ContDiff ℝ ∞ f₃ := contDiff_partialParam hf₂
  have hf₄ : ContDiff ℝ ∞ f₄ := contDiff_partialParam hf₃
  set σ := a.1 * (f₃ (τ₀, t₀)).2 - a.2 * (f₃ (τ₀, t₀)).1 with hσdef
  have hσ : 0 < σ * (a.1 * (f₃ (τ₀, t₀)).2 - a.2 * (f₃ (τ₀, t₀)).1) := mul_self_pos.2 h₃
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  -- coordinates along and across the axis of the cusp
  let X : ℝ × ℝ →L[ℝ] ℝ :=
    a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let Y : ℝ × ℝ →L[ℝ] ℝ :=
    σ • (a.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - a.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hX : ∀ v, X v = a.1 * v.1 + a.2 * v.2 := fun v => by simp [X]
  have hY : ∀ v, Y v = σ * (a.1 * v.2 - a.2 * v.1) := fun v => by simp [Y]
  have hXY : ∀ v, X v = 0 → Y v = 0 → v = 0 := fun v e₁ e₂ => eq_zero_of_clm_eq_zero ha0
    (hX v ▸ e₁) ((mul_eq_zero.1 (hY v ▸ e₂)).resolve_left hσ0)
  have hXa : 0 < X a := by
    rw [hX]
    rcases not_and_or.1 (fun h : a.1 = 0 ∧ a.2 = 0 => ha0 (Prod.ext h.1 h.2)) with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a.2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg a.1]
  have hYa : Y a = 0 := by rw [hY]; ring
  -- the turning point of the coordinate along the axis
  let g : ℝ × ℝ → ℝ := fun q => X (f₁ q)
  have hg : ContDiffAt ℝ ∞ g (τ₀, t₀) := (X.contDiff.comp hf₁).contDiffAt
  have hgt : partialParam g (τ₀, t₀) = X a := by
    rw [ha]
    exact partialParam_clm X (hf₁.differentiable (by simp) _)
  have hinv : (fderiv ℝ g (τ₀, t₀) ∘L .inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (X a) hXa.ne'), by
      ext
      simp [← hgt, partialParam]⟩
  set c := hg.implicitFunction (by simp) hinv
  have hc₀ : c τ₀ = t₀ := hg.implicitFunction_apply_self (by simp) hinv
  have hceq : ∀ᶠ τ in 𝓝 τ₀, X (f₁ (τ, c τ)) = 0 :=
    (hg.eventually_apply_implicitFunction (by simp) hinv).mono fun τ h =>
      h.trans (by simp [g, h₁])
  have hcd : HasDerivAt c (deriv c τ₀) τ₀ :=
    ((hg.contDiffAt_implicitFunction (by simp) hinv).differentiableAt (by simp)).hasDerivAt
  -- the speed across the axis at the turning point and its slope
  let β : ℝ → ℝ := fun τ => Y (f₁ (τ, c τ))
  let η : ℝ → ℝ := fun τ => Y (f₂ (τ, c τ))
  set κ := Y (partialTime f₁ (τ₀, t₀)) with hκdef
  have hκ : κ ≠ 0 := by rw [hκdef, hY]; exact mul_ne_zero hσ0 hτ
  rw [← hY, ← hκdef]
  have hβ₀ : β τ₀ = 0 := by simp [β, hc₀, h₁]
  have hη₀ : η τ₀ = 0 := by
    simp only [η, hc₀]
    exact ha ▸ hYa
  have hβd : HasDerivAt β κ τ₀ := by
    refine (Y.hasFDerivAt.comp_hasDerivAt τ₀
      (hasDerivAt_along hcd (hf₁.differentiable (by simp) _))).congr_deriv ?_
    rw [hc₀, map_add, map_smul, show Y (partialParam f₁ (τ₀, t₀)) = 0 by
      show Y (f₂ (τ₀, t₀)) = 0
      rw [← ha]; exact hYa]
    simp [κ]
  obtain ⟨C, hC, hη⟩ : ∃ C > 0, ∀ᶠ τ in 𝓝 τ₀, |η τ| ≤ C * |τ - τ₀| := by
    have hd : DifferentiableAt ℝ η τ₀ := (Y.hasFDerivAt.comp_hasDerivAt τ₀
      (hasDerivAt_along hcd (hf₂.differentiable (by simp) _))).differentiableAt
    obtain ⟨C, hC, hev⟩ := hd.isBigO_sub.exists_pos
    exact ⟨C, hC, hev.bound.mono fun τ h => by simpa [hη₀] using h⟩
  have hβ : ∀ᶠ τ in 𝓝 τ₀, |β τ - (τ - τ₀) * κ| ≤ |κ| / 2 * |τ - τ₀| :=
    ((hasDerivAt_iff_isLittleO.1 hβd).def (by positivity : 0 < |κ| / 2)).mono fun τ h => by
      simpa [hβ₀] using h
  -- bounds near the cusp
  set k := Y (f₃ (τ₀, t₀)) / 2 with hkdef
  have hk : 0 < k := by rw [hkdef, hY]; linarith
  let N'' : ℝ × ℝ → ℝ := fun q => Y (f₄ q) * X (f₁ q) + Y (f₃ q) * X (f₂ q) -
    Y (f₂ q) * X (f₃ q) - Y (f₁ q) * X (f₄ q)
  have hN₀ : N'' (τ₀, t₀) = 2 * k * X a := by
    have e : f₂ (τ₀, t₀) = a := ha.symm
    simp only [N'', h₁, e, hYa, map_zero, k]
    ring
  have hYc : ∀ {h : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ h → Continuous fun q => Y (h q) :=
    fun hh => Y.continuous.comp hh.continuous
  have hXc : ∀ {h : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ h → Continuous fun q => X (h q) :=
    fun hh => X.continuous.comp hh.continuous
  have hN''c : Continuous N'' := ((((hYc hf₄).mul (hXc hf₁)).add ((hYc hf₃).mul (hXc hf₂))).sub
    ((hYc hf₂).mul (hXc hf₃))).sub ((hYc hf₁).mul (hXc hf₄))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (show ∀ᶠ q in 𝓝 (τ₀, t₀), k ≤ Y (f₃ q) ∧ 0 < X (f₂ q) ∧ k * X a ≤ N'' q from
      ((hYc hf₃).continuousAt.eventually (eventually_ge_nhds (by simp only [k]; linarith))).and
      (((hXc hf₂).continuousAt.eventually (lt_mem_nhds (ha ▸ hXa : 0 < X (f₂ (τ₀, t₀))))).and
      (hN''c.continuousAt.eventually (eventually_ge_nhds (by rw [hN₀]; nlinarith)))))
  obtain ⟨ε, hε, hεε, hεε₁⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε < ε₁ :=
    ⟨min ε₀ (ε₁ / 2), lt_min hε₀ (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  set l := t₀ - ε
  have hx : ∀ τ t, HasDerivAt (fun s => X (f (τ, s))) (X (f₁ (τ, t))) t :=
    hasDerivAt_clm_param hf X
  have hx₁ : ∀ τ t, HasDerivAt (fun s => X (f₁ (τ, s))) (X (f₂ (τ, t))) t :=
    hasDerivAt_clm_param hf₁ X
  have hx₂ : ∀ τ t, HasDerivAt (fun s => X (f₂ (τ, s))) (X (f₃ (τ, t))) t :=
    hasDerivAt_clm_param hf₂ X
  have hx₃ : ∀ τ t, HasDerivAt (fun s => X (f₃ (τ, s))) (X (f₄ (τ, t))) t :=
    hasDerivAt_clm_param hf₃ X
  have hy : ∀ τ t, HasDerivAt (fun s => Y (f (τ, s))) (Y (f₁ (τ, t))) t :=
    hasDerivAt_clm_param hf Y
  have hy₁ : ∀ τ t, HasDerivAt (fun s => Y (f₁ (τ, s))) (Y (f₂ (τ, t))) t :=
    hasDerivAt_clm_param hf₁ Y
  have hy₂ : ∀ τ t, HasDerivAt (fun s => Y (f₂ (τ, s))) (Y (f₃ (τ, t))) t :=
    hasDerivAt_clm_param hf₂ Y
  have hy₃ : ∀ τ t, HasDerivAt (fun s => Y (f₃ (τ, s))) (Y (f₄ (τ, t))) t :=
    hasDerivAt_clm_param hf₃ Y
  have hτ₀ball : ∀ t, |t - t₀| ≤ ε → (τ₀, t) ∈ Metric.ball (τ₀, t₀) ε₁ := fun t ht => by
    simpa [← ball_prod_same, hε₁, Real.dist_eq] using ht.trans_lt hεε₁
  -- the other end of the window
  have hxl : X (f (τ₀, t₀)) < X (f (τ₀, l)) := by
    refine lt_of_turning (by simp [l, hε]) (hx τ₀) (hx₁ τ₀) (by simp [h₁]) fun u hu =>
      (hball _ (hτ₀ball u ?_)).2.1
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  obtain ⟨r, hr₁, hr₂, hr₃⟩ : ∃ r, t₀ < r ∧ r ≤ t₀ + ε ∧ X (f (τ₀, r)) < X (f (τ₀, l)) := by
    have hev : ∀ᶠ t in 𝓝[>] t₀, X (f (τ₀, t)) < X (f (τ₀, l)) ∧ t ∈ Ioc t₀ (t₀ + ε) :=
      (eventually_nhdsWithin_of_eventually_nhds
        (((hx τ₀ t₀).continuousAt).eventually (gt_mem_nhds hxl))).and
        (Ioc_mem_nhdsGT (by linarith))
    obtain ⟨r, h₁, h₂⟩ := hev.exists
    exact ⟨r, h₂.1, h₂.2, h₁⟩
  have hbnd : ∀ᶠ τ in 𝓝 τ₀, ∀ t ∈ Icc l r,
      k ≤ Y (f₃ (τ, t)) ∧ 0 < X (f₂ (τ, t)) ∧ k * X a ≤ N'' (τ, t) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hτ₀ball t (by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]))) hball
  -- at the cusp time the coordinate across the axis increases
  have hmono₀ : StrictMonoOn (fun t => Y (f (τ₀, t))) (Icc l r) := by
    have hm : t₀ ∈ Icc l r := ⟨by simp [l, hε.le], hr₁.le⟩
    refine strictMonoOn_of_deriv_pos_off hm (hy τ₀) fun t ht hne => ?_
    have := le_of_le_secondDeriv hm (fun u _ => hy₁ τ₀ u) (fun u _ => hy₂ τ₀ u)
      (fun u hu => (hbnd.self_of_nhds u hu).1) ht
    rw [h₁, show f₂ (τ₀, t₀) = a from ha.symm, hYa, map_zero] at this
    nlinarith [pow_two_pos_of_ne_zero (sub_ne_zero.2 hne)]
  have hgap : Y (f (τ₀, t₀)) < Y (f (τ₀, r)) :=
    hmono₀ ⟨by simp [l, hε.le], hr₁.le⟩ ⟨by linarith, le_rfl⟩ hr₁
  have hclose : ∀ᶠ τ in 𝓝 τ₀, ∀ s ∈ Icc l r,
      |Y (f (τ, s)) - Y (f (τ₀, s))| < (Y (f (τ₀, r)) - Y (f (τ₀, t₀))) / 4 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hcont : Continuous fun z : ℝ × ℝ => |Y (f (z.1, z.2)) - Y (f (τ₀, z.2))| :=
      (((hYc hf).comp (continuous_fst.prodMk continuous_snd)).sub
        ((hYc hf).comp (continuous_const.prodMk continuous_snd))).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simp; linarith))
  have hcc : ContinuousAt c τ₀ := hcd.continuousAt
  have hqc : ContinuousAt (fun τ => (τ, c τ)) τ₀ := continuousAt_id.prodMk hcc
  have hβc : Tendsto β (𝓝 τ₀) (𝓝 0) := hβ₀ ▸ hβd.continuousAt.tendsto
  refine ⟨l, r, by simp only [l]; linarith, by simp [l, hε], hr₁, by linarith, ?_⟩
  have hsmall : ∀ᶠ τ in 𝓝 τ₀, C ^ 2 * |τ - τ₀| < k * |κ| := by
    have : Tendsto (fun τ => C ^ 2 * |τ - τ₀|) (𝓝 τ₀) (𝓝 (C ^ 2 * |τ₀ - τ₀|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto τ₀
    exact this.eventually (gt_mem_nhds (by simp; positivity))
  have hpinch : ∀ᶠ τ in 𝓝 τ₀,
      -β τ * X (f₃ (τ, c τ)) ^ 2 < 2 * (k * X a) * X (f₂ (τ, c τ)) := by
    have h₃c : Tendsto (fun τ => -β τ * X (f₃ (τ, c τ)) ^ 2) (𝓝 τ₀) (𝓝 0) := by
      simpa using hβc.neg.mul (((hXc hf₃).continuousAt.comp hqc).tendsto.pow 2)
    have h₂c : Tendsto (fun τ => 2 * (k * X a) * X (f₂ (τ, c τ))) (𝓝 τ₀)
        (𝓝 (2 * (k * X a) * X (f₂ (τ₀, c τ₀)))) :=
      ((hXc hf₂).continuousAt.comp hqc).tendsto.const_mul _
    refine h₃c.eventually_lt h₂c ?_
    rw [hc₀, show f₂ (τ₀, t₀) = a from ha.symm]
    positivity
  have hcmem : ∀ᶠ τ in 𝓝 τ₀, c τ ∈ Ioo l r :=
    hcc.eventually (isOpen_Ioo.mem_nhds ⟨by simp [l, hc₀, hε], by simpa [hc₀] using hr₁⟩)
  have hxlr : ∀ᶠ τ in 𝓝 τ₀, X (f (τ, r)) < X (f (τ, l)) :=
    Filter.Tendsto.eventually_lt ((hXc hf).continuousAt.comp (continuousAt_id.prodMk
      continuousAt_const)).tendsto ((hXc hf).continuousAt.comp (continuousAt_id.prodMk
      continuousAt_const)).tendsto hr₃
  have hcy : ∀ᶠ τ in 𝓝 τ₀,
      Y (f (τ₀, c τ)) < Y (f (τ₀, t₀)) + (Y (f (τ₀, r)) - Y (f (τ₀, t₀))) / 4 :=
    ((hYc hf).continuousAt.comp (continuousAt_const.prodMk hcc)).eventually
      (gt_mem_nhds (by simp [hc₀]; linarith))
  filter_upwards [hceq, hη, hβ, hbnd, hclose, hsmall, hpinch, hcmem, hxlr, hcy] with
    τ hceq hη hβ hbnd hclose hsmall hpinch hcmem hxlr hcy
  have hcm : c τ ∈ Icc l r := Ioo_subset_Icc_self hcmem
  have hy₁low : ∀ t ∈ Icc l r,
      β τ + η τ * (t - c τ) + k / 2 * (t - c τ) ^ 2 ≤ Y (f₁ (τ, t)) := fun t ht =>
    le_of_le_secondDeriv hcm (fun u _ => hy₁ τ u) (fun u _ => hy₂ τ u)
      (fun u hu => (hbnd u hu).1) ht
  have hxpos : ∀ t ∈ Icc l r, 0 < X (f₂ (τ, t)) := fun t ht => (hbnd t ht).2.1
  have hposside : 0 < κ * (τ - τ₀) → ∀ t ∈ Icc l r, 0 < Y (f₁ (τ, t)) := by
    intro hside t ht
    have hd : |κ| * |τ - τ₀| = κ * (τ - τ₀) := by rw [← abs_mul, abs_of_pos hside]
    have hβlow : |κ| * |τ - τ₀| ≤ 2 * β τ := by
      have := (abs_le.1 hβ).1
      linarith
    have hΔ : 0 < |τ - τ₀| := abs_pos.2 (right_ne_zero_of_mul hside.ne')
    have hη2 : η τ ^ 2 < k * (|κ| * |τ - τ₀|) :=
      calc η τ ^ 2 = |η τ| ^ 2 := (sq_abs _).symm
        _ ≤ (C * |τ - τ₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hη 2
        _ = C ^ 2 * |τ - τ₀| * |τ - τ₀| := by ring
        _ < k * |κ| * |τ - τ₀| := mul_lt_mul_of_pos_right hsmall hΔ
        _ = k * (|κ| * |τ - τ₀|) := by ring
    have := hy₁low t ht
    refine pos_of_quadratic_le hk this (hη2.trans_le ?_)
    calc k * (|κ| * |τ - τ₀|) ≤ k * (2 * β τ) := mul_le_mul_of_nonneg_left hβlow hk.le
      _ = 2 * k * β τ := by ring
  refine ⟨fun hside => ?_, fun hne t ht h0 => ?_, fun hside => ?_⟩
  · have hm : StrictMonoOn (fun t => Y (f (τ, t))) (Icc l r) := by
      rcases hside.eq_or_lt with h | h
      · obtain rfl : τ = τ₀ :=
          sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hκ)
        exact hmono₀
      · exact strictMonoOn_of_deriv_pos (convex_Icc l r)
          (fun u _ => (hy τ u).continuousAt.continuousWithinAt) fun u hu => by
            rw [(hy τ u).deriv]
            exact hposside h u (interior_subset hu)
    exact fun u hu v hv he => hm.injOn hu hv (congrArg Y he)
  · have hxm : StrictMonoOn (fun s => X (f₁ (τ, s))) (Icc l r) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u _ => (hx₁ τ u).continuousAt.continuousWithinAt) fun u hu => by
          rw [(hx₁ τ u).deriv]
          exact hxpos u (interior_subset hu)
    obtain rfl : t = c τ := hxm.injOn ht hcm (by simp [h0, hceq])
    have : β τ = 0 := by simp [β, h0]
    rw [this, zero_sub, abs_neg, abs_mul] at hβ
    have := mul_pos (abs_pos.2 (sub_ne_zero.2 hne)) (abs_pos.2 hκ)
    linarith
  · have hβneg : β τ < 0 := by
      have hd : |κ| * |τ - τ₀| = -(κ * (τ - τ₀)) := by rw [← abs_mul, abs_of_neg hside]
      have := (abs_le.1 hβ).2
      linarith
    have hNpos := slope_deriv_pos (hx₁ τ) (hx₂ τ) (hx₃ τ) (hy₁ τ) (hy₂ τ) (hy₃ τ) hcm hceq hβneg
      (mul_pos hk hXa) (fun u hu => (hbnd u hu).2.2) hpinch
    obtain ⟨u, v, hu, hv, hxe, hye, hcross, huniq⟩ := existsUnique_self_crossing hcmem (hx τ)
      (hx₁ τ) (hy τ) (hy₁ τ) hxpos hceq hNpos hβneg hxlr.le (fun s hs => by
        have h₁' := (abs_lt.1 (hclose s ⟨hs.1, hs.2.trans hcm.2⟩)).2
        have h₂' := (abs_lt.1 (hclose r ⟨hcm.1.trans hcm.2, le_rfl⟩)).1
        have h₃' : Y (f (τ₀, s)) ≤ Y (f (τ₀, c τ)) :=
          hmono₀.monotoneOn ⟨hs.1, hs.2.trans hcm.2⟩ hcm hs.2
        linarith)
    have hcomb : ∀ p q : ℝ × ℝ, X p = X q → Y p = Y q → p = q := fun p q e₁ e₂ =>
      sub_eq_zero.1 (hXY _ (by rw [map_sub, e₁, sub_self]) (by rw [map_sub, e₂, sub_self]))
    refine ⟨u, v, hu.1, hu.2.trans hv.1, hv.2, hcomb _ _ hxe hye, ?_,
      fun s hs t ht hst he => huniq s hs t ht hst (congrArg X he) (congrArg Y he)⟩
    rw [hX, hX, hY, hY] at hcross
    refine neg_of_mul_neg_right (a := a.1 ^ 2 + a.2 ^ 2) (lt_of_eq_of_lt ?_ hcross) (by positivity)
    ring

/-- Near a cusp that the time unfolds, there is on one side in time no self-meeting, and on the
other exactly one, a transversal one; the curve is immersed at all other times. -/
theorem exists_cusp_unfolding {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {τ₀ t₀ : ℝ} {a : ℝ × ℝ}
    (ha : a = partialParam (partialParam f) (τ₀, t₀))
    (h₁ : partialParam f (τ₀, t₀) = 0)
    (h₃ : a.1 * (partialParam (partialParam (partialParam f)) (τ₀, t₀)).2 -
      a.2 * (partialParam (partialParam (partialParam f)) (τ₀, t₀)).1 ≠ 0)
    (hτ : a.1 * (partialTime (partialParam f) (τ₀, t₀)).2 -
      a.2 * (partialTime (partialParam f) (τ₀, t₀)).1 ≠ 0) :
    ∀ ε > 0, ∃ l r κ : ℝ, t₀ - ε ≤ l ∧ l < t₀ ∧ t₀ < r ∧ r ≤ t₀ + ε ∧ κ ≠ 0 ∧ ∀ᶠ τ in 𝓝 τ₀,
      (0 ≤ κ * (τ - τ₀) → InjOn (fun t => f (τ, t)) (Icc l r)) ∧
      (τ ≠ τ₀ → ∀ t ∈ Icc l r, partialParam f (τ, t) ≠ 0) ∧
      (κ * (τ - τ₀) < 0 → ∃ u v, l ≤ u ∧ u < v ∧ v ≤ r ∧ f (τ, u) = f (τ, v) ∧
        (partialParam f (τ, u)).1 * (partialParam f (τ, v)).2 -
          (partialParam f (τ, u)).2 * (partialParam f (τ, v)).1 ≠ 0 ∧
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → f (τ, s) = f (τ, t) → s = u ∧ t = v) := fun ε hε => by
  obtain ⟨l, r, hl, hl', hr', hr, hev⟩ := exists_cusp_unfolding_signed hf ha h₁ rfl rfl h₃ hτ ε hε
  refine ⟨l, r, _, hl, hl', hr', hr, mul_ne_zero h₃ hτ, hev.mono fun τ h => ⟨h.1, h.2.1,
    fun hs => ?_⟩⟩
  obtain ⟨u, v, hlu, huv, hvr, heq, hx, huniq⟩ := h.2.2 hs
  exact ⟨u, v, hlu, huv, hvr, heq, right_ne_zero_of_mul hx.ne, huniq⟩

end Canon
