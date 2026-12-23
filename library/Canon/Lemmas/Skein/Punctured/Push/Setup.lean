/-
The tubes of two lifted curves with a window.
-/
import Canon.Lemmas.Skein.Punctured.Push.Basic
import Canon.Lemmas.Skein.Punctured.Push.Field
import Canon.Lemmas.Skein.Punctured.Push.Tube
import Canon.Lemmas.Skein.Punctured.Transverse
import Canon.Lemmas.Skein.Punctured.WallParams

/-!
# The tubes of two curves with a window

Two lifted simple closed curves with a window have transverse fields equal to the direction of
the window near the common point, and tubes along these fields which meet only inside the
window.

## Main results

* `Skein.Punctured.IsWindow.exists_abs_sub_intCast_lt`: points of two curves with a window which
  are close modulo the lattice have parameters close to the integers.
* `Skein.Punctured.exists_isPushSetup_of_isWindow`: the tubes of two curves with a window.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- **The curves of a window are apart away from the common point.**  For two lifted simple
closed curves `d₁`, `d₂` with a window and `δ > 0` there is `r > 0` such that the points `d₁ s`
and `d₂ t` are at a distance less than `r` modulo the lattice only if `t` is at a distance less
than `δ` from an integer. -/
theorem IsWindow.exists_abs_sub_intCast_lt {d₁ d₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} {e : ℝ × ℝ}
    {f : ℝ → ℝ} {δ₀ : ℝ} (hW : IsWindow d₁ d₂ e f δ₀) (hd₁ : IsPLoop d₁ w₁)
    (hd₂ : IsPLoop d₂ w₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s t, ∀ m ∈ lattice, ‖d₁ s - d₂ t - m‖ < r → ∃ l : ℤ, |t - l| < δ := by
  have hcont : Continuous fun p : ℝ × ℝ =>
      Metric.infDist (d₁ p.2 - d₂ p.1) (lattice : Set (ℝ × ℝ)) :=
    (Metric.continuous_infDist_pt _).comp
      ((hd₁.1.continuous.comp continuous_snd).sub (hd₂.1.continuous.comp continuous_fst))
  -- away from the integers the second curve does not meet the first modulo the lattice
  have hpos : ∀ p ∈ Icc δ (1 - δ) ×ˢ Icc (0 : ℝ) 1,
      0 < Metric.infDist (d₁ p.2 - d₂ p.1) (lattice : Set (ℝ × ℝ)) := by
    rintro ⟨t, s⟩ ⟨ht, -⟩
    refine (StraightMove.isClosed_lattice.notMem_iff_infDist_pos ⟨0, lattice.zero_mem⟩).1 fun hmem => ?_
    obtain ⟨-, k, hk⟩ := hW.unique s t hmem
    have h1 : (0 : ℝ) < k := hk ▸ hδ.trans_le ht.1
    have h2 : (k : ℝ) < 1 := hk ▸ ht.2.trans_lt (by linarith)
    have h3 : 0 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  obtain ⟨r, hr, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    hcont.continuousOn hpos
  refine ⟨r, hr, fun s t m hm hlt => ?_⟩
  by_contra hl
  have hl' : ∀ l : ℤ, δ ≤ |t - l| := fun l => not_lt.1 fun h => hl ⟨l, h⟩
  -- so the fractional part of `t` is in `[δ, 1 - δ]`
  have ht : Int.fract t ∈ Icc δ (1 - δ) := by
    constructor
    · have h := hl' ⌊t⌋
      rwa [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg t)] at h
    · have h := hl' (⌊t⌋ + 1)
      have h' : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract t) := by
        rw [Int.cast_add, Int.cast_one, ← Int.self_sub_floor]
        ring
      rw [h', abs_neg, abs_of_pos (by linarith [Int.fract_lt_one t])] at h
      linarith
  have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  -- and the points differ, modulo the lattice, from the points at the fractional parts
  have h1 : d₁ s = d₁ (Int.fract s) + (⌊s⌋ : ℝ) • ((w₁.1 : ℝ), (w₁.2 : ℝ)) := by
    rw [← hd₁.apply_add_intCast, Int.fract_add_floor]
  have h2 : d₂ t = d₂ (Int.fract t) + (⌊t⌋ : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) := by
    rw [← hd₂.apply_add_intCast, Int.fract_add_floor]
  have hmem : m + (⌊t⌋ : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) - (⌊s⌋ : ℝ) • ((w₁.1 : ℝ), (w₁.2 : ℝ)) ∈
      (lattice : Set (ℝ × ℝ)) :=
    lattice.sub_mem (lattice.add_mem hm (intCast_smul_mem_lattice _ _))
      (intCast_smul_mem_lattice _ _)
  have h3 := (hmin (Int.fract t, Int.fract s) ⟨ht, hs⟩).trans
    (Metric.infDist_le_dist_of_mem hmem)
  have h4 : d₁ (Int.fract s) - d₂ (Int.fract t) - (m + (⌊t⌋ : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) -
      (⌊s⌋ : ℝ) • ((w₁.1 : ℝ), (w₁.2 : ℝ))) = d₁ s - d₂ t - m := by
    rw [h1, h2]
    abel
  rw [dist_eq_norm, h4] at h3
  exact absurd hlt (not_lt.2 h3)

/-- **The tubes of two curves with a window.**  Two lifted simple closed curves `d₁`, `d₂` with
a window have fields `ν₁`, `ν₂`, a half-width `δ` and a radius `ρ` for which the window and the
tubes form a setup. -/
theorem exists_isPushSetup_of_isWindow {d₁ d₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ} {e : ℝ × ℝ}
    {f : ℝ → ℝ} {δ₀ : ℝ} (hd₁ : IsPLoop d₁ w₁) (hd₂ : IsPLoop d₂ w₂)
    (hW : IsWindow d₁ d₂ e f δ₀) :
    ∃ (ν₁ ν₂ : ℝ → ℝ × ℝ) (δ ρ : ℝ), IsPushSetup d₁ d₂ w₁ w₂ e f ν₁ ν₂ δ ρ := by
  have hδ₀ := hW.δ_pos
  -- the fields, equal to `e` for `|s| < r`
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ₀ / 4 ∧ r ≤ 1 / 16 :=
    ⟨min (δ₀ / 4) (1 / 16), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ν₁, hν₁, hper₁, hfield₁, hdet₁⟩ := hd₁.exists_field hr0 (by linarith)
    fun s hs => hW.det₁ s (by linarith)
  obtain ⟨ν₂, hν₂, hper₂, hfield₂, hdet₂⟩ := hd₂.exists_field hr0 (by linarith)
    fun s hs => hW.det₂ s (by linarith)
  -- the tubes
  obtain ⟨ρ₁, hρ₁, hspeed₁, hnot₁, hinj₁⟩ := hd₁.exists_tube hν₁ hper₁ hdet₁
  obtain ⟨ρ₂, hρ₂, hspeed₂, hnot₂, hinj₂⟩ := hd₂.exists_tube hν₂ hper₂ hdet₂
  -- the half-width: the window function is small for `|s| < δ`
  obtain ⟨δ₁, hδ₁, hfδ₁⟩ : ∃ δ₁ > 0, ∀ s, |s| < δ₁ → |f s| < ρ₁ / 2 := by
    obtain ⟨δ₁, hδ₁, h⟩ := Metric.continuousAt_iff.1
      (hW.contDiff_f.continuous.continuousAt (x := 0)) (ρ₁ / 2) (by linarith)
    refine ⟨δ₁, hδ₁, fun s hs => ?_⟩
    have h' := h (x := s) (by rwa [Real.dist_eq, sub_zero])
    rwa [Real.dist_eq, hW.zero, sub_zero] at h'
  obtain ⟨δ, hδ, hδr, hδδ₁⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ r ∧ δ ≤ δ₁ :=
    ⟨min (r / 2) δ₁, lt_min (by linarith) hδ₁, by linarith [min_le_left (r / 2) δ₁],
      min_le_right _ _⟩
  -- the radius: the tubes are thinner than the distance of the curves outside the window
  obtain ⟨r₁, hr₁, hsep⟩ := hW.exists_abs_sub_intCast_lt hd₁ hd₂ hδ
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.1
    (Function.Periodic.isBounded_of_continuous (f := ν₁) hper₁ one_ne_zero hν₁.continuous)
  obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.1
    (Function.Periodic.isBounded_of_continuous (f := ν₂) hper₂ one_ne_zero hν₂.continuous)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ (mem_range_self 0))
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ (mem_range_self 0))
  have hM : 0 < M₁ + M₂ + 1 := by linarith
  obtain ⟨ρ, hρ, hρρ₁, hρρ₂, hρr₁⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ / 2 ∧ ρ ≤ ρ₂ ∧
      ρ * (M₁ + M₂ + 1) ≤ r₁ :=
    ⟨min (ρ₁ / 2) (min ρ₂ (r₁ / (M₁ + M₂ + 1))),
      lt_min (by linarith) (lt_min hρ₂ (div_pos hr₁ hM)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ hM).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ν₁, ν₂, δ, ρ, ?_⟩
  refine
    { loop₁ := hd₁
      loop₂ := hd₂
      contDiff_f := hW.contDiff_f
      contDiff₁ := hν₁
      contDiff₂ := hν₂
      periodic₁ := hper₁
      periodic₂ := hper₂
      δ_pos := hδ
      δ_lt := by linarith
      ρ_pos := hρ
      window := fun s hs => hW.graph s (by linarith)
      field₁ := fun s hs => hfield₁ s (by linarith)
      field₂ := fun s hs => hfield₂ s (by linarith)
      zero := hW.zero
      neg := fun s hs hs' => hW.neg s (by linarith) hs'
      pos := fun s hs hs' => hW.pos s hs (by linarith)
      det₁ := hdet₁
      det₂ := hdet₂
      speed₁ := fun s y hy => hspeed₁ s y (by linarith)
      speed₂ := fun s y hy => hspeed₂ s y (by linarith)
      notMem₁ := fun s y hy => hnot₁ s y (by linarith)
      notMem₂ := fun s y hy => hnot₂ s y (by linarith)
      inj₁ := fun s s' y y' hy hy' => hinj₁ s s' y y' (by linarith) (by linarith)
      inj₂ := fun s s' y y' hy hy' => hinj₂ s s' y y' (by linarith) (by linarith)
      inj₁₂ := ?_ }
  intro s t y y' hy hy' hmem
  -- the parameter `t` is within `δ` of an integer `l`
  have hnorm : ‖d₁ s - d₂ t - (d₁ s + y • ν₁ s - (d₂ t + y' • ν₂ t))‖ < r₁ := by
    have h1 : d₁ s - d₂ t - (d₁ s + y • ν₁ s - (d₂ t + y' • ν₂ t)) = y' • ν₂ t - y • ν₁ s := by
      abel
    have h2 : ‖y' • ν₂ t‖ ≤ ρ * M₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hy'.le (hM₂ _ (mem_range_self t)) (norm_nonneg _) hρ.le
    have h3 : ‖y • ν₁ s‖ ≤ ρ * M₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hy.le (hM₁ _ (mem_range_self s)) (norm_nonneg _) hρ.le
    rw [h1]
    calc ‖y' • ν₂ t - y • ν₁ s‖ ≤ ‖y' • ν₂ t‖ + ‖y • ν₁ s‖ := norm_sub_le _ _
      _ ≤ ρ * M₂ + ρ * M₁ := add_le_add h2 h3
      _ < ρ * (M₁ + M₂ + 1) := by linarith
      _ ≤ r₁ := hρr₁
  obtain ⟨l, hl⟩ := hsep s t _ hmem hnorm
  -- there the tube of `d₂` lies in the tube of `d₁`
  have hu : |t - l| < r := by linarith
  have ht : t = t - l + l := by ring
  have hν₂t : ν₂ t = e := by
    have h := (Function.Periodic.int_mul (f := ν₂) hper₂ l) (t - l)
    rw [mul_one, ← ht] at h
    rw [h, hfield₂ _ hu]
  have hd₂t : d₂ t = d₁ (t - l) + f (t - l) • ν₁ (t - l) +
      (l : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) := by
    rw [hfield₁ _ hu, ← hW.graph _ (by linarith), ← hd₂.apply_add_intCast, ← ht]
  have hmem' : d₁ s + y • ν₁ s - (d₁ (t - l) + (f (t - l) + y') • ν₁ (t - l)) ∈ lattice := by
    have h := lattice.add_mem hmem (intCast_smul_mem_lattice l w₂)
    have h' : d₁ s + y • ν₁ s - (d₂ t + y' • ν₂ t) + (l : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) =
        d₁ s + y • ν₁ s - (d₁ (t - l) + (f (t - l) + y') • ν₁ (t - l)) := by
      rw [hd₂t, hν₂t, hfield₁ _ hu, add_smul]
      abel
    rwa [h'] at h
  have hfy : |f (t - l) + y'| < ρ₁ :=
    (abs_add_le _ _).trans_lt (by linarith [hfδ₁ (t - l) (by linarith)])
  obtain ⟨hy₁, k, hk⟩ := hinj₁ s (t - l) y (f (t - l) + y') (by linarith) hfy hmem'
  refine ⟨-k, l, ?_, ?_, ?_⟩
  · rw [Int.cast_neg, sub_neg_eq_add, ← hk]
    exact hl
  · rw [Int.cast_neg, sub_neg_eq_add, ← hk]
  · rw [Int.cast_neg, sub_neg_eq_add, ← hk]
    exact hy₁

end Skein.Punctured
