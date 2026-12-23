/-
Pulling a path off an arc in a half-space onto a parallel of a nearby arc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.ProjIcc

/-!
# A homotopy next to the two ends of an arc over one boundary point

In coordinates `(z, c) ∈ ℂ × ℝ`, `0 ≤ re z`, an arc near its two ends together with the boundary
segment between them is the graph `z = ℓ c`, with `ℓ = 0` on `[0, 1]` and `0 < re (ℓ c)` outside.
A second graph `ℓg` agrees with `ℓ` outside `(cA, cB)` and lies above it elsewhere, closer than
`η`.  A path which misses the first graph, starts below `c = 1`, ends above `c = 0` and has
`0 < c < 1` in the middle is moved, without meeting either graph, to a path at a small multiple
of an offset from `ℓg`; over the part of `(cA, cB)` it uses, this offset is the real number `ρ`.

## Main statement

* `Skein.ArcModel.exists_rim_homotopy`: the homotopy.
-/

open Set

noncomputable section

namespace Skein.ArcModel

/-- The offset `w` from a point at distance `b` from the boundary, kept in the half-space. -/
private def keep (b : ℝ) (w : ℂ) : ℂ :=
  ⟨max w.re (-b), w.im⟩

private theorem continuous_keep {X : Type*} [TopologicalSpace X] {b : X → ℝ} {w : X → ℂ}
    (hb : Continuous b) (hw : Continuous w) : Continuous fun x => keep (b x) (w x) := by
  have h : (fun x => keep (b x) (w x)) =
      fun x => ((max (w x).re (-b x) : ℝ) : ℂ) + ((w x).im : ℂ) * Complex.I := by
    funext x
    exact Complex.ext (by simp [keep]) (by simp [keep])
  rw [h]
  fun_prop

/-- A function rising from `0` at `a` to `1` at `b` and falling back to `0` from `1 - b` to
`1 - a`. -/
private def plateau (a b s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - a) / (b - a)) ((1 - a - s) / (b - a))))

private theorem plateau_mem (a b s : ℝ) : plateau a b s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem plateau_eq_zero {a b s : ℝ} (hab : a < b) (h : s ≤ a ∨ 1 - a ≤ s) :
    plateau a b s = 0 := by
  refine max_eq_left (min_le_of_right_le ?_)
  rcases h with h | h
  · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem plateau_eq_one {a b s : ℝ} (hab : a < b) (h : s ∈ Icc b (1 - b)) :
    plateau a b s = 1 := by
  have hd : 0 < b - a := by linarith
  rw [plateau, min_eq_left (le_min ((one_le_div hd).2 (by linarith [h.1]))
    ((one_le_div hd).2 (by linarith [h.2]))), max_eq_right zero_le_one]

/-- The norm of a kept offset. -/
private theorem norm_keep_le {b : ℝ} (hb : 0 ≤ b) (w : ℂ) : ‖keep b w‖ ≤ ‖w‖ + b := by
  rcases le_total w.re (-b) with h | h
  · have he : keep b w = ((-b : ℝ) : ℂ) + (w.im : ℂ) * Complex.I :=
      Complex.ext (by simp [keep, max_eq_right h]) (by simp [keep])
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hb]
    linarith [Complex.abs_im_le_norm w]
  · have he : keep b w = w := Complex.ext (max_eq_left h) rfl
    rw [he]
    linarith

/-- The graph `G` is either `L` or above it and closer than `η`. -/
private def Above (η : ℝ) (L G : ℂ) : Prop :=
  G ≠ L → L.re < G.re ∧ ‖G - L‖ ≤ η

/-- The first stage: a kept offset from `L` scaled by `k` misses `L` and `G`. -/
private theorem stage_keep {L G q : ℂ} {η k : ℝ} (hL : 0 ≤ L.re) (hk : 0 < k) (hk1 : k ≤ 1)
    (hG : Above η L G) (hq : G ≠ L → η < k * ‖q‖) :
    0 ≤ (L + (k : ℂ) * keep L.re q).re ∧
      ‖L + (k : ℂ) * keep L.re q‖ ≤ 2 * ‖L‖ + ‖q‖ ∧
      (keep L.re q ≠ 0 → L + (k : ℂ) * keep L.re q ≠ L ∧ L + (k : ℂ) * keep L.re q ≠ G) := by
  have hr : -L.re ≤ (keep L.re q).re := le_max_right _ _
  refine ⟨?_, ?_, fun hne => ⟨?_, ?_⟩⟩
  · simp only [Complex.add_re, Complex.re_ofReal_mul]
    nlinarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    linarith [mul_le_of_le_one_left (norm_nonneg (keep L.re q)) hk1, norm_keep_le hL q,
      Complex.re_le_norm L]
  · simp [hk.ne', hne]
  · intro h
    by_cases hg : G = L
    · rw [hg] at h
      simp [hk.ne', hne] at h
    obtain ⟨hlt, hnorm⟩ := hG hg
    by_cases hpos : 0 < q.re
    · have hk' : keep L.re q = q := Complex.ext (max_eq_left (by linarith)) rfl
      rw [← h, add_sub_cancel_left, hk', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hk.le] at hnorm
      linarith [hq hg]
    · have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.re_ofReal_mul, keep] at h'
      nlinarith [max_le (not_lt.1 hpos) (neg_nonpos.2 hL)]

/-- The second stage: an offset on the segment from `a` to a positive number misses `L` and
`G`. -/
private theorem stage_turn {L G a : ℂ} {η ρ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ)
    (hηρ : 2 * η < ρ) (ha : 0 ≤ a.re) (hG : Above η L G) (hfar : G ≠ L → 2 * η < ‖a‖)
    (hne : ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * (ρ : ℂ) ≠ 0) :
    L + (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * (ρ : ℂ)) ≠ G := by
  intro h
  set v := ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * (ρ : ℂ)
  by_cases hg : G = L
  · rw [hg] at h
    exact hne (by simpa using h)
  obtain ⟨-, hnorm⟩ := hG hg
  rw [← h, add_sub_cancel_left] at hnorm
  have hfar' := hfar hg
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hnorm
  have hvre : v.re = (1 - t) * a.re + t * ρ := by simp [v]
  have hvim : v.im = (1 - t) * a.im := by simp [v]
  have hsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hasq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hge : (1 - t) ^ 2 * ‖a‖ ^ 2 + t ^ 2 * ρ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hsq, hvre, hvim, hasq]
    have : 0 ≤ (1 - t) * a.re * (t * ρ) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ha) (mul_nonneg ht.1 hρ.le)
    linear_combination 2 * this
  have h1 : (1 - t) ^ 2 * (2 * η) ^ 2 ≤ (1 - t) ^ 2 * ‖a‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hfar'.le 2) (sq_nonneg _)
  have h2 : t ^ 2 * (2 * η) ^ 2 ≤ t ^ 2 * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hηρ.le 2) (sq_nonneg _)
  have h3 : ‖v‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rcases eq_or_lt_of_le hη0 with h0 | h0
  · subst h0
    exact hne (norm_eq_zero.1 (le_antisymm hnorm (norm_nonneg _)))
  · nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg (2 * t - 1)), pow_pos h0 2]

/-- The third stage: from `L + w` straight to `G + κ' w`. -/
private theorem stage_drop {L G w : ℂ} {η ρ κ' t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hκ' : 0 < κ')
    (hρ : 0 < ρ) (hηρ : 2 * η < ρ) (hG : Above η L G) (hw : w ≠ 0)
    (hmid : G ≠ L → w = (ρ : ℂ)) :
    ((1 - t : ℝ) : ℂ) * (L + w) + (t : ℂ) * (G + (κ' : ℂ) * w) ≠ L ∧
      ((1 - t : ℝ) : ℂ) * (L + w) + (t : ℂ) * (G + (κ' : ℂ) * w) ≠ G := by
  have hk : 0 < 1 - t + t * κ' := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; norm_num
    · linarith [mul_pos h hκ', ht.2]
  by_cases hg : G = L
  · subst hg
    have e : ((1 - t : ℝ) : ℂ) * (G + w) + (t : ℂ) * (G + (κ' : ℂ) * w) =
        G + ((1 - t + t * κ' : ℝ) : ℂ) * w := by push_cast; ring
    rw [e]
    have := mul_ne_zero (Complex.ofReal_ne_zero.2 hk.ne') hw
    exact ⟨by simpa using this, by simpa using this⟩
  obtain ⟨hlt, hnorm⟩ := hG hg
  have hd : G.re - L.re ≤ η := by simpa using (Complex.re_le_norm (G - L)).trans hnorm
  rw [hmid hg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h'
    nlinarith [mul_pos hk hρ, mul_nonneg ht.1 (sub_nonneg.2 hlt.le)]
  · have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h'
    nlinarith [mul_pos hk hρ, mul_le_mul_of_nonneg_left hd (sub_nonneg.2 ht.2),
      mul_nonneg ht.1 (mul_nonneg hκ'.le hρ.le),
      mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hηρ.le)]

/-- **Off the arc onto a parallel.**  See the module docstring.  The homotopy `H` starts at the
path and ends at `(ℓg (e s) + κ' • w s, e s)`. -/
theorem exists_rim_homotopy {ℓ ℓg : ℝ → ℂ} {z : ℝ → ℂ} {c : ℝ → ℝ} {cA cB η κ κ' ρ : ℝ}
    (hℓ : Continuous ℓ) (hℓg : Continuous ℓg) (hz : Continuous z) (hc : Continuous c)
    (hA : cA < 0) (hB : 1 < cB) (hℓ0 : ∀ u ∈ Icc (0 : ℝ) 1, ℓ u = 0)
    (hℓpos : ∀ u, u ∉ Icc (0 : ℝ) 1 → 0 < (ℓ u).re)
    (hout : ∀ u, u ≤ cA ∨ cB ≤ u → ℓg u = ℓ u)
    (habove : ∀ u, ℓg u ≠ ℓ u → (ℓ u).re < (ℓg u).re ∧ ‖ℓg u - ℓ u‖ ≤ η)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hκ' : 0 < κ') (hκ'1 : κ' ≤ 1) (hρ : 0 < ρ) (hηρ : 2 * η < ρ)
    (hre : ∀ s, 0 ≤ (z s).re) (hne : ∀ s ∈ Ioo (0 : ℝ) 1, z s ≠ ℓ (c s))
    (hfirst : ∀ s, s ≤ 1 / 2 → c s < 1) (hlast : ∀ s, 1 / 2 ≤ s → 0 < c s)
    (hmid : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), c s ∈ Ioo (0 : ℝ) 1)
    (hfar : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ Ioo cA cB → 2 * η < κ * ‖z s - ℓ (c s)‖) :
    ∃ (H : ℝ × ℝ → ℂ × ℝ) (e : ℝ → ℝ) (w : ℝ → ℂ), Continuous H ∧ Continuous e ∧
      Continuous w ∧
      (∀ s, H (0, s) = (z s, c s)) ∧ (∀ s, H (1, s) = (ℓg (e s) + (κ' : ℂ) * w s, e s)) ∧
      (∀ s, (s ≤ 1 / 4 ∧ c s ≤ cA ∨ 3 / 4 ≤ s ∧ cB ≤ c s) → z s = ℓ (c s) →
        ∀ ν, H (ν, s) = (z s, c s)) ∧
      (∀ s, e s ∈ uIcc (c s) cA ∪ uIcc (c s) cB) ∧
      (∀ s, ‖w s‖ ≤ ‖z s‖ + ‖ℓ (c s)‖ + ‖ℓ (e s)‖ + ρ) ∧
      (∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), w s = (ρ : ℂ)) ∧
      (∀ s, s ∉ Icc (1 / 3 : ℝ) (2 / 3) → e s ≤ cA ∨ cB ≤ e s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, w s ≠ 0) ∧
      ∀ ν ∈ Icc (0 : ℝ) 1, ∀ s,
        (H (ν, s)).2 ∈ uIcc (c s) (e s) ∧ 0 ≤ (H (ν, s)).1.re ∧
        ‖(H (ν, s)).1‖ ≤ 2 * (‖z s‖ + ‖ℓ (c s)‖ + ‖ℓ (e s)‖ + ‖ℓ (H (ν, s)).2‖ + ‖ℓg (e s)‖ + ρ) ∧
        (s ∈ Ioo (0 : ℝ) 1 →
          (H (ν, s)).1 ≠ ℓ (H (ν, s)).2 ∧ (H (ν, s)).1 ≠ ℓg (H (ν, s)).2) := by
  classical
  let rot : ℝ → ℝ := plateau (1 / 4) (1 / 3)
  let lev : ℝ → ℝ := plateau (1 / 3) (5 / 12)
  have hrotc : Continuous rot := by unfold rot plateau; fun_prop
  have hlevc : Continuous lev := by unfold lev plateau; fun_prop
  let e : ℝ → ℝ := fun s =>
    if s ≤ 1 / 2 then c s + (1 - lev s) * (min (c s) cA - c s)
    else c s + (1 - lev s) * (max (c s) cB - c s)
  have hlev1 : lev (1 / 2) = 1 := plateau_eq_one (by norm_num) ⟨by norm_num, by norm_num⟩
  have hec : Continuous e := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro s hs
    rw [show s = 1 / 2 from hs, hlev1]
    ring
  have helow : ∀ s, s ≤ 1 / 2 → e s ≤ c s ∧ min (c s) cA ≤ e s := by
    intro s hs
    simp only [e, if_pos hs]
    have h := plateau_mem (1 / 3) (5 / 12) s
    have := min_le_left (c s) cA
    constructor <;> nlinarith [h.1, h.2]
  have hehigh : ∀ s, 1 / 2 ≤ s → c s ≤ e s ∧ e s ≤ max (c s) cB := by
    intro s hs
    rcases hs.eq_or_lt with h | h
    · have he : e s = c s := by
        simp only [e, ← h, le_refl, if_true, hlev1]
        ring
      exact ⟨he.ge, he.trans_le (le_max_left _ _)⟩
    · simp only [e, if_neg (not_le.2 h)]
      have hl := plateau_mem (1 / 3) (5 / 12) s
      have := le_max_left (c s) cB
      constructor <;> nlinarith [hl.1, hl.2]
  have hout' : ∀ s, s ∉ Icc (1 / 3 : ℝ) (2 / 3) → e s ≤ cA ∨ cB ≤ e s := by
    intro s hs
    have hl : lev s = 0 := plateau_eq_zero (by norm_num) (by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h | h
      · exact Or.inl h.le
      · exact Or.inr (by linarith))
    by_cases h : s ≤ 1 / 2
    · left
      simp only [e, if_pos h, hl]
      linarith [min_le_right (c s) cA]
    · right
      simp only [e, if_neg h, hl]
      linarith [le_max_right (c s) cB]
  let w₁ : ℝ → ℂ := fun s => (κ : ℂ) * keep (ℓ (e s)).re (z s - ℓ (c s))
  let w : ℝ → ℂ := fun s => ((1 - rot s : ℝ) : ℂ) * w₁ s + ((rot s * ρ : ℝ) : ℂ)
  have hw₁c : Continuous w₁ :=
    continuous_const.mul (continuous_keep (Complex.continuous_re.comp (hℓ.comp hec))
      (hz.sub (hℓ.comp hc)))
  have hwc : Continuous w := by simp only [w]; fun_prop
  -- the three stages
  let cA' : ℝ × ℝ → ℝ := fun p => c p.2 + p.1 * (e p.2 - c p.2)
  let stA : ℝ × ℝ → ℂ × ℝ := fun p => (ℓ (cA' p) + ((1 + p.1 * (κ - 1) : ℝ) : ℂ) *
    keep (ℓ (cA' p)).re (z p.2 - ℓ (c p.2)), cA' p)
  let stB : ℝ × ℝ → ℂ × ℝ := fun p =>
    (ℓ (e p.2) + ((1 - p.1 : ℝ) : ℂ) * w₁ p.2 + (p.1 : ℂ) * w p.2, e p.2)
  let stC : ℝ × ℝ → ℂ × ℝ := fun p =>
    (((1 - p.1 : ℝ) : ℂ) * (ℓ (e p.2) + w p.2) +
      (p.1 : ℂ) * (ℓg (e p.2) + (κ' : ℂ) * w p.2), e p.2)
  let H : ℝ × ℝ → ℂ × ℝ := fun p =>
    if p.1 ≤ 1 / 3 then stA (3 * p.1, p.2)
    else if p.1 ≤ 2 / 3 then stB (3 * p.1 - 1, p.2) else stC (3 * p.1 - 2, p.2)
  have hcA'c : Continuous cA' := by simp only [cA']; fun_prop
  have hAc : Continuous stA := by
    refine Continuous.prodMk ((hℓ.comp hcA'c).add (Continuous.mul (by fun_prop) ?_)) hcA'c
    exact continuous_keep (Complex.continuous_re.comp (hℓ.comp hcA'c)) (by fun_prop)
  have hBc : Continuous stB := by simp only [stB]; fun_prop
  have hCc : Continuous stC := by simp only [stC]; fun_prop
  have hAB : ∀ s, stA (1, s) = stB (0, s) := by
    intro s
    simp [stA, stB, w₁, cA']
  have hBC : ∀ s, stB (1, s) = stC (0, s) := by
    intro s
    simp [stB, stC]
  have hHc : Continuous H := by
    refine Continuous.if_le (hAc.comp (by fun_prop))
      (Continuous.if_le (hBc.comp (by fun_prop)) (hCc.comp (by fun_prop)) continuous_fst
        continuous_const ?_) continuous_fst continuous_const ?_
    · rintro ⟨ν, s⟩ (h : ν = 2 / 3)
      subst h
      show stB (3 * (2 / 3) - 1, s) = stC (3 * (2 / 3) - 2, s)
      norm_num
      exact hBC s
    · rintro ⟨ν, s⟩ (h : ν = 1 / 3)
      subst h
      show stA (3 * (1 / 3), s) = _
      rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]
      show stA (3 * (1 / 3), s) = stB (3 * (1 / 3) - 1, s)
      norm_num
      exact hAB s
  -- elementary facts
  have hkeep_re : ∀ b w', (0 : ℝ) ≤ b → -b ≤ (keep b w').re := fun b w' _ => le_max_right _ _
  have hℓre : ∀ u, 0 ≤ (ℓ u).re := fun u => by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · simp [hℓ0 u hu]
    · exact (hℓpos u hu).le
  have hkeepne : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u, u ∈ uIcc (c s) (e s) →
      keep (ℓ u).re (z s - ℓ (c s)) ≠ 0 := by
    intro s hs u hu h0
    have hre0 := congrArg Complex.re h0
    have him0 := congrArg Complex.im h0
    simp only [keep, Complex.zero_re, Complex.zero_im] at hre0 him0
    have hneg : (z s - ℓ (c s)).re < 0 := by
      rcases lt_or_eq_of_le (le_of_max_le_left hre0.le) with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 (Complex.ext h him0)) (hne s hs)
    have hc01 : c s ∉ Icc (0 : ℝ) 1 := fun hc01 => by
      rw [hℓ0 _ hc01, sub_zero] at hneg
      linarith [hre s]
    have hu01 : u ∉ Icc (0 : ℝ) 1 := by
      rcases le_total s (1 / 2) with h | h
      · have hc0 : c s < 0 := by
          by_contra hh
          exact hc01 ⟨not_lt.1 hh, (hfirst s h).le⟩
        rw [uIcc_comm, uIcc_of_le (helow s h).1] at hu
        exact fun h' => by linarith [h'.1, hu.2]
      · have hc1 : 1 < c s := by
          by_contra hh
          exact hc01 ⟨(hlast s h).le, not_lt.1 hh⟩
        rw [uIcc_of_le (hehigh s h).1] at hu
        exact fun h' => by linarith [h'.2, hu.1]
    have := le_max_right (z s - ℓ (c s)).re (-(ℓ u).re)
    have hpos := hℓpos u hu01
    rw [hre0] at this
    rcases max_choice (z s - ℓ (c s)).re (-(ℓ u).re) with h | h <;> rw [h] at hre0 <;> linarith
  -- the offset in the middle is in the right half-plane
  have hright : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), w₁ s = (κ : ℂ) * z s := by
    intro s hs
    have hc01 : c s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hmid s hs)
    simp only [w₁, hℓ0 _ hc01, sub_zero]
    congr 1
    refine Complex.ext ?_ rfl
    exact max_eq_left (le_trans (neg_nonpos.2 (hℓre _)) (hre s))
  have hrot : ∀ s, rot s ≠ 0 → s ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    intro s h
    by_contra hh
    rw [mem_Icc, not_and_or, not_le, not_le] at hh
    exact h (plateau_eq_zero (by norm_num) (hh.imp le_of_lt fun h' => by linarith))
  have hrot1 : ∀ s, cA < e s → e s < cB → rot s = 1 := by
    intro s h1 h2
    refine plateau_eq_one (by norm_num) ?_
    by_contra hh
    rcases hout' s (fun h => hh ⟨h.1, by linarith [h.2]⟩) with h | h <;> linarith
  have hwne : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) 1,
      ((1 - ν : ℝ) : ℂ) * w₁ s + (ν : ℂ) * w s ≠ 0 := by
    intro s hs ν hν h0
    have h1 : w₁ s ≠ 0 := mul_ne_zero (by exact_mod_cast hκ.ne')
      (hkeepne s hs _ (right_mem_uIcc))
    have hr := plateau_mem (1 / 4) (1 / 3) s
    by_cases hz0 : rot s = 0
    · apply h1
      simp only [w, hz0, sub_zero, zero_mul, Complex.ofReal_zero, add_zero, Complex.ofReal_one,
        one_mul] at h0
      rw [← add_mul] at h0
      simpa using h0
    · have hsm := hrot s hz0
      have hre1 : 0 ≤ (w₁ s).re := by
        rw [hright s hsm]
        simp only [Complex.re_ofReal_mul]
        exact mul_nonneg hκ.le (hre s)
      have h0r := congrArg Complex.re h0
      simp only [w, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
        Complex.zero_re] at h0r
      by_cases hν0 : ν = 0
      · apply h1
        simpa [hν0] using h0
      · have : 0 < ν * (rot s * ρ) :=
          mul_pos (lt_of_le_of_ne hν.1 (Ne.symm hν0))
            (mul_pos (lt_of_le_of_ne hr.1 (Ne.symm hz0)) hρ)
        nlinarith [mul_nonneg (sub_nonneg.2 hν.2) hre1,
          mul_nonneg hν.1 (mul_nonneg (sub_nonneg.2 hr.2) hre1)]
  have hwne' : ∀ s ∈ Ioo (0 : ℝ) 1, w s ≠ 0 := fun s hs h0 => by
    refine hwne s hs 1 ⟨zero_le_one, le_rfl⟩ ?_
    simp [h0]
  have hw₁norm : ∀ s, ‖w₁ s‖ ≤ ‖z s‖ + ‖ℓ (c s)‖ + ‖ℓ (e s)‖ := by
    intro s
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) hκ1)
      ((norm_keep_le (hℓre _) _).trans ?_)
    have := Complex.re_le_norm (ℓ (e s))
    linarith [norm_sub_le (z s) (ℓ (c s))]
  have hwnorm : ∀ s, ‖w s‖ ≤ ‖z s‖ + ‖ℓ (c s)‖ + ‖ℓ (e s)‖ + ρ := by
    intro s
    have hr := plateau_mem (1 / 4) (1 / 3) s
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hr.2),
      Real.norm_of_nonneg (mul_nonneg hr.1 hρ.le)]
    nlinarith [hw₁norm s, norm_nonneg (w₁ s), mul_le_of_le_one_left hρ.le hr.2,
      mul_nonneg hr.1 (norm_nonneg (w₁ s))]
  have hwre : ∀ s, -(ℓ (e s)).re ≤ (w₁ s).re ∧ -(ℓ (e s)).re ≤ (w s).re := by
    intro s
    have h1 : -(ℓ (e s)).re ≤ (w₁ s).re := by
      simp only [w₁, Complex.re_ofReal_mul]
      nlinarith [hkeep_re (ℓ (e s)).re (z s - ℓ (c s)) (hℓre _), hℓre (e s)]
    refine ⟨h1, ?_⟩
    have hr := plateau_mem (1 / 4) (1 / 3) s
    simp only [w, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h1), mul_nonneg hr.1 hρ.le,
      mul_nonneg hr.1 (hℓre (e s))]
  have hinmid : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ uIcc (c s) (e s), ℓg u ≠ ℓ u →
      c s ∈ Ioo cA cB := by
    intro s hs u hu hne'
    have hu' : cA < u ∧ u < cB :=
      ⟨not_le.1 fun h => hne' (hout u (Or.inl h)), not_le.1 fun h => hne' (hout u (Or.inr h))⟩
    rcases le_total s (1 / 2) with h | h
    · rw [uIcc_comm, uIcc_of_le (helow s h).1] at hu
      exact ⟨by linarith [hu.2], by linarith [hfirst s h]⟩
    · rw [uIcc_of_le (hehigh s h).1] at hu
      exact ⟨by linarith [hlast s h], by linarith [hu.1]⟩
  refine ⟨H, e, w, hHc, hec, hwc, fun s => ?_, fun s => ?_, fun s hs hzs ν => ?_, fun s => ?_,
      hwnorm,
    fun s hs => ?_,
    hout', hwne', fun ν hν s => ?_⟩
  · simp only [H, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3), mul_zero, stA, cA', zero_mul, add_zero,
      Complex.ofReal_one, one_mul, Prod.mk.injEq, and_true]
    refine Complex.ext ?_ (by simp [keep])
    simp only [keep, Complex.add_re, Complex.sub_re]
    rw [max_eq_left (by linarith [hre s])]
    ring
  · simp [H, stC, show ¬(1 : ℝ) ≤ 2 / 3 by norm_num]
    norm_num
  · have hgc : ℓg (c s) = ℓ (c s) := hout _ (hs.imp And.right And.right)
    have hrot0 : rot s = 0 := plateau_eq_zero (by norm_num)
      (hs.imp And.left fun h => by linarith [h.1])
    have hlev0 : lev s = 0 := plateau_eq_zero (by norm_num)
      (hs.imp (fun h => by linarith [h.1]) fun h => by linarith [h.1])
    have hes : e s = c s := by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [e, if_pos (by linarith : s ≤ 1 / 2), hlev0, min_eq_left h2]
        ring
      · simp only [e, if_neg (by linarith : ¬s ≤ 1 / 2), hlev0, max_eq_left h2]
        ring
    have hk : keep (ℓ (c s)).re 0 = 0 := Complex.ext (max_eq_left (neg_nonpos.2 (hℓre _))) rfl
    simp [H, stA, stB, stC, cA', w, w₁, hrot0, hes, hk, hgc, hzs]
    intros
    ring_nf
  · rcases le_total s (1 / 2) with h | h
    · left
      rw [uIcc, mem_Icc]
      exact ⟨(helow s h).2, (helow s h).1.trans le_sup_left⟩
    · right
      rw [uIcc, mem_Icc]
      exact ⟨inf_le_left.trans (hehigh s h).1, (hehigh s h).2⟩
  · simp only [w, rot, plateau_eq_one (by norm_num : (1 / 4 : ℝ) < 1 / 3)
      ⟨hs.1, by linarith [hs.2]⟩]
    simp
  -- the three stages satisfy the bounds
  have hab : ∀ u, Above η (ℓ u) (ℓg u) := habove
  have hedge : ∀ s, ℓg (e s) ≠ ℓ (e s) → s ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ w s = (ρ : ℂ) := by
    intro s hg
    have hr1 := hrot1 s (not_le.1 fun h' => hg (hout _ (Or.inl h')))
      (not_le.1 fun h' => hg (hout _ (Or.inr h')))
    exact ⟨hrot s (by rw [hr1]; exact one_ne_zero), by simp [w, hr1]⟩
  by_cases h13 : ν ≤ 1 / 3
  · have hH : H (ν, s) = stA (3 * ν, s) := if_pos h13
    set t := 3 * ν
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by simp only [t]; linarith [hν.1], by simp only [t]; linarith⟩
    have hκk : κ ≤ 1 + t * (κ - 1) := by nlinarith [ht.2]
    have hk1 : 1 + t * (κ - 1) ≤ 1 := by nlinarith [ht.1]
    have hu : cA' (t, s) ∈ uIcc (c s) (e s) := by
      simp only [cA']
      rcases le_total (c s) (e s) with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [ht.1, ht.2]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [ht.1, ht.2]
    rw [hH]
    obtain ⟨h1, h2, h3⟩ := stage_keep (L := ℓ (cA' (t, s))) (q := z s - ℓ (c s))
      (k := 1 + t * (κ - 1)) (hℓre _) (hκ.trans_le hκk) hk1 (η := if s ∈ Ioo (0 : ℝ) 1 then η
        else -1) (G := if s ∈ Ioo (0 : ℝ) 1 then ℓg (cA' (t, s)) else ℓ (cA' (t, s)))
      (by split_ifs
          · exact hab _
          · exact fun h => absurd rfl h)
      (fun hg => by
        split_ifs at hg ⊢ with hs
        · have hηp : 0 ≤ η := (norm_nonneg _).trans (habove _ hg).2
          have := hfar s hs (hinmid s hs _ hu hg)
          linarith [mul_le_mul_of_nonneg_right hκk (norm_nonneg (z s - ℓ (c s)))]
        · exact absurd rfl hg)
    refine ⟨hu, h1, h2.trans ?_, fun hs => ?_⟩
    · show _ ≤ 2 * (‖z s‖ + ‖ℓ (c s)‖ + ‖ℓ (e s)‖ + ‖ℓ (cA' (t, s))‖ + ‖ℓg (e s)‖ + ρ)
      linarith [norm_sub_le (z s) (ℓ (c s)), norm_nonneg (ℓ (e s)), norm_nonneg (ℓg (e s)),
        norm_nonneg (z s), norm_nonneg (ℓ (c s))]
    · rw [if_pos hs] at h3
      exact h3 (hkeepne s hs _ hu)
  by_cases h23 : ν ≤ 2 / 3
  · have hH : H (ν, s) = stB (3 * ν - 1, s) := (if_neg h13).trans (if_pos h23)
    set t := 3 * ν - 1
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
    rw [hH]
    refine ⟨right_mem_uIcc, ?_, ?_, fun hs => ⟨?_, ?_⟩⟩
    · simp only [stB, Complex.add_re, Complex.re_ofReal_mul]
      have h1 : 0 ≤ (ℓ (e s)).re + (w₁ s).re := by linarith [(hwre s).1]
      have h2 : 0 ≤ (ℓ (e s)).re + (w s).re := by linarith [(hwre s).2]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h1, mul_nonneg ht.1 h2]
    · simp only [stB]
      refine (norm_add₃_le).trans ?_
      rw [norm_mul ((1 - t : ℝ) : ℂ), norm_mul (t : ℂ), Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
      nlinarith [mul_le_mul_of_nonneg_left (hw₁norm s) (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left (hwnorm s) ht.1, norm_nonneg (ℓg (e s)), norm_nonneg (ℓ (c s)),
        norm_nonneg (z s), norm_nonneg (ℓ (e s)), mul_le_of_le_one_left hρ.le ht.2]
    · intro h
      refine hwne s hs t ht ?_
      simp only [stB, add_assoc] at h
      simpa using h
    · show ℓ (e s) + ((1 - t : ℝ) : ℂ) * w₁ s + (t : ℂ) * w s ≠ ℓg (e s)
      rw [add_assoc]
      by_cases hg : ℓg (e s) = ℓ (e s)
      · rw [hg]
        simpa using hwne s hs t ht
      obtain ⟨hsm, hw⟩ := hedge s hg
      have hne' := hwne s hs t ht
      rw [hw] at hne' ⊢
      refine stage_turn ht hρ hηρ ?_ (hab _) (fun _ => ?_) hne'
      · rw [hright s hsm, Complex.re_ofReal_mul]
        exact mul_nonneg hκ.le (hre s)
      · have hm := hmid s hsm
        have := hfar s hs ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rwa [hright s hsm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le,
          ← sub_zero (z s), ← hℓ0 _ (Ioo_subset_Icc_self hm)]
  · have hH : H (ν, s) = stC (3 * ν - 2, s) := (if_neg h13).trans (if_neg h23)
    set t := 3 * ν - 2
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨by simp only [t]; linarith, by simp only [t]; linarith [hν.2]⟩
    rw [hH]
    have hgre : (ℓ (e s)).re ≤ (ℓg (e s)).re := by
      by_cases hg : ℓg (e s) = ℓ (e s)
      · rw [hg]
      · exact (habove _ hg).1.le
    refine ⟨right_mem_uIcc, ?_, ?_, fun hs => ?_⟩
    · simp only [stC, Complex.add_re, Complex.re_ofReal_mul]
      have h1 : 0 ≤ (ℓ (e s)).re + (w s).re := by linarith [(hwre s).2]
      have hh : 0 ≤ (ℓg (e s)).re + κ' * (w s).re := by
        nlinarith [mul_nonneg hκ'.le h1, mul_nonneg (sub_nonneg.2 hκ'1) (hℓre (e s))]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h1, mul_nonneg ht.1 hh]
    · simp only [stC]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul ((1 - t : ℝ) : ℂ), norm_mul (t : ℂ), Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
      have e2 : ‖(κ' : ℂ) * w s‖ ≤ ‖w s‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ'.le]
        exact mul_le_of_le_one_left (norm_nonneg _) hκ'1
      have e3 := (norm_add_le (ℓg (e s)) ((κ' : ℂ) * w s)).trans
        (add_le_add le_rfl (e2.trans (hwnorm s)))
      have e4 := (norm_add_le (ℓ (e s)) (w s)).trans (add_le_add le_rfl (hwnorm s))
      nlinarith [mul_le_mul_of_nonneg_left e4 (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left e3 ht.1, norm_nonneg (ℓg (e s)), norm_nonneg (ℓ (c s)),
        norm_nonneg (z s), norm_nonneg (ℓ (e s)), mul_nonneg ht.1 (norm_nonneg (ℓ (e s))),
        mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg (ℓg (e s)))]
    · exact stage_drop ht hκ' hρ hηρ (hab _) (hwne' s hs) fun hg => (hedge s hg).2

end Skein.ArcModel

end
