/-
Lines of the chart that turned blocks see upright, and the band lines homotopic to them.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Chart
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Coordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TurnLift

/-!
# The line of the switch

A line over the fibre coordinate in turned blocks is, in the chart of the level, sheared by a
continuous angle of the turn. Pushed straight along the verticals it is sheared by a staircase
that rises by the weights over the strips, and this is a band line if the line stays in the half
of the fibre about `0` over the strips of the given part.

## Main definitions

* `Manifold3.SeifertIsotopy.lineStair`, `Manifold3.SeifertIsotopy.switchLine`

## Main results

* `Manifold3.SeifertBlocks.exists_bandLine_of_turn`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup BandCoord

/-- A staircase that rises by one over each interval `[n - 1/8, n + 1/8]`. -/
def lineStair (ψ : ℝ) : ℝ :=
  ⌊ψ + 1 / 8⌋ + min 1 (4 * Int.fract (ψ + 1 / 8)) - 1

theorem continuous_lineStair : Continuous lineStair := by
  have h : ContinuousOn (uncurry fun (_ : ℝ) (u : ℝ) => min 1 (4 * u) - u) (univ ×ˢ Icc 0 1) := by
    fun_prop
  have hc := h.comp_fract (s := fun ψ : ℝ => ψ + 1 / 8) (by fun_prop) (fun ψ => by norm_num)
  have e : lineStair = fun ψ : ℝ => ψ + 1 / 8 - 1 +
      (min 1 (4 * Int.fract (ψ + 1 / 8)) - Int.fract (ψ + 1 / 8)) := by
    funext ψ
    have := Int.floor_add_fract (ψ + 1 / 8)
    simp only [lineStair]
    linarith
  rw [e]
  exact ((continuous_id.add continuous_const).sub continuous_const).add hc

theorem lineStair_add_int (ψ : ℝ) (n : ℤ) : lineStair (ψ + n) = lineStair ψ + n := by
  simp only [lineStair, show ψ + n + 1 / 8 = ψ + 1 / 8 + n by ring, Int.floor_add_intCast,
    Int.fract_add_intCast]
  push_cast
  ring

theorem lineStair_of_straight {ψ : ℝ} {n : ℤ} (h : ψ - n ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    lineStair ψ = n := by
  rcases h.2.eq_or_lt with he | hlt
  · have hf : ⌊ψ + 1 / 8⌋ = n + 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [lineStair, Int.fract, hf, min_eq_right (by push_cast; linarith)]
    push_cast
    linarith
  · have hf : ⌊ψ + 1 / 8⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [h.1], by linarith⟩
    rw [lineStair, Int.fract, hf, min_eq_left (by linarith [h.1])]
    ring

theorem lineStair_of_arc {ψ : ℝ} {n : ℤ} (h : |ψ - n| ≤ 1 / 8) :
    lineStair ψ = n + 4 * (ψ - n) - 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hf : ⌊ψ + 1 / 8⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [lineStair, Int.fract, hf, min_eq_right (by linarith)]
  ring

/-- Every number is near an integer or between two. -/
theorem exists_straight_or_arc (ψ : ℝ) :
    ∃ n : ℤ, |ψ - n| ≤ 1 / 8 ∨ ψ - n ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
  have h1 := Int.floor_le (ψ + 1 / 8)
  have h2 := Int.lt_floor_add_one (ψ + 1 / 8)
  refine ⟨⌊ψ + 1 / 8⌋, ?_⟩
  rcases le_or_gt (ψ - ⌊ψ + 1 / 8⌋) (1 / 8) with h | h
  · exact Or.inl (abs_le.2 ⟨by linarith, h⟩)
  · exact Or.inr ⟨h.le, by linarith⟩

/-- The staircases are whole at the half integers. -/
theorem exists_rise_half_int (i : Fin 3) (d k : ℤ) :
    ∃ n : ℤ, rise i d ((k : ℝ) / 2) = n := by
  obtain ⟨j, hj | hj⟩ := Int.even_or_odd' (k - parity i)
  · refine ⟨d * j, ?_⟩
    have hk : (k : ℝ) = 2 * j + parity i := by exact_mod_cast (show k = 2 * j + parity i by omega)
    rw [rise_of_mem i d (m := j) (by rw [hk]; constructor <;> linarith), hk]
    push_cast
    ring
  · refine ⟨d * (j + 1), ?_⟩
    have hk : (k : ℝ) = 2 * j + 1 + parity i := by
      exact_mod_cast (show k = 2 * j + 1 + parity i by omega)
    rw [rise_of_mem i d (m := j) (by rw [hk]; constructor <;> linarith), hk]
    push_cast
    ring

/-- The line over the fibre coordinate `σ t` at the abscissa `X`, sheared by `T`. -/
def switchLine (X : ℝ → ℝ) (T : ℝ × ℝ → ℝ) (σ : ℤ) (t : ℝ) : ℂ :=
  ⟨X (σ * t), collapse (X (σ * t)) (σ * t + T (X (σ * t), σ * t))⟩

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup SeifertIsotopy.BandCoord

variable {ε : ℝ} (hg : IsSaddleProfile (Sweep.profile ε))

/-- A shift of the fibre coordinate by an angle of the turn keeps the sheets off the slits. -/
theorem fullSheet_add_of_turn (m : Fin 3 → ℤ) {q : ℝ × ℝ} (hq : q ∉ slits) {t : ℝ}
    (ht : ∃ k : ℤ, Complex.arg (turnMap m (Sweep.saddlePoint (hg.fullSheet q))) =
      2 * π * t + k * (2 * π)) :
    hg.fullSheet (q.1, q.2 + t) = hg.fullSheet q := by
  obtain ⟨σ, hσ, hsg⟩ := IsSaddleProfile.exists_sign q
  rw [← hg.sheet_eq_fullSheet hσ hsg hq] at ht
  have h := sheet_add_of_turn hg hσ hsg fun h => exists_int_of_turn h ht
  have hre := congrArg Complex.re h
  simp only [IsSaddleProfile.sheet] at hre
  refine Complex.ext ?_ (congrArg Complex.im h :)
  simp only [IsSaddleProfile.fullSheet, IsSaddleProfile.sheet]
  rw [mul_left_cancel₀ (neg_ne_zero.2 (by rcases hσ with rfl | rfl <;> norm_num)) hre]

/-- **The line of the switch and its band line.** Over an abscissa `X` of period `p` that keeps
off the strips of part `i` over the half of the fibre about `π`, the line sheared by the angle of
the turn is simple, reads the upright line on the sheets and is homotopic to a band line. -/
theorem exists_bandLine_of_turn (m : Fin 3 → ℤ) {i : Fin 3} (hi : i ≠ 0) {X : ℝ → ℝ}
    (hX : Continuous X) {p : ℤ} (hXp : ∀ ψ, ∀ n : ℤ, X (ψ + n) = X ψ + (n * p : ℤ))
    (hslit : ∀ ψ, (X ψ, ψ) ∉ slits)
    (hoff : ∀ ψ, ∀ k : ℤ, Real.cos (2 * π * ψ) ≤ 0 → stripPart k = i → X ψ ∉
      Icc ((k : ℝ) / 2) ((k + 1) / 2))
    {T : ℝ × ℝ → ℝ} (hT : ContinuousOn T slitsᶜ)
    (hTturn : ∀ q ∉ slits, ∃ k : ℤ,
      Complex.arg (turnMap m (Sweep.saddlePoint (hg.fullSheet q))) = 2 * π * T q + k * (2 * π))
    (hTline : ∀ q ∉ slits, ∀ k : ℤ, q.1 = k / 2 → T q = rise 1 (m 1) q.1 + rise 2 (m 2) q.1)
    (hTper : ∀ q ∉ slits, ∀ a b : ℤ, T (q.1 + a, q.2 + b) = T q + ((m 1 + m 2) * a : ℤ))
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {v : ℂ}
    (hv : v = ((σ * p : ℤ) : ℂ) + ((σ * (1 + (m 1 + m 2) * p) : ℤ) : ℂ) * Complex.I) :
    Continuous (switchLine X T σ) ∧ (∀ t, switchLine X T σ (t + 1) = switchLine X T σ t + v) ∧
      (∀ t, switchLine X T σ t ∉ spots) ∧
      (∀ s t, ∀ a b : ℤ, switchLine X T σ t = switchLine X T σ s + (a + b * Complex.I) →
        ∃ j : ℤ, t = s + j) ∧
      (∀ t, liftPoint (switchLine X T σ t) = (X (σ * t), σ * t + T (X (σ * t), σ * t)) ∧
        hg.fullSheet (liftPoint (switchLine X T σ t)) = hg.fullSheet (X (σ * t), σ * t)) ∧
      ∃ g₁, IsPeriodicHomotopy spots v (switchLine X T σ) g₁ ∧ IsBandLine i (m i) v g₁ := by
  set S : ℝ → ℝ := fun x => rise 1 (m 1) x + rise 2 (m 2) x with hS
  have hSc : Continuous S := (continuous_rise _ _).add (continuous_rise _ _)
  have hSper : ∀ x, ∀ a : ℤ, S (x + a) = S x + ((m 1 + m 2) * a : ℤ) := fun x a => by
    simp only [S, rise_add_int]
    push_cast
    ring
  have hTint : ∀ q ∉ slits, ∀ k : ℤ, q.1 = k / 2 → ∃ n : ℤ, T q = n ∧ S q.1 = n :=
    fun q hq k hk => by
      obtain ⟨n₁, h₁⟩ := exists_rise_half_int 1 (m 1) k
      obtain ⟨n₂, h₂⟩ := exists_rise_half_int 2 (m 2) k
      refine ⟨n₁ + n₂, ?_, ?_⟩
      · rw [hTline q hq k hk, hk, h₁, h₂]
        push_cast
        ring
      · simp only [S, hk, h₁, h₂]
        push_cast
        ring
  have hhalf : ∀ ψ, Real.sin (2 * π * X ψ) = 0 → ∃ k : ℤ, X ψ = k / 2 := fun ψ h =>
    (width_eq_zero_iff _).1 (abs_eq_zero.2 h)
  have hshift : ∀ ψ, (X ψ, ψ + T (X ψ, ψ)) ∉ slits := fun ψ hmem => by
    obtain ⟨k, hk⟩ := hhalf ψ hmem.1
    obtain ⟨n, hn, -⟩ := hTint _ (hslit ψ) k hk
    rw [hn] at hmem
    refine hslit ψ ?_
    simpa using (add_int_mem_slits_iff (X ψ) ψ 0 n).1 (by simpa using hmem)
  have hσσ : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
  -- the periods
  have hTψ : ∀ ψ, ∀ n : ℤ, T (X (ψ + n), ψ + n) = T (X ψ, ψ) + ((m 1 + m 2) * (n * p) : ℤ) :=
    fun ψ n => by rw [hXp]; exact hTper _ (hslit ψ) _ _
  have hcol : ∀ x y : ℝ, ∀ a : ℤ, collapse (x + a) y = collapse x y := fun x y a => by
    rw [show x + (a : ℝ) = x + ((2 * a : ℤ) : ℝ) / 2 by push_cast; ring, collapse_add_half]
  have hper : ∀ t, switchLine X T σ (t + 1) = switchLine X T σ t + v := fun t => by
    have e : (σ : ℝ) * (t + 1) = σ * t + (σ : ℤ) := by ring
    apply Complex.ext
    · simp only [switchLine, e, hXp, hv]
      simp
    · simp only [switchLine, e, hTψ, hv]
      rw [hXp, hcol, show (σ : ℝ) * t + (σ : ℤ) + (T (X (σ * t), σ * t) + ((m 1 + m 2) * (σ * p) : ℤ)) =
        σ * t + T (X (σ * t), σ * t) + ((σ + (m 1 + m 2) * (σ * p) : ℤ) : ℝ) by push_cast; ring,
        collapse_add_int]
      simp
      ring
  have hcont : Continuous fun t : ℝ => (X (σ * t), T (X (σ * t), σ * t)) := by
    have h1 : Continuous fun t : ℝ => X (σ * t) := hX.comp (by fun_prop)
    exact h1.prodMk (hT.comp_continuous (h1.prodMk (by fun_prop)) fun t => hslit _)
  have hgc : Continuous (switchLine X T σ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ =>
      (X (σ * t), collapse (X (σ * t)) (σ * t + T (X (σ * t), σ * t))))
      (hcont.fst.prodMk (continuous_collapse.comp (f := fun t : ℝ =>
        (X (σ * t), σ * t + T (X (σ * t), σ * t))) (hcont.fst.prodMk
          ((continuous_const.mul continuous_id).add hcont.snd))))
  have hspot : ∀ t, switchLine X T σ t ∉ spots := fun t h =>
    hshift (σ * t) ((collapse_mem_spots_iff _ _).1 h)
  have hlift : ∀ t, liftPoint (switchLine X T σ t) = (X (σ * t), σ * t + T (X (σ * t), σ * t)) ∧
      hg.fullSheet (liftPoint (switchLine X T σ t)) = hg.fullSheet (X (σ * t), σ * t) := fun t => by
    have h := liftPoint_collapse (hshift (σ * t))
    refine ⟨h, ?_⟩
    rw [switchLine, h]
    exact fullSheet_add_of_turn hg m (hslit _) (hTturn _ (hslit _))
  -- simple
  have hinj : ∀ s t, ∀ a b : ℤ, switchLine X T σ t = switchLine X T σ s + (a + b * Complex.I) →
      ∃ j : ℤ, t = s + j := by
    intro s t a b h
    have h' := liftPoint_add_int (hspot s) a b
    rw [← h, (hlift t).1, (hlift s).1] at h'
    obtain ⟨hx, hy⟩ := Prod.ext_iff.1 h'
    simp only at hx hy
    -- the same point, so the same angle of the turn
    have hz : hg.fullSheet (X (σ * t), σ * t) = hg.fullSheet (X (σ * s), σ * s) := by
      rw [← (hlift t).2, h, liftPoint_add_int (hspot s), hg.fullSheet_add_int, (hlift s).2]
    obtain ⟨k, hk⟩ := hTturn _ (hslit (σ * t))
    obtain ⟨k', hk'⟩ := hTturn _ (hslit (σ * s))
    rw [hz, hk'] at hk
    refine ⟨σ * (b - k' + k), ?_⟩
    have hTk : T (X (σ * t), σ * t) = T (X (σ * s), σ * s) + k' - k := by
      nlinarith [Real.pi_pos]
    have e : (σ : ℝ) * t = σ * s + ((b - k' + k : ℤ) : ℝ) := by
      push_cast
      linarith
    push_cast at e ⊢
    linear_combination (σ : ℝ) * e - t * hσσ + s * hσσ
  -- the band line
  set g₁ : ℝ → ℂ := fun t => ⟨X (σ * t), collapse (X (σ * t)) (σ * t) + S (X (σ * t))⟩ with hg₁
  have hg₁c : Continuous g₁ :=
    Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ =>
      (X (σ * t), collapse (X (σ * t)) (σ * t) + S (X (σ * t))))
      (hcont.fst.prodMk ((continuous_collapse.comp (f := fun t : ℝ => (X (σ * t), (σ : ℝ) * t))
        (hcont.fst.prodMk (continuous_const.mul continuous_id))).add (hSc.comp hcont.fst)))
  have hper₁ : ∀ t, g₁ (t + 1) = g₁ t + v := fun t => by
    have e : (σ : ℝ) * (t + 1) = σ * t + (σ : ℤ) := by ring
    apply Complex.ext
    · simp only [g₁, e, hXp, hv]
      simp
    · simp only [g₁, e, hXp, hcol, collapse_add_int, hSper, hv]
      simp
      ring
  -- on the lines through the spots the two lines differ by whole numbers
  have hsame : ∀ t, Real.sin (2 * π * X (σ * t)) = 0 →
      (switchLine X T σ t).im = (g₁ t).im ∧ g₁ t ∉ spots := fun t h0 => by
    obtain ⟨k, hk⟩ := hhalf _ h0
    obtain ⟨n, hn, hn'⟩ := hTint _ (hslit (σ * t)) k hk
    have e : (switchLine X T σ t).im = (g₁ t).im := by
      show collapse _ _ = collapse _ _ + S _
      rw [hn, hn', collapse_add_int]
    refine ⟨e, fun hs => hspot t ?_⟩
    rwa [show switchLine X T σ t = g₁ t from Complex.ext rfl e]
  refine ⟨hgc, hper, hspot, hinj, hlift, g₁,
    ⟨fun x => (1 - (x.1 : ℂ)) * switchLine X T σ x.2 + (x.1 : ℂ) * g₁ x.2,
      by fun_prop, fun t => by simp, fun t => by simp, fun r t => by simp only [hper, hper₁]; ring,
      fun r t hs => ?_⟩,
    hg₁c, hper₁, fun t hbar => ?_, fun s t a b h => ?_⟩
  · have hre : ((1 - (r : ℂ)) * switchLine X T σ t + (r : ℂ) * g₁ t).re = X (σ * t) := by
      simp [switchLine, g₁]
      ring
    obtain ⟨j, n, hj, hn⟩ := hs
    rw [hre] at hj
    obtain ⟨e, hno⟩ := hsame t (by
      rw [hj, show 2 * π * ((j : ℝ) / 2) = j * π by ring, Real.sin_int_mul_pi])
    refine hno ⟨j, n, hj, ?_⟩
    have e' : ((1 - (r : ℂ)) * switchLine X T σ t + (r : ℂ) * g₁ t).im = (g₁ t).im := by
      simp [e]
      ring
    rw [← e', hn]
  · obtain ⟨k, n, hk, hx, hy⟩ := hbar
    set ψ : ℝ := σ * t with hψ
    have hx' : X ψ ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) := hx
    have hcos : 0 < Real.cos (2 * π * ψ) := not_le.1 fun h => hoff ψ k h hk hx'
    -- over the strip the staircase is that of the barriers, up to whole numbers
    obtain ⟨N, hN⟩ : ∃ N : ℤ, S (X ψ) = m i * (2 * X ψ - k) + N := by
      have hkp := (stripPart_eq_iff hi k).1 hk
      obtain ⟨l, rfl⟩ := hkp
      push_cast at hx' ⊢
      obtain rfl | rfl : i = 1 ∨ i = 2 := by fin_cases i <;> simp at hi ⊢
      · refine ⟨m 1 * l + m 2 * l, ?_⟩
        simp only [S, parity, if_true, Int.cast_zero, add_zero] at hx' ⊢
        rw [rise_of_mem 1 (m 1) (m := l)
            (by simp only [parity, if_true, Int.cast_zero]; constructor <;> linarith [hx'.1, hx'.2]),
          rise_of_mem_level 2 (m 2) (m := l - 1) (by
            simp only [parity, show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false]
            push_cast
            constructor <;> linarith [hx'.1, hx'.2])]
        simp only [parity, if_true]
        push_cast
        ring
      · refine ⟨m 2 * l + m 1 * (l + 1), ?_⟩
        simp only [S, parity, show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false,
          Int.cast_one] at hx' ⊢
        rw [rise_of_mem_level 1 (m 1) (m := l)
            (by simp only [parity, if_true, Int.cast_zero]; constructor <;> linarith [hx'.1, hx'.2]),
          rise_of_mem 2 (m 2) (m := l) (by
            simp only [parity, show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false]
            push_cast
            constructor <;> linarith [hx'.1, hx'.2])]
        simp only [parity, show ((2 : Fin 3) = 1) = False from eq_false (by decide), if_false]
        push_cast
        ring
    have hcint : collapse (X ψ) ψ = collapse (X ψ) (((n - N : ℤ) : ℝ) + 1 / 2 + 0) := by
      have h0 : stretch (width (X ψ)) 0 = 0 := by
        have := stretch_neg (width (X ψ)) 0
        rw [neg_zero] at this
        linarith
      rw [Blowup.collapse_of_mem _ _ (by norm_num) (by norm_num), h0, add_zero]
      simp only [g₁, ← hψ, hN] at hy
      push_cast
      linarith
    have heq := eq_of_collapse_eq hcint (hslit ψ)
    rw [heq, add_zero, show 2 * π * (((n - N : ℤ) : ℝ) + 1 / 2) =
      π + ((n - N : ℤ) : ℝ) * (2 * π) by ring, Real.cos_add_int_mul_two_pi, Real.cos_pi] at hcos
    linarith
  · have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp only [g₁, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      zero_add, sub_zero] at hx hy
    rw [hx, hSper, hcol] at hy
    have hy' : collapse (X (σ * s)) (σ * t) =
        collapse (X (σ * s)) (σ * s + ((b - (m 1 + m 2) * a : ℤ) : ℝ)) := by
      rw [collapse_add_int]
      push_cast at hy ⊢
      linarith
    have hs' : (X (σ * s), (σ : ℝ) * t) ∉ slits := fun hmem => hslit (σ * t) (by
      rw [hx]
      simpa using (add_int_mem_slits_iff (X (σ * s)) (σ * t) a 0).2 hmem)
    refine ⟨σ * (b - (m 1 + m 2) * a), ?_⟩
    have e := eq_of_collapse_eq hy' hs'
    push_cast at e ⊢
    linear_combination (σ : ℝ) * e - t * hσσ + s * hσσ

end Manifold3.SeifertBlocks

end
