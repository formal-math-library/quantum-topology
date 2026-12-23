/-
A level periodic line is homotopic off the spots to a band line.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.FreeArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripStraighten

/-!
# Level lines

A simple periodic line that is level relative to the winding `d` in the strips of part `i` and
crosses one of them leaves an arc free in each of these strips. The periodic homeomorphism that
straightens the arcs keeps every point of a side and every open strip, so the linear homotopy to
the image of the line avoids the spots, and the image is a band line.

## Main results

* `Manifold3.SeifertIsotopy.exists_bandLine_of_levelIn`
-/

open Set Function Topology Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

open BandCoord

/-- **A level line is homotopic to a band line.** -/
theorem exists_bandLine_of_levelIn {i : Fin 3} (hi : i ≠ 0) {d p q : ℤ} (hp : p ≠ 0) {g : ℝ → ℂ}
    (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t + (p + q * I))
    (hsimple : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j)
    (hoff : ∀ t, g t ∉ spots) (hlev : ∀ k, stripPart k = i → IsLevelIn d k g)
    (hpass : ∃ k, stripPart k = i ∧ ∃ a b : ℝ, a < b ∧
      ((g a).re = (k : ℝ) / 2 ∧ (g b).re = ((k : ℝ) + 1) / 2 ∨
        (g a).re = ((k : ℝ) + 1) / 2 ∧ (g b).re = (k : ℝ) / 2) ∧
      ∀ u ∈ Ioo a b, (g u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) :
    ∃ g₁, IsBandLine i d (p + q * I) g₁ ∧ IsPeriodicHomotopy spots (p + q * I) g g₁ := by
  obtain ⟨l, hl, hl0, hl1, hll, hfree⟩ :=
    exists_free_arc hi hp hg hper hsimple hoff hlev hpass
  obtain ⟨H, hH0, hHper, hHl⟩ := hl.exists_periodic_straighten hl0 hl1 hll
  set c : ℝ := (parity i : ℝ) / 2 with hc
  -- the straightening on all strips of the part
  set ψ : ℂ → ℂ := fun z =>
    cellPt i (H (((2 * Int.fract (z.re - c) : ℝ) : ℂ) + (z.im : ℂ) * I)) + (⌊z.re - c⌋ : ℂ)
  set w : ℂ → ℂ := fun z => ((2 * Int.fract (z.re - c) : ℝ) : ℂ) + (z.im : ℂ) * I
  have hw : ∀ z, cellPt i (w z) + (⌊z.re - c⌋ : ℂ) = z := fun z => by
    have := Int.floor_add_fract (z.re - c)
    apply Complex.ext <;> simp [w, ← hc]
    linarith
  have hψe : ∀ z, ψ z = cellPt i (H (w z)) + (⌊z.re - c⌋ : ℂ) := fun _ => rfl
  have hψc : Continuous ψ := by
    set δ : ℂ → ℝ → ℂ := fun z x => cellPt i (H (((2 * x : ℝ) : ℂ) + (z.im : ℂ) * I)) -
      cellPt i (((2 * x : ℝ) : ℂ) + (z.im : ℂ) * I)
    have hδ : Continuous (uncurry δ) := by
      simp only [δ, uncurry_def, cellPt]
      fun_prop
    have hδ0 : ∀ z x, x = 0 ∨ x = 1 → δ z x = 0 := fun z x hx => by
      simp only [δ]
      rw [hH0 _ (by rcases hx with rfl | rfl <;> simp), sub_self]
    have e : ψ = fun z => z + δ z (Int.fract (z.re - c)) := funext fun z => by
      simp only [δ]
      rw [hψe]
      conv_rhs => arg 1; rw [← hw z]
      simp only [w]
      ring
    rw [e]
    exact continuous_id.add ((hδ.continuousOn.comp_fract (s := fun z : ℂ => z.re - c)
      (by fun_prop)) fun z => (hδ0 z 0 (Or.inl rfl)).trans (hδ0 z 1 (Or.inr rfl)).symm)
  have hψadd : ∀ z (m n : ℤ), ψ (z + (m + n * I)) = ψ z + (m + n * I) := fun z m n => by
    have e : w (z + (m + n * I)) = w z + (n : ℂ) * I := by
      apply Complex.ext <;> simp [w, show z.re + m - c = z.re - c + m by ring]
    rw [hψe, hψe, e, hHper, cellPt_add_int]
    simp [show z.re + (m : ℝ) - c = z.re - c + m by ring]
    ring
  have hHmem : ∀ x : ℂ, (H x).re ∈ Ioo (0 : ℝ) 1 ↔ x.re ∈ Ioo (0 : ℝ) 1 := fun x => by
    constructor
    · intro h
      by_contra h'
      exact h' (hH0 x h' ▸ h)
    · intro h
      by_contra h'
      exact h' (by rw [H.injective (hH0 _ h')]; exact h)
  have hcell : ∀ z, ⌊(ψ z).re - c⌋ = ⌊z.re - c⌋ ∧ w (ψ z) = H (w z) := fun z => by
    by_cases h : (w z).re ∈ Ioo (0 : ℝ) 1
    · have h' := (hHmem _).2 h
      have e : (ψ z).re - c = (H (w z)).re / 2 + ⌊z.re - c⌋ := by
        rw [hψe]
        simp [← hc]
        ring
      have hfl : ⌊(ψ z).re - c⌋ = ⌊z.re - c⌋ := by
        rw [e, Int.floor_add_intCast,
          Int.floor_eq_zero_iff.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩, zero_add]
      refine ⟨hfl, Complex.ext ?_ ?_⟩
      · have hf := Int.floor_add_fract ((ψ z).re - c)
        rw [hfl] at hf
        have hre : (w (ψ z)).re = 2 * Int.fract ((ψ z).re - c) := by simp [w]
        linarith
      · simp [w, hψe]
    · have hfix := hH0 _ h
      have e : ψ z = z := by rw [hψe, hfix, hw]
      rw [e, hfix]
      exact ⟨rfl, rfl⟩
  have hψinj : Injective ψ := fun y z h => by
    obtain ⟨fy, wy⟩ := hcell y
    obtain ⟨fz, wz⟩ := hcell z
    rw [h] at fy wy
    rw [← hw y, ← hw z, H.injective (wy.symm.trans wz), fy.symm.trans fz]
  have hadd' : ∀ z (m n : ℤ), ψ z + (m + n * I) = ψ (z + (m + n * I)) := fun z m n => (hψadd z m n).symm
  refine ⟨ψ ∘ g, ⟨hψc.comp hg, fun t => by simp only [comp_apply, hper, hψadd], fun t hmem => ?_,
    fun s t m n h => hsimple s t m n (hψinj (h.trans (hadd' _ _ _)))⟩, ?_⟩
  · -- the barriers are the images of the free arcs
    obtain ⟨k, n, hk, hks, him⟩ := hmem
    obtain ⟨m, rfl⟩ := (stripPart_eq_iff hi _).1 hk
    simp only [comp_apply] at hks him
    simp only [spotStrip, mem_setOf_eq, mem_Icc, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hks
    set x := 2 * (ψ (g t)).re - ((2 * m + parity i : ℤ) : ℝ) with hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := by
      rw [hx]; push_cast; constructor <;> linarith
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ Icc (0 : ℝ) 1, (H (l u)).re = x := by
      have hc := (continuous_re.comp H.continuous).comp_continuousOn hl.continuousOn
      have := intermediate_value_Icc zero_le_one hc
      simp only [comp_apply, hH0 _ (by simp [hl0] : (l 0).re ∉ Ioo (0 : ℝ) 1),
        hH0 _ (by simp [hl1] : (l 1).re ∉ Ioo (0 : ℝ) 1)] at this
      simp only [hl0, hl1, zero_re, add_re, one_re, mul_re, intCast_re, I_re, intCast_im, I_im,
        mul_zero, zero_mul, sub_zero, add_zero] at this
      obtain ⟨u, hu, hux⟩ := this hx01
      exact ⟨u, hu, hux⟩
    have e : ψ (g t) = cellPt i (H (l u)) + ((m : ℂ) + (n : ℂ) * I) := by
      apply Complex.ext
      · simp [hux, hx, ← hc]
        push_cast
        rw [hc]
        ring
      · simp [hHl u hu, hux, hx, him]
        ring
    have e' : cellPt i (H (l u)) = ψ (cellPt i (l u)) := by
      obtain ⟨hr0, hr1⟩ := hl.re_mem_Icc hu
      have hfr : Int.fract ((cellPt i (l u)).re - c) = (l u).re / 2 := by
        rw [cellPt_re, ← hc, add_sub_cancel_left, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      have hwl : w (cellPt i (l u)) = l u :=
        Complex.ext (by simp only [w, hfr, add_re, ofReal_re]; simp; ring) (by simp [w])
      have hfl : ⌊(cellPt i (l u)).re - c⌋ = 0 := by
        rw [cellPt_re, ← hc, add_sub_cancel_left, Int.floor_eq_zero_iff]
        exact ⟨by linarith, by linarith⟩
      rw [hψe, hwl, hfl, Int.cast_zero, add_zero]
    rw [e', ← hψadd] at e
    refine hfree u hu t (-m) (-n) ?_
    rw [hψinj e]
    push_cast
    ring
  · -- the linear homotopy keeps off the spots
    set u : ℝ → ℝ := fun s => max 0 (min 1 s)
    refine ⟨fun x => (1 - u x.1 : ℂ) * g x.2 + (u x.1 : ℂ) * ψ (g x.2), by fun_prop,
      fun t => by simp [u], fun t => by simp [u], fun s t => by simp only [hper, hψadd]; ring,
      fun s t hmem => ?_⟩
    have hu0 : 0 ≤ u s := le_max_left _ _
    have hu1 : u s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    by_cases h : (w (g t)).re ∈ Ioo (0 : ℝ) 1
    swap
    · have e : ψ (g t) = g t := by rw [hψe, hH0 _ h, hw]
      refine hoff t ?_
      rw [show g t = (1 - u s : ℂ) * g t + (u s : ℂ) * ψ (g t) by rw [e]; ring]
      exact hmem
    have h' := (hHmem _).2 h
    obtain ⟨hfl, hwψ⟩ := hcell (g t)
    rw [← hwψ] at h'
    obtain ⟨k, n, hk, -⟩ := hmem
    have f1 := Int.floor_add_fract ((g t).re - c)
    have f2 := Int.floor_add_fract ((ψ (g t)).re - c)
    simp [w] at h h'
    simp at hk
    have h1 : ((0 : ℤ) : ℝ) < (k - parity i - 2 * ⌊(g t).re - c⌋ : ℤ) := by
      push_cast; rw [hfl] at f2; rcases hu0.eq_or_lt with e | e <;> nlinarith [h.1, h'.1]
    have h2 : ((k - parity i - 2 * ⌊(g t).re - c⌋ : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast; rw [hfl] at f2; rcases hu0.eq_or_lt with e | e <;> nlinarith [h.2, h'.2]
    norm_cast at h1 h2
    omega

end Manifold3.SeifertIsotopy

end
