/-
A transverse field along a lifted simple closed curve with a prescribed value near a point.
-/
import Canon.Lemmas.Skein.Punctured.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A transverse field along a lifted curve

Along a lifted simple closed curve there is a smooth periodic field of vectors transverse to the
curve which is equal, near the parameter `0`, to a given vector transverse to the curve there.

## Main results

* `Skein.Punctured.exists_periodic_cutoff`: a smooth function of period `1` which is `1` near the
  integers and `0` away from them.
* `Skein.Punctured.IsPLoop.exists_field`: the transverse field.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- **A periodic cut-off function.**  For `0 < r < 1 / 4` there is a smooth function `χ` with
`χ (s + 1) = χ s` and values in `[0, 1]` which is `1` for `|s| < r` and vanishes at every `s`
whose distance to the integers is at least `2 r`. -/
theorem exists_periodic_cutoff {r : ℝ} (hr : 0 < r) (hr' : 2 * r < 1 / 2) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, χ (s + 1) = χ s) ∧ (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, |s| < r → χ s = 1) ∧ ∀ s, χ s ≠ 0 → ∃ k : ℤ, |s - k| < 2 * r := by
  have hπ := Real.pi_pos
  have h3 : 3 * Real.pi * r ≤ Real.pi := by nlinarith
  have hBA : 0 < Real.cos (2 * Real.pi * r) - Real.cos (3 * Real.pi * r) :=
    sub_pos.2 (Real.strictAntiOn_cos ⟨by positivity, by nlinarith⟩ ⟨by positivity, h3⟩
      (by nlinarith))
  refine ⟨fun s => Real.smoothTransition ((Real.cos (2 * Real.pi * s) -
    Real.cos (3 * Real.pi * r)) / (Real.cos (2 * Real.pi * r) - Real.cos (3 * Real.pi * r))),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const _)
  · intro s
    simp only [mul_add, mul_one, Real.cos_add_two_pi]
  · exact fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro s hs
    refine Real.smoothTransition.one_of_one_le ((one_le_div hBA).2 (sub_le_sub_right ?_ _))
    have h1 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * |s|) := by
      rw [← Real.cos_abs (2 * Real.pi * s), abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [h1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  · intro s hs
    refine ⟨round s, ?_⟩
    by_contra hk
    rw [not_lt] at hk
    have ht : |s - round s| ≤ 1 / 2 := abs_sub_round s
    have h1 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * |s - round s|) := by
      rw [← Real.cos_sub_int_mul_two_pi _ (round s), ← Real.cos_abs,
        ← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      congr 2
      ring
    have h2 : Real.cos (2 * Real.pi * |s - round s|) ≤ Real.cos (3 * Real.pi * r) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    refine hs (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hBA.le))
    rw [h1]
    exact sub_nonpos.2 h2

/-- **A transverse field.**  If the vector `e` is linearly independent of the velocity of the
lifted simple closed curve `c` at the parameters `|s| < 2 r`, there is a smooth field `ν` along
`c` with `ν (s + 1) = ν s`, equal to `e` for `|s| < r`, and everywhere linearly independent of
the velocity. -/
theorem IsPLoop.exists_field {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {e : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (hr' : 2 * r < 1 / 2)
    (he : ∀ s, |s| < 2 * r → (deriv c s).1 * e.2 - (deriv c s).2 * e.1 ≠ 0) :
    ∃ ν : ℝ → ℝ × ℝ, ContDiff ℝ ∞ ν ∧ (∀ s, ν (s + 1) = ν s) ∧ (∀ s, |s| < r → ν s = e) ∧
      ∀ s, (deriv c s).1 * (ν s).2 - (deriv c s).2 * (ν s).1 ≠ 0 := by
  obtain ⟨χ, hχ, hχper, hχ01, hχ1, hχ0⟩ := exists_periodic_cutoff hr hr'
  -- the velocity is smooth and periodic
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc.1).2
  have hper : Function.Periodic (deriv c) 1 := by
    intro s
    have h1 : (fun t => c (t + 1)) = fun t => c t + ((w.1 : ℝ), (w.2 : ℝ)) := funext hc.2.1
    have h2 := deriv_comp_add_const c 1 s
    rw [h1, deriv_add_const] at h2
    exact h2.symm
  -- the determinant of the velocity and `e` keeps its sign for `|s| < 2 r`
  set D : ℝ → ℝ := fun s => (deriv c s).1 * e.2 - (deriv c s).2 * e.1 with hD
  have hDc : Continuous D :=
    ((continuous_fst.comp hd.continuous).mul continuous_const).sub
      ((continuous_snd.comp hd.continuous).mul continuous_const)
  have hsign : ∀ t, |t| < 2 * r → 0 < D 0 * D t := by
    intro t ht
    by_contra hneg
    rw [not_lt] at hneg
    have hmem : (0 : ℝ) ∈ uIcc (D 0) (D t) := by
      rcases mul_nonpos_iff.1 hneg with h | h
      · exact mem_uIcc.2 (Or.inr ⟨h.2, h.1⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h.1, h.2⟩)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hDc.continuousOn hmem
    have hs' : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
    exact he s (lt_of_le_of_lt hs' ht) hs0
  have hD0 : D 0 ≠ 0 := he 0 (by simpa using hr)
  refine ⟨fun s => χ s • e + (1 - χ s) • (D 0 • (-(deriv c s).2, (deriv c s).1)), ?_, ?_, ?_, ?_⟩
  · exact (hχ.smul contDiff_const).add ((contDiff_const.sub hχ).smul
      (((contDiff_snd.comp hd).neg.prodMk (contDiff_fst.comp hd)).const_smul (D 0)))
  · intro s
    simp only [hχper s, hper s]
  · intro s hs
    simp [hχ1 s hs]
  · intro s
    have hN : 0 < (deriv c s).1 ^ 2 + (deriv c s).2 ^ 2 := by
      have h0 := hc.2.2.1 s
      rcases eq_or_ne (deriv c s).1 0 with h1 | h1
      · have h2 : (deriv c s).2 ≠ 0 := fun h2 => h0 (Prod.ext h1 h2)
        positivity
      · positivity
    have hdet : (deriv c s).1 * (χ s • e + (1 - χ s) • (D 0 • (-(deriv c s).2, (deriv c s).1))).2 -
        (deriv c s).2 * (χ s • e + (1 - χ s) • (D 0 • (-(deriv c s).2, (deriv c s).1))).1 =
        χ s * D s + (1 - χ s) * (D 0 * ((deriv c s).1 ^ 2 + (deriv c s).2 ^ 2)) := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, hD]
      ring
    show (deriv c s).1 * (χ s • e + (1 - χ s) • (D 0 • (-(deriv c s).2, (deriv c s).1))).2 -
        (deriv c s).2 * (χ s • e + (1 - χ s) • (D 0 • (-(deriv c s).2, (deriv c s).1))).1 ≠ 0
    rw [hdet]
    intro h
    have hpos : 0 < D 0 * (χ s * D s + (1 - χ s) * (D 0 * ((deriv c s).1 ^ 2 +
        (deriv c s).2 ^ 2))) := by
      rcases eq_or_ne (χ s) 0 with h0 | h0
      · rw [h0]
        have : 0 < D 0 ^ 2 := by positivity
        nlinarith
      · obtain ⟨k, hk⟩ := hχ0 s h0
        have hDs : D s = D (s - k) := by
          have h := hper.sub_int_mul_eq (x := s) k
          rw [mul_one] at h
          simp only [hD, h]
        have h1 := hsign (s - k) hk
        have h2 : 0 < χ s := lt_of_le_of_ne (hχ01 s).1 (Ne.symm h0)
        have h3 : 0 ≤ 1 - χ s := sub_nonneg.2 (hχ01 s).2
        have h4 : 0 ≤ D 0 ^ 2 * ((deriv c s).1 ^ 2 + (deriv c s).2 ^ 2) := by positivity
        rw [hDs]
        nlinarith [mul_pos h2 h1, mul_nonneg h3 h4]
    rw [h, mul_zero] at hpos
    exact lt_irrefl _ hpos

end Skein.Punctured
