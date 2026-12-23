/-
Geometric braids with any permutation, and their cobordisms.
-/
import Canon.Models.BraidShell

/-!
# Every braid has a cobordism, every permutation is that of a braid

The strands of a cable reach any admissible places along straight lines of the real axis, lifted
to heights that are different for different strands.

## Main results

* `Lasagna.exists_cableBraid_perm`: every permutation of the copies is that of a geometric braid.
* `Lasagna.exists_diagram_isBraid`: every geometric braid has its cobordism.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A bound below one for the disc coordinates of the strands. -/
theorem exists_norm_point_le :
    ∃ R : ℝ, R < 1 ∧ ∀ a : Strand k, ‖a.point‖ ≤ R := by
  have h : ∀ a : Strand k, ∀ᶠ R : ℝ in nhdsWithin 1 (Set.Iio 1), ‖a.point‖ ≤ R := fun a => by
    have h1 : ‖a.point‖ < 1 := by
      have key : ∀ j : ℕ, ‖(copyRadius j : ℂ)‖ < 1 := fun j => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Strand.copyRadius_pos j)]
        exact (div_lt_one (by positivity)).2 (by linarith)
      obtain ⟨i, j | j⟩ := a <;> simp only [Strand.point, Sum.elim_inl, Sum.elim_inr, norm_neg] <;>
        exact key j
    exact ((eventually_gt_nhds h1).filter_mono nhdsWithin_le_nhds).mono fun R hR => hR.le
  obtain ⟨R, hR, hlt⟩ := ((Filter.eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨R, hlt, hR⟩

/-- **Every permutation of the copies is that of a geometric braid.** -/
theorem exists_cableBraid_perm (σ : CablePerm k) : ∃ b : CableBraid k, b.perm = σ := by
  obtain ⟨R, hR, hle⟩ := exists_norm_point_le (k := k)
  let e := Fintype.equivFin (Strand k)
  let ε : ℝ := (1 - R) / ((Fintype.card (Strand k) : ℝ) + 1)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  let h : Strand k → ℝ := fun a => ε * ((e a : ℕ) + 1)
  have hh : ∀ a, 0 ≤ h a ∧ h a < 1 - R := by
    intro a
    refine ⟨by positivity, ?_⟩
    have h1 : ((e a : ℕ) : ℝ) + 1 ≤ (Fintype.card (Strand k) : ℝ) := by exact_mod_cast (e a).2
    have h2 : ε * ((Fintype.card (Strand k) : ℝ) + 1) = 1 - R :=
      div_mul_cancel₀ _ (by positivity)
    show ε * _ < _
    nlinarith
  let u : ℝ → ℝ := fun ρ => 2 * ρ - 1
  let γ : Strand k → ℝ → ℂ := fun a ρ =>
    (1 - u ρ : ℂ) * a.point + (u ρ : ℂ) * (σ.onStrands a).point +
      ((h a * (4 * u ρ * (1 - u ρ)) : ℝ) : ℂ) * Complex.I
  have him : ∀ a : Strand k, a.point.im = 0 := by
    rintro ⟨i, j | j⟩ <;> simp [Strand.point]
  refine ⟨⟨σ, γ, fun a => ?_, fun a => ⟨?_, ?_⟩, fun a ρ hρ => ?_, fun a b ρ hρ hab he => ?_⟩, rfl⟩
  · have hu : ContDiff ℝ ∞ u := (contDiff_const.mul contDiff_id).sub contDiff_const
    have hu' : ContDiff ℝ ∞ fun ρ => (u ρ : ℂ) := Complex.ofRealCLM.contDiff.comp hu
    exact (((contDiff_const.sub hu').mul contDiff_const).add (hu'.mul contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_const.mul hu).mul (contDiff_const.sub hu)))).mul contDiff_const)
  · norm_num [γ, u]
  · norm_num [γ, u]
  · have h0 : 0 ≤ u ρ := by simp only [u]; linarith [hρ.1]
    have h1 : u ρ ≤ 1 := by simp only [u]; linarith [hρ.2]
    have ha := hh a
    have hb : 4 * u ρ * (1 - u ρ) ≤ 1 := by nlinarith [sq_nonneg (2 * u ρ - 1)]
    have hb0 : 0 ≤ 4 * u ρ * (1 - u ρ) := by nlinarith
    calc ‖γ a ρ‖ ≤ (1 - u ρ) * ‖a.point‖ + u ρ * ‖(σ.onStrands a).point‖ +
          h a * (4 * u ρ * (1 - u ρ)) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
            · rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
                Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
                Real.norm_of_nonneg (by linarith)]
            · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg ha.1 hb0)]
      _ ≤ (1 - u ρ) * R + u ρ * R + h a :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hle _) (by linarith))
              (mul_le_mul_of_nonneg_left (hle _) h0)) (mul_le_of_le_one_right ha.1 hb)
      _ < 1 := by linarith
  · have hIm := congrArg Complex.im he
    simp only [γ, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, him, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one] at hIm
    rcases eq_or_ne (4 * u ρ * (1 - u ρ)) 0 with h0 | h0
    · simp only [γ, h0, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at he
      rcases mul_eq_zero.1 h0 with h1 | h1
      · have hu : u ρ = 0 := by linarith
        simp only [hu, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero] at he
        exact Strand.point_injective hab he
      · have hu : u ρ = 1 := by linarith
        simp only [hu, Complex.ofReal_one, sub_self, one_mul, zero_mul, zero_add] at he
        refine σ.onStrands.injective (Strand.point_injective ?_ he)
        rw [(BraidShell.onStrands_fst σ a).1, (BraidShell.onStrands_fst σ b).1, hab]
    · have h2 := mul_right_cancel₀ h0 hIm
      have h3 := mul_left_cancel₀ hε.ne' h2
      exact e.injective (Fin.ext (by exact_mod_cast add_right_cancel h3))

/-- **Every geometric braid has its cobordism.** -/
theorem exists_diagram_isBraid (T : Knot.Tube L) (b : CableBraid k) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), E.IsBraid T b := by
  obtain ⟨E, hb, hc, hn⟩ := BraidShell.exists_diagram T b.isBraidPath
  exact ⟨E, fun q _ => hb q, hc, hn⟩

end Lasagna

end
