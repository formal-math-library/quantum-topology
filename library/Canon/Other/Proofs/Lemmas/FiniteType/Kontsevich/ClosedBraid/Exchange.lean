import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PathTransport
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The exchange of two points on the line

Among distinct points of the real line two are exchanged by half a turn round their midpoint, in
either sense, in one unit of time; the others rest.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Kontsevich

variable {N : ℕ} (x : Fin N → ℝ) (a b : Fin N) (ccw : Bool)

/-- The points `x a` and `x b` turn through half a circle round their midpoint in one unit of
time, anticlockwise if `ccw`; the others rest. -/
def exchangePath (k : Fin N) (s : ℝ) : ℂ :=
  if k = a then ((x a + x b) / 2 : ℝ) +
      ((x a - x b) / 2 : ℝ) * Complex.exp (((if ccw then Real.pi else -Real.pi) * s : ℝ) *
          Complex.I)
  else if k = b then ((x a + x b) / 2 : ℝ) -
      ((x a - x b) / 2 : ℝ) * Complex.exp (((if ccw then Real.pi else -Real.pi) * s : ℝ) *
          Complex.I)
  else x k

/-- The exchange starts at the given points. -/
theorem exchangePath_zero (k : Fin N) : exchangePath x a b ccw k 0 = x k := by
  simp only [exchangePath]
  split_ifs with h₁ h₂ <;> simp [*] <;> ring

/-- The exchange ends with the two points exchanged. -/
theorem exchangePath_one (k : Fin N) : exchangePath x a b ccw k 1 = x (Equiv.swap a b k) := by
  have he : Complex.exp (((if ccw then Real.pi else -Real.pi) * 1 : ℝ) * Complex.I) = -1 := by
    cases ccw <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  simp only [exchangePath, he]
  split_ifs with h₁ h₂
  · subst h₁; simp; ring
  · subst h₂; simp; ring
  · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The points move smoothly. -/
theorem contDiff_exchangePath (k : Fin N) : ContDiff ℝ ∞ (exchangePath x a b ccw k) := by
  have he : ContDiff ℝ ∞ fun s : ℝ =>
      Complex.exp (((if ccw then Real.pi else -Real.pi) * s : ℝ) * Complex.I) :=
    (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  unfold exchangePath
  by_cases h₁ : k = a
  · simp only [if_pos h₁]
    exact contDiff_const.add (contDiff_const.mul he)
  by_cases h₂ : k = b
  · simp only [if_neg h₁, if_pos h₂]
    exact contDiff_const.sub (contDiff_const.mul he)
  · simp only [if_neg h₁, if_neg h₂]
    exact contDiff_const

/-- The points stay distinct. -/
theorem exchangePath_injective (hx : Function.Injective x) (hab : a ≠ b) (s : ℝ) :
    Function.Injective fun k => exchangePath x a b ccw k s := by
  set e := Complex.exp (((if ccw then Real.pi else -Real.pi) * s : ℝ) * Complex.I)
  set c : ℝ := (x a + x b) / 2 with hc_def
  set r : ℝ := (x a - x b) / 2 with hr_def
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr : r ≠ 0 := fun h => hab (hx (by linarith))
  have hne : ∀ (k : Fin N) (g : ℂ), k ≠ a → k ≠ b → ‖g‖ = 1 → (c : ℂ) + r * g ≠ x k := by
    intro k g ha hb hg h
    have h' : ‖((x k - c : ℝ) : ℂ)‖ = ‖(r : ℂ)‖ := by
      push_cast
      rw [← h, add_sub_cancel_left, norm_mul, hg, mul_one]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_eq_abs] at h'
    rcases h' with h' | h'
    · exact ha (hx (by linarith [hc_def, hr_def]))
    · exact hb (hx (by linarith [hc_def, hr_def]))
  have hg : ∀ k, (k = a ∧ exchangePath x a b ccw k s = c + r * e) ∨
      (k = b ∧ exchangePath x a b ccw k s = c + r * -e) ∨
      (k ≠ a ∧ k ≠ b ∧ exchangePath x a b ccw k s = x k) := fun k => by
    by_cases h₁ : k = a
    · exact Or.inl ⟨h₁, by simp [exchangePath, h₁, c, r, e]⟩
    by_cases h₂ : k = b
    · exact Or.inr (Or.inl ⟨h₂, by simp [exchangePath, h₂, hab.symm, c, r, e, sub_eq_add_neg]⟩)
    · exact Or.inr (Or.inr ⟨h₁, h₂, by simp [exchangePath, h₁, h₂]⟩)
  have hself : (c : ℂ) + r * e ≠ c + r * -e := fun h => by
    have h0 : (2 : ℂ) * r * e = 0 := by linear_combination h
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, hr, false_or] at h0
    simp [h0] at he
  intro k l h
  simp only at h
  rcases hg k with ⟨ka, ek⟩ | ⟨kb, ek⟩ | ⟨ka, kb, ek⟩ <;>
    rcases hg l with ⟨la, el⟩ | ⟨lb, el⟩ | ⟨la, lb, el⟩ <;> rw [ek, el] at h
  · rw [ka, la]
  · exact absurd h hself
  · exact absurd h (hne l e la lb he)
  · exact absurd h.symm hself
  · rw [kb, lb]
  · exact absurd h (hne l (-e) la lb (by rwa [norm_neg]))
  · exact absurd h.symm (hne k e ka kb he)
  · exact absurd h.symm (hne k (-e) ka kb (by rwa [norm_neg]))
  · exact hx (Complex.ofReal_injective h)

/-- The exchange is a distinct path. -/
theorem isDistinctPath_exchangePath (hx : Function.Injective x) (hab : a ≠ b) (p q : ℝ) :
    IsDistinctPath Finset.univ (exchangePath x a b ccw) p q := fun t _ =>
  ⟨fun k _ => ((contDiff_exchangePath x a b ccw k).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
    (exchangePath_injective x a b ccw hx hab t).injOn⟩

end Canon.Kontsevich
