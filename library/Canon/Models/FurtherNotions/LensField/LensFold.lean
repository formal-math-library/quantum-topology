/-
The map of pairs of complex numbers that folds the three-sphere along the diagonal roots of unity.
-/
import Canon.Models.FurtherNotions.LensField.TurnMap
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The fold along the diagonal roots of unity

Off the circle `z₂ = 0` the quotient of the three-sphere by the diagonal action of the `p`-th roots
of unity is again a part of the three-sphere: the first coordinate is turned back by the direction
of the second, and this direction is raised to the power `p`.

## Main definition

* `FurtherNotions.LensField.fold p c`: this map of pairs, where the direction `c` goes to `-1`.

## Main results

* `FurtherNotions.LensField.isTurn_fold`: it turns the two coordinates.
* `FurtherNotions.LensField.fold_eq_iff`: its fibres are the orbits.
-/

open scoped ContDiff Topology ComplexConjugate
open Filter
open NormedSpace (norm_normalize norm_smul_normalize normalize_smul_of_pos)

noncomputable section

namespace FurtherNotions.LensField

/-- The first coordinate turned back by the direction of the second, and the second with its
direction relative to `c` raised to the power `p` and reversed. -/
def fold (p : ℕ) (c : Circle) (w : ℂ × ℂ) : ℂ × ℂ :=
  (conj (NormedSpace.normalize w.2) * w.1,
    -(‖w.2‖ • (conj (c : ℂ) * NormedSpace.normalize w.2) ^ p))

private theorem normalize_mul (x y : ℂ) : NormedSpace.normalize (x * y) =
    NormedSpace.normalize x * NormedSpace.normalize y := by
  simp only [NormedSpace.normalize, norm_mul, mul_inv, smul_mul_smul_comm]

private theorem normalize_pow (x : ℂ) (n : ℕ) :
    NormedSpace.normalize (x ^ n) = NormedSpace.normalize x ^ n := by
  simp only [NormedSpace.normalize, norm_pow, smul_pow, inv_pow]

private theorem contDiffAt_normalize {x : ℂ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (NormedSpace.normalize : ℂ → ℂ) x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

private theorem conj_mul_self {x : ℂ} (hx : ‖x‖ = 1) : conj x * x = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hx, one_pow, Complex.ofReal_one]

variable {p : ℕ} {c : Circle}

/-- A point over a given one. -/
private theorem fold_mk {a b ρ : ℂ} (hb : b ≠ 0) (hρ : ‖ρ‖ = 1)
    (h : (conj (c : ℂ) * ρ) ^ p = -NormedSpace.normalize b) :
    fold p c (ρ * a, ‖b‖ • ρ) = (a, b) := by
  have h1 : NormedSpace.normalize (‖b‖ • ρ) = ρ := by
    rw [normalize_smul_of_pos (norm_pos_iff.2 hb), NormedSpace.normalize_eq_self_of_norm_eq_one hρ]
  rw [fold, h1, ← mul_assoc, conj_mul_self hρ, one_mul, h, norm_smul, norm_norm, hρ, mul_one,
    smul_neg, neg_neg, norm_smul_normalize]

/-- The fold keeps the second absolute value. -/
private theorem norm_fold_snd {w : ℂ × ℂ} (hw : w.2 ≠ 0) : ‖(fold p c w).2‖ = ‖w.2‖ := by
  rw [fold, norm_neg, norm_smul, norm_pow, norm_mul, Complex.norm_conj, norm_normalize hw,
    Circle.norm_coe, one_mul, one_pow, mul_one, norm_norm]

/-- **The fibres of the fold** are the orbits of the diagonal action of the roots of unity. -/
theorem fold_eq_iff {w w' : ℂ × ℂ} (hw : w.2 ≠ 0) (hw' : w'.2 ≠ 0) :
    fold p c w = fold p c w' ↔ ∃ ζ : Circle, ζ ^ p = 1 ∧ w' = ((ζ : ℂ) * w.1, (ζ : ℂ) * w.2) := by
  have hcc : conj (c : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by
    rw [Complex.norm_conj, Circle.norm_coe]
    exact one_ne_zero)
  constructor
  · intro h
    set d := NormedSpace.normalize w.2 with hd
    set d' := NormedSpace.normalize w'.2 with hd'
    have hd1 : ‖d‖ = 1 := norm_normalize hw
    have hd1' : ‖d'‖ = 1 := norm_normalize hw'
    have hn : ‖w.2‖ = ‖w'.2‖ := by rw [← norm_fold_snd hw, ← norm_fold_snd hw', h]
    have h1 : conj d * w.1 = conj d' * w'.1 := congrArg Prod.fst h
    have h2 : ‖w.2‖ • (conj (c : ℂ) * d) ^ p = ‖w'.2‖ • (conj (c : ℂ) * d') ^ p :=
      neg_injective (congrArg Prod.snd h)
    rw [← hn, smul_right_inj (norm_ne_zero_iff.2 hw), mul_pow, mul_pow,
      mul_right_inj' (pow_ne_zero p hcc)] at h2
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = conj d * d' := ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Complex.norm_conj, hd1, hd1', one_mul])⟩, rfl⟩
    refine ⟨ζ, Circle.ext ?_, Prod.ext ?_ ?_⟩
    · rw [Circle.coe_pow, Circle.coe_one, hζ, mul_pow, ← h2, ← mul_pow, conj_mul_self hd1, one_pow]
    · show w'.1 = ζ * w.1
      rw [hζ, mul_right_comm, h1, mul_right_comm, conj_mul_self hd1', one_mul]
    · show w'.2 = ζ * w.2
      rw [hζ, ← norm_smul_normalize w.2, ← hd, mul_smul_comm, mul_right_comm, conj_mul_self hd1,
        one_mul, hn, norm_smul_normalize]
  · rintro ⟨ζ, hζ, rfl⟩
    have h1 : NormedSpace.normalize ((ζ : ℂ) * w.2) = ζ * NormedSpace.normalize w.2 := by
      rw [normalize_mul, NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe ζ)]
    have h2 : (ζ : ℂ) ^ p = 1 := by rw [← Circle.coe_pow, hζ, Circle.coe_one]
    refine Prod.ext ?_ ?_
    · simp only [fold]
      rw [h1, map_mul, mul_mul_mul_comm, conj_mul_self (Circle.norm_coe ζ), one_mul]
    · simp only [fold]
      rw [h1, norm_mul, Circle.norm_coe, one_mul, mul_left_comm, mul_pow (ζ : ℂ), h2, one_mul]

/-- The points whose second coordinate goes to the negative half-line. -/
theorem fold_snd_neg_iff {w : ℂ × ℂ} (hw : w.2 ≠ 0) :
    (fold p c w).2.im = 0 ∧ (fold p c w).2.re < 0 ↔
      ∃ ζ : Circle, ζ ^ p = 1 ∧ ζ * NormedSpace.normalize w.2 = c := by
  set d := NormedSpace.normalize w.2 with hd
  have hd1 : ‖d‖ = 1 := norm_normalize hw
  have hn := norm_pos_iff.2 hw
  have h1 : (fold p c w).2.im = 0 ∧ (fold p c w).2.re < 0 ↔ (conj (c : ℂ) * d) ^ p = 1 := by
    have h2 : ‖(conj (c : ℂ) * d) ^ p‖ = 1 := by
      rw [norm_pow, norm_mul, Complex.norm_conj, Circle.norm_coe, hd1, one_mul, one_pow]
    rw [fold, ← hd]
    generalize (conj (c : ℂ) * d) ^ p = x at h2 ⊢
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at h2
    simp only [Complex.neg_im, Complex.neg_re, Complex.smul_im, Complex.smul_re, smul_eq_mul,
      neg_eq_zero, neg_lt_zero, mul_eq_zero, hn.ne', false_or, mul_pos_iff_of_pos_left hn]
    refine ⟨fun ⟨h3, h4⟩ => Complex.ext ?_ h3, fun h => by simp [h]⟩
    rw [h3] at h2
    rw [Complex.one_re]
    nlinarith
  rw [h1]
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = c * conj d := ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Complex.norm_conj, hd1, Circle.norm_coe, one_mul])⟩, rfl⟩
    refine ⟨ζ, Circle.ext ?_, by rw [hζ, mul_assoc, conj_mul_self hd1, mul_one]⟩
    rw [Circle.coe_pow, Circle.coe_one, hζ, ← Complex.conj_conj (c : ℂ), ← map_mul, ← map_pow, h,
      map_one]
  · rintro ⟨ζ, hζ, hc⟩
    have h2 : (ζ : ℂ) ^ p = 1 := by rw [← Circle.coe_pow, hζ, Circle.coe_one]
    rw [← hc, map_mul, mul_assoc, conj_mul_self hd1, mul_one, ← map_pow, h2, map_one]

variable (hp : p ≠ 0)

include hp

/-- **The fold turns the two coordinates.** -/
theorem isTurn_fold : IsTurn {w | w.2 ≠ 0} (fold p c) where
  isOpen := isOpen_ne_fun continuous_snd continuous_const
  contDiffAt w hw := by
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => NormedSpace.normalize w.2) w :=
      (contDiffAt_normalize hw).comp w contDiffAt_snd
    exact ((Complex.conjCLE.contDiff.contDiffAt.comp w h1).mul contDiffAt_fst).prodMk
      ((contDiffAt_snd.norm ℝ hw).smul ((contDiffAt_const.mul h1).pow p)).neg
  norm_fst w hw := by
    rw [fold, norm_mul, Complex.norm_conj, norm_normalize hw, one_mul]
  norm_snd w hw := norm_fold_snd hw
  apply_smul w hw a b ha hb := by
    rw [fold, normalize_smul_of_pos hb, norm_smul, Real.norm_of_nonneg hb.le, mul_smul_comm,
      mul_smul, ← smul_neg]
    rfl
  exists_section w hw := by
    set d := NormedSpace.normalize w.2 with hd
    set b₀ := (fold p c w).2 with hb₀
    have hd1 : ‖d‖ = 1 := norm_normalize hw
    have hb0 : b₀ ≠ 0 := norm_ne_zero_iff.1 (norm_fold_snd hw ▸ norm_ne_zero_iff.2 hw)
    let ρ : ℂ → ℂ := fun b => NormedSpace.normalize (d * Complex.exp (Complex.log (b / b₀) / p))
    have hne : ∀ b, d * Complex.exp (Complex.log (b / b₀) / p) ≠ 0 := fun b =>
      mul_ne_zero (norm_ne_zero_iff.1 (hd1 ▸ one_ne_zero)) (Complex.exp_ne_zero _)
    have hρ0 : ρ b₀ = d := by
      simp only [ρ]
      rw [div_self hb0, Complex.log_one, zero_div, Complex.exp_zero, mul_one,
        NormedSpace.normalize_eq_self_of_norm_eq_one hd1]
    have hρ : ContDiffAt ℝ ∞ ρ b₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun b : ℂ => Complex.log (b / b₀)) b₀ := by
        refine ContDiffAt.comp b₀ (g := Complex.log) ?_ (contDiffAt_id.div_const _)
        exact (Complex.contDiffAt_log (x := b₀ / b₀) (by
          rw [div_self hb0]
          exact Complex.one_mem_slitPlane)).restrict_scalars ℝ
      exact ContDiffAt.comp b₀ (contDiffAt_normalize (hne b₀)) (contDiffAt_const.mul
        (Complex.contDiff_exp.contDiffAt.comp b₀ (h1.div_const _)))
    refine ⟨fun z => (ρ z.2 * z.1, ‖z.2‖ • ρ z.2), ?_, ?_, ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ρ z.2) (fold p c w) :=
        ContDiffAt.comp (fold p c w) hρ contDiffAt_snd
      exact (h1.mul contDiffAt_fst).prodMk ((contDiffAt_snd.norm ℝ hb0).smul h1)
    · beta_reduce
      rw [← hb₀, hρ0, norm_fold_snd hw, norm_smul_normalize, fold, ← hd, ← mul_assoc, mul_comm d,
        conj_mul_self hd1, one_mul]
    · filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hb0)] with z hz
      have hz1 : ‖ρ z.2‖ = 1 := norm_normalize (hne z.2)
      refine ⟨smul_ne_zero (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.1 (hz1 ▸ one_ne_zero)),
        fold_mk hz hz1 ?_⟩
      have h1 : (d * Complex.exp (Complex.log (z.2 / b₀) / p)) ^ p = d ^ p * (z.2 / b₀) := by
        rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp),
          Complex.exp_log (div_ne_zero hz hb0)]
      have h2 : (conj (c : ℂ) * d) ^ p * (z.2 / b₀) = -(‖w.2‖⁻¹ • z.2) := by
        have h3 : (conj (c : ℂ) * d) ^ p ≠ 0 := norm_ne_zero_iff.1 (by
          rw [norm_pow, norm_mul, Complex.norm_conj, Circle.norm_coe, hd1, one_mul, one_pow]
          exact one_ne_zero)
        have h4 : (‖w.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
        rw [hb₀, fold, ← hd, Complex.real_smul, Complex.real_smul]
        push_cast
        field_simp
      have h5 : NormedSpace.normalize (conj (c : ℂ)) = conj (c : ℂ) :=
        NormedSpace.normalize_eq_self_of_norm_eq_one (by rw [Complex.norm_conj, Circle.norm_coe])
      rw [mul_pow, ← normalize_pow, h1, ← h5, ← normalize_pow, ← normalize_mul, ← mul_assoc,
        ← mul_pow, h2, NormedSpace.normalize_neg,
        normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hw))]

/-- The fold is onto. -/
theorem exists_fold_eq {z : ℂ × ℂ} (hz : z.2 ≠ 0) : ∃ w : ℂ × ℂ, w.2 ≠ 0 ∧ fold p c w = z := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-NormedSpace.normalize z.2) (pos_of_ne_zero hp)
  have hx1 : ‖x‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg x) hp, ← norm_pow, hx, norm_neg, norm_normalize hz]
  have hcx : ‖(c : ℂ) * x‖ = 1 := by rw [norm_mul, Circle.norm_coe, hx1, one_mul]
  refine ⟨((c : ℂ) * x * z.1, ‖z.2‖ • ((c : ℂ) * x)), ?_, fold_mk hz hcx ?_⟩
  · exact smul_ne_zero (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.1 (hcx ▸ one_ne_zero))
  · rw [← mul_assoc, conj_mul_self (Circle.norm_coe c), one_mul, hx]

end FurtherNotions.LensField

end
