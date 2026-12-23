/-
The disc as a half disc, and as itself, with given angles for the pieces of the rim.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc

/-!
# Models of a disc with a chord

A disc with an arc on its rim is the upper half disc, the arc going linearly to the diameter and
the angle of the rest of the rim affinely to that of the half circle.  So a disc with two points
on its rim is the round disc with the two points at the ends of the horizontal diameter.

## Main results

* `SkeinStructure.Guts.exists_halfDisc_model`: the disc as a half disc.
* `SkeinStructure.Guts.exists_chord_model`: the disc with two given points opposite.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

open Surface (upperHalfDisc)

/-- The disc is the half disc, an arc of its rim along the diameter. -/
theorem exists_halfDisc_model {a b : ℝ} (hab : a < b) (hb : b < a + 2 * π) :
    ∃ u : closedBall (0 : ℂ) 1 ≃ₜ ↥upperHalfDisc,
      (∀ θ ∈ Icc a b, (u (anglePoint θ) : ℂ) = ((2 * (θ - a) / (b - a) - 1 : ℝ) : ℂ)) ∧
      (∀ θ ∈ Icc b (a + 2 * π),
        (u (anglePoint θ) : ℂ) = Circle.exp (π * (θ - b) / (a + 2 * π - b))) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ (u z : ℂ) ∈ frontier upperHalfDisc := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hM : 0 < a + 2 * π - b := sub_pos.2 hb
  let A : ℝ → ℂ := fun θ => ((2 * (θ - a) / (b - a) - 1 : ℝ) : ℂ)
  let C : ℝ → ℂ := fun θ => Circle.exp (π * (θ - b) / (a + 2 * π - b))
  have hAb : A b = 1 := by simp only [A, mul_div_assoc, div_self hL.ne']; norm_num
  have hCb : C b = 1 := by simp [C]
  let γ : ℝ → ℂ := fun t => if a + 2 * π * t ≤ b then A (a + 2 * π * t) else C (a + 2 * π * t)
  have hγC : ∀ t, b ≤ a + 2 * π * t → γ t = C (a + 2 * π * t) := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · simp only [γ, ← h, le_refl, if_true, hAb, hCb]
    · simp only [γ, not_le.2 h, if_false]
  have hAn : ∀ θ ∈ Icc a b, A θ ∈ upperHalfDisc ∧ (A θ).im = 0 := by
    intro θ hθ
    refine ⟨⟨?_, (Complex.ofReal_im _).ge⟩, Complex.ofReal_im _⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [div_nonneg (show (0 : ℝ) ≤ 2 * (θ - a) by linarith [hθ.1]) hL.le]
    · linarith [(div_le_iff₀ hL).2 (show 2 * (θ - a) ≤ 2 * (b - a) by linarith [hθ.2])]
  have hCn : ∀ θ ∈ Icc b (a + 2 * π), C θ ∈ upperHalfDisc := by
    intro θ hθ
    refine ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe _).le, ?_⟩
    simp only [mem_ofPred_eq, C, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    refine Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hθ.1])) hM.le) ?_
    rw [div_le_iff₀ hM]
    exact mul_le_mul_of_nonneg_left (by linarith [hθ.2]) Real.pi_pos.le
  have hγc : Continuous γ := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun t ht => ?_
    · exact Complex.continuous_ofReal.comp (by fun_prop)
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
    · show A (a + 2 * π * t) = C (a + 2 * π * t)
      rw [ht, hAb, hCb]
  have hend : γ 1 = -1 := by
    rw [hγC 1 (by linarith)]
    simp only [C]
    rw [mul_one, mul_div_assoc, div_self hM.ne', mul_one]
    simp [Circle.coe_exp]
  have himg : γ '' Icc (0 : ℝ) (1 : ℕ) = frontier upperHalfDisc := by
    ext z
    rw [Surface.mem_frontier_upperHalfDisc, Nat.cast_one]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases h : a + 2 * π * t ≤ b
      · simp only [γ, if_pos h]
        have := hAn _ ⟨le_add_of_nonneg_right (by positivity [ht.1]), h⟩
        exact ⟨this.1, Or.inr this.2⟩
      · simp only [γ, if_neg h]
        exact ⟨hCn _ ⟨(not_le.1 h).le, by nlinarith [ht.2, Real.pi_pos]⟩,
          Or.inl (Circle.norm_coe _)⟩
    · rintro ⟨⟨hz1, him⟩, hz | hz⟩
      · obtain ⟨t, ht, rfl⟩ := Surface.exists_rim_two_mul_eq one_ne_zero hz him
        rw [Nat.cast_one] at ht
        have hθ : a + 2 * π * ((b + t * (a + 2 * π - b) - a) / (2 * π))
            = b + t * (a + 2 * π - b) := by field_simp; ring
        refine ⟨(b + t * (a + 2 * π - b) - a) / (2 * π), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (by nlinarith [ht.1]) (by positivity)
        · rw [div_le_one Real.two_pi_pos]; nlinarith [ht.2]
        · rw [hγC _ (by rw [hθ]; nlinarith [ht.1]), hθ]
          simp only [C, Surface.rim, add_sub_cancel_left, Nat.mul_one, Nat.cast_ofNat]
          congr 2
          rw [← mul_assoc, mul_div_assoc, div_self hM.ne', mul_one]
          ring
      · have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hz])
        rw [mem_closedBall_zero_iff, hre, Complex.norm_real, Real.norm_eq_abs, abs_le] at hz1
        have hθ : a + 2 * π * ((b - a) * (z.re + 1) / 2 / (2 * π))
            = a + (b - a) * (z.re + 1) / 2 := by field_simp
        refine ⟨(b - a) * (z.re + 1) / 2 / (2 * π), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg (div_nonneg (mul_nonneg hL.le (by linarith)) two_pos.le) (by positivity)
        · rw [div_le_one Real.two_pi_pos]; nlinarith
        · simp only [γ, hθ, if_pos (show a + (b - a) * (z.re + 1) / 2 ≤ b by nlinarith), A,
            add_sub_cancel_left]
          rw [hre]
          congr 1
          field_simp
          simp only [Complex.ofReal_re]
          ring
  have hinj : InjOn γ (Ico (0 : ℝ) (1 : ℕ)) := by
    rw [Nat.cast_one]
    intro t ht u hu h
    have key : ∀ t u, t ∈ Ico (0 : ℝ) 1 → u ∈ Ico (0 : ℝ) 1 → a + 2 * π * t ≤ b →
        b < a + 2 * π * u → γ t ≠ γ u := by
      intro t u ht hu htb hub h
      simp only [γ, if_pos htb, if_neg (not_le.2 hub)] at h
      have h0 : 0 < (C (a + 2 * π * u)).im := by
        simp only [C, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        refine Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos Real.pi_pos (by linarith)) hM) ?_
        rw [div_lt_iff₀ hM]
        exact mul_lt_mul_of_pos_left (by nlinarith [hu.2, Real.pi_pos]) Real.pi_pos
      rw [← h] at h0
      exact h0.ne' (Complex.ofReal_im _)
    by_cases htb : a + 2 * π * t ≤ b <;> by_cases hub : a + 2 * π * u ≤ b
    · simp only [γ, if_pos htb, if_pos hub, A, Complex.ofReal_inj] at h
      field_simp at h
      nlinarith [Real.pi_pos]
    · exact absurd h (key t u ht hu htb (not_le.1 hub))
    · exact absurd h.symm (key u t hu ht hub (not_le.1 htb))
    · simp only [γ, if_neg htb, if_neg hub, C, Circle.coe_inj, Circle.exp_eq_exp] at h
      obtain ⟨m, hm⟩ := h
      have h1 : ∀ v ∈ Ico (0 : ℝ) 1, b < a + 2 * π * v →
          π * (a + 2 * π * v - b) / (a + 2 * π - b) ∈ Ico 0 (0 + 2 * π) := by
        intro v hv hvb
        refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hM.le, ?_⟩
        rw [zero_add, div_lt_iff₀ hM]
        nlinarith [mul_lt_mul_of_pos_left (show a + 2 * π * v - b < 2 * (a + 2 * π - b) by
          nlinarith [hv.2, Real.pi_pos]) Real.pi_pos]
      have := injOn_anglePoint 0 (h1 t ht (not_le.1 htb)) (h1 u hu (not_le.1 hub))
        (anglePoint_eq_iff.2 ⟨m, hm⟩)
      rw [div_left_inj' hM.ne'] at this
      have := mul_left_cancel₀ Real.pi_ne_zero this
      nlinarith [Real.pi_pos]
  have hi : (interior upperHalfDisc).Nonempty := by
    refine ⟨Complex.I / 2, ?_⟩
    rw [Surface.interior_upperHalfDisc]
    exact ⟨by rw [mem_ball_zero_iff]; simp; norm_num, by norm_num⟩
  obtain ⟨f, g, hf, hfm, hg, hgm, hgf, hfg, hfr, hft⟩ :=
    Surface.exists_disc_loop Surface.convex_upperHalfDisc Surface.isCompact_upperHalfDisc hi
      one_ne_zero hγc.continuousOn
      (by rw [Nat.cast_one, hend]; simp [γ, A, hab.le]) hinj himg
  let ρ : Circle := Circle.exp (-a)
  have hrot : ∀ z : closedBall (0 : ℂ) 1, (ρ : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2
  have hback : ∀ w : ↥upperHalfDisc, (ρ⁻¹ : Circle) * g w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 (hgm w.2)
  let u : closedBall (0 : ℂ) 1 ≃ₜ ↥upperHalfDisc :=
    { toFun := fun z => ⟨f (ρ * z), hfm (hrot z)⟩
      invFun := fun w => ⟨(ρ⁻¹ : Circle) * g w, hback w⟩
      left_inv := fun z => Subtype.ext <| by
        simp only [hgf _ (hrot z), ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
          one_mul]
      right_inv := fun w => Subtype.ext <| by
        simp only [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul,
          hfg _ w.2]
      continuous_toFun := Continuous.subtype_mk
        (hf.comp_continuous (by fun_prop) hrot) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_const.mul (hg.comp_continuous continuous_subtype_val fun w => w.2)) _ }
  have hu : ∀ θ ∈ Icc a (a + 2 * π),
      (u (anglePoint θ) : ℂ) = γ ((θ - a) / (2 * π)) := by
    intro θ hθ
    rw [← hft ((θ - a) / (2 * π)) ⟨div_nonneg (sub_nonneg.2 hθ.1) (by positivity), by
      rw [Nat.cast_one, div_le_one Real.two_pi_pos]; linarith [hθ.2]⟩]
    show f ((ρ : ℂ) * Circle.exp θ) = _
    congr 1
    rw [← Circle.coe_mul, ← Circle.exp_add, Surface.rim]
    congr 2
    field_simp
    ring
  have hθ : ∀ θ, a + 2 * π * ((θ - a) / (2 * π)) = θ := fun θ => by field_simp; ring
  refine ⟨u, fun θ hθ' => ?_, fun θ hθ' => ?_, fun z => ?_⟩
  · rw [hu θ ⟨hθ'.1, by linarith [hθ'.2]⟩]
    simp only [γ, hθ, if_pos hθ'.2, A]
  · rw [hu θ ⟨by linarith [hθ'.1], hθ'.2⟩, hγC _ (by rw [hθ]; exact hθ'.1), hθ]
  · show _ ↔ f _ ∈ _
    rw [hfr _ (hrot z), norm_mul, Circle.norm_coe, one_mul]

/-- Points inside correspond to points inside the half disc. -/
theorem norm_lt_one_iff {u : closedBall (0 : ℂ) 1 ≃ₜ ↥upperHalfDisc}
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ (u z : ℂ) ∈ frontier upperHalfDisc) (z : closedBall (0 : ℂ) 1) :
    ‖(z : ℂ)‖ < 1 ↔ ‖(u z : ℂ)‖ < 1 ∧ 0 < (u z : ℂ).im := by
  rw [lt_iff_le_and_ne, and_iff_right (mem_closedBall_zero_iff.1 z.2), ne_eq, hu,
    Surface.mem_frontier_upperHalfDisc, and_iff_right (u z).2, not_or]
  refine and_congr ⟨fun h => lt_of_le_of_ne (mem_closedBall_zero_iff.1 (u z).2.1) h, ne_of_lt⟩
    ⟨fun h => lt_of_le_of_ne (u z).2.2 (Ne.symm h), fun h => h.ne'⟩

/-- The disc with two points of its rim moved to the ends of the horizontal diameter. -/
theorem exists_chord_model {φ ψ : ℝ} (h1 : φ < ψ) (h2 : ψ < φ + 2 * π) :
    ∃ H : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ θ ∈ Icc φ ψ, H (anglePoint θ) = anglePoint (π * (θ - φ) / (ψ - φ))) ∧
      (∀ θ ∈ Icc ψ (φ + 2 * π),
        H (anglePoint θ) = anglePoint (π + π * (θ - ψ) / (φ + 2 * π - ψ))) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(H z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  obtain ⟨u, hud, huc, huf⟩ := exists_halfDisc_model h2 (by linarith)
  obtain ⟨v, hvd, hvc, hvf⟩ :=
    exists_halfDisc_model (a := π) (b := 2 * π) (by linarith [Real.pi_pos]) (by
      linarith [Real.pi_pos])
  refine ⟨u.trans v.symm, fun θ hθ => ?_, fun θ hθ => ?_, fun z => ?_⟩
  · show v.symm (u (anglePoint θ)) = _
    rw [v.symm_apply_eq]
    apply Subtype.ext
    have hd : (0 : ℝ) < ψ - φ := sub_pos.2 h1
    rw [← anglePoint_add_two_pi θ, huc _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      ← anglePoint_add_two_pi (π * (θ - φ) / _)]
    have h : π * (θ - φ) / (ψ - φ) ≤ π := by
      rw [div_le_iff₀ hd]; exact mul_le_mul_of_nonneg_left (by linarith [hθ.2]) Real.pi_pos.le
    rw [hvc _ ⟨le_add_of_nonneg_left (div_nonneg (mul_nonneg Real.pi_pos.le
      (sub_nonneg.2 hθ.1)) hd.le), by linarith⟩]
    congr 2
    rw [show ψ + 2 * π - (φ + 2 * π) = ψ - φ by ring]
    field_simp
    ring
  · show v.symm (u (anglePoint θ)) = _
    rw [v.symm_apply_eq]
    apply Subtype.ext
    have hd : (0 : ℝ) < φ + 2 * π - ψ := sub_pos.2 h2
    have h : π * (θ - ψ) / (φ + 2 * π - ψ) ≤ π := by
      rw [div_le_iff₀ hd]; exact mul_le_mul_of_nonneg_left (by linarith [hθ.2]) Real.pi_pos.le
    rw [hud _ hθ, hvd _ ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg Real.pi_pos.le
      (sub_nonneg.2 hθ.1)) hd.le), by linarith⟩]
    congr 1
    field_simp
    ring
  · show ‖(v.symm (u z) : ℂ)‖ = 1 ↔ _
    rw [hvf, v.apply_symm_apply, huf]

end SkeinStructure.Guts

end
