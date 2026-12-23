import Canon.Other.Proofs.Lemmas.Knot.Tie.Basic

/-!
# The long knot of a knot in a chart

A knot with a straight chart becomes a long knot under the inversion. Ties of this long knot
into a chart of another knot are the sums formed by tying.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Tie

/-- The long knot of `K` seen in the chart `χ` at `t₀`, along the turn `φ`: the knot is pulled
back by the chart and inverted. -/
def longFun (K : Knot) (χ : AmbientIsotopy) (t₀ : ℝ) (φ : ℝ → ℝ) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  inversion (χ.invFun 1 (K.curve (t₀ + φ s)))

variable {K : Knot} {χ : AmbientIsotopy} {t₀ W R : ℝ} {φ : ℝ → ℝ}

/-- The pulled back knot avoids the origin during the turn. -/
lemma pullback_ne_zero (hc : IsClear K χ t₀ W) (hφ : IsTurn R φ) (s : ℝ) :
    χ.invFun 1 (K.curve (t₀ + φ s)) ≠ 0 := fun h => by
  have h2 : K.curve (t₀ + φ s) = K.curve t₀ := by
    have h1 := congrArg (χ.toFun 1) h
    have h0 : χ.toFun 1 0 = K.curve t₀ := by simpa using hc.eq_curve 0 (by simp [hc.pos.le])
    rwa [χ.right_inv, h0] at h1
  have he := K.coe_eq_of_curve_eq h2
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := φ s)).1
    (by rwa [AddCircle.coe_add, add_eq_left] at he)
  simp only [zsmul_eq_mul, mul_one] at hn
  have h3 := hφ.mem_Ioo s
  rw [← hn] at h3
  have a : (0 : ℤ) < n := by exact_mod_cast h3.1
  have b : n < 1 := by exact_mod_cast h3.2
  omega

/-- Outside the larger of the turn's window and the reciprocal of the chart's, the long knot is
the axis. -/
lemma longFun_eq_axis (hc : IsClear K χ t₀ W) (hφ : IsTurn R φ) {s : ℝ}
    (hs : max R W⁻¹ ≤ |s|) : longFun K χ t₀ φ s = axis s := by
  have hW := hc.pos
  have hR : R ≤ |s| := (le_max_left _ _).trans hs
  have hsW : |-s⁻¹| ≤ W := by
    rw [abs_neg, abs_inv]
    calc |s|⁻¹ ≤ W⁻¹⁻¹ := inv_anti₀ (inv_pos.2 hW) ((le_max_right _ _).trans hs)
      _ = W := inv_inv W
  have key : K.curve (t₀ + φ s) = K.curve (t₀ + -s⁻¹) := by
    rcases le_abs.1 hR with h | h
    · rw [hφ.eq_right s h, show t₀ + (1 - s⁻¹) = t₀ + -s⁻¹ + 1 by ring, K.periodic_curve]
    · rw [hφ.eq_left s (by linarith)]
  rw [longFun, key, ← hc.eq_curve _ hsW, χ.left_inv, inversion_axis, inv_neg, inv_inv, neg_neg]

/-- The long knot of a knot is smooth. -/
lemma contDiff_longFun (hc : IsClear K χ t₀ W) (hφ : IsTurn R φ) :
    ContDiff ℝ ∞ (longFun K χ t₀ φ) :=
  contDiff_iff_contDiffAt.2 fun s => (contDiffAt_inversion (pullback_ne_zero hc hφ s)).comp s
    ((χ.smooth_inv_at 1).comp
      (K.contDiff_curve.comp (contDiff_const.add hφ.smooth))).contDiffAt

/-- The long knot of a knot is regular. -/
lemma deriv_longFun_ne_zero (hc : IsClear K χ t₀ W) (hφ : IsTurn R φ) (s : ℝ) :
    deriv (longFun K χ t₀ φ) s ≠ 0 := by
  have h1 : HasDerivAt (fun s => K.curve (t₀ + φ s))
      (deriv φ s • deriv K.curve (t₀ + φ s)) s := by
    simpa [Function.comp_def] using
      (K.contDiff_curve.differentiable (by simp) (t₀ + φ s)).hasDerivAt.scomp s
        ((hφ.smooth.differentiable (by simp) s).hasDerivAt.const_add t₀)
  have h2 : DifferentiableAt ℝ (fun s => χ.invFun 1 (K.curve (t₀ + φ s))) s :=
    ((χ.smooth_inv_at 1).differentiable (by simp) _).comp s h1.differentiableAt
  refine deriv_inversion_comp_ne_zero h2 (pullback_ne_zero hc hφ s) ?_
  refine deriv_comp_ne_zero (h := χ.toFun 1) h1.differentiableAt
    ((χ.smooth_inv_at 1).differentiable (by simp) _)
    ((χ.smooth_at 1).differentiable (by simp) _) (Eventually.of_forall fun y => χ.right_inv 1 _) ?_
  rw [h1.deriv]
  exact smul_ne_zero (hφ.deriv_pos s).ne' (K.deriv_curve_ne_zero _)

/-- The long knot of a knot is injective. -/
lemma injective_longFun (hφ : IsTurn R φ) : Injective (longFun K χ t₀ φ) := fun a b h => by
  have h1 := congrArg inversion h
  simp only [longFun, inversion_inversion] at h1
  have h2 := K.coe_eq_of_curve_eq ((Function.LeftInverse.injective (χ.right_inv 1)) h1)
  rw [AddCircle.coe_add, AddCircle.coe_add, add_right_inj] at h2
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := φ a - φ b)).1
    (by rw [AddCircle.coe_sub, h2, sub_self])
  simp only [zsmul_eq_mul, mul_one] at hn
  have ha := hφ.mem_Ioo a
  have hb := hφ.mem_Ioo b
  have hn0 : n = 0 := by
    have h3 : (-1 : ℝ) < n := by linarith [ha.1, hb.2]
    have h4 : (n : ℝ) < 1 := by linarith [ha.2, hb.1]
    have a' : (-1 : ℤ) < n := by exact_mod_cast h3
    have b' : n < 1 := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero] at hn
  exact (strictMono_of_deriv_pos hφ.deriv_pos).injective (by linarith)

/-- The long knot of a knot is a long knot. -/
theorem exists_isLongKnot_longFun (hc : IsClear K χ t₀ W) (hφ : IsTurn R φ) :
    ∃ R', IsLongKnot R' (longFun K χ t₀ φ) := by
  obtain ⟨R', -, hR'⟩ := exists_radius (L := fun _ => longFun K χ t₀ φ)
    ((contDiff_longFun hc hφ).comp contDiff_snd) (fun _ _ hs => longFun_eq_axis hc hφ hs)
    (fun _ _ => deriv_longFun_ne_zero hc hφ) (fun _ _ => injective_longFun hφ)
  exact ⟨R', hR' 0 (left_mem_Icc.2 zero_le_one)⟩

/-- `M` is a sum of `K₁` and `K₂` formed by tying: a long knot of `K₂` is tied into a straight
chart of `K₁`. -/
def IsTieSum (K₁ K₂ M : Knot) : Prop :=
  ∃ (χ₁ : AmbientIsotopy) (t₁ : ℝ) (χ₂ : AmbientIsotopy) (t₂ W₂ R : ℝ) (φ : ℝ → ℝ),
    IsClear K₂ χ₂ t₂ W₂ ∧ IsTurn R φ ∧ IsTie K₁ χ₁ t₁ (longFun K₂ χ₂ t₂ φ) M

/-- Any two charts give a sum formed by tying, with the standard turn. -/
theorem exists_isTieSum {K₁ K₂ : Knot} {χ₁ χ₂ : AmbientIsotopy} {t₁ t₂ W₁ W₂ : ℝ}
    (h₁ : IsClear K₁ χ₁ t₁ W₁) (h₂ : IsClear K₂ χ₂ t₂ W₂) :
    ∃ M, IsTieSum K₁ K₂ M ∧ IsTie K₁ χ₁ t₁ (longFun K₂ χ₂ t₂ turn) M := by
  obtain ⟨R', hR'⟩ := exists_isLongKnot_longFun h₂ isTurn_turn
  obtain ⟨M, hM⟩ := exists_isTie h₁ hR'
  exact ⟨M, ⟨χ₁, t₁, χ₂, t₂, W₂, _, _, h₂, isTurn_turn, hM⟩, hM⟩

end Canon.Tie
