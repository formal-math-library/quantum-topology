/-
The framing number of an arc whose framing is a reference framing turned by an angle, with the
normal component rescaled.
-/
import Canon.Lemmas.Tangle.FramedTurn
import Canon.Lemmas.Tangle.FramedBundle

/-!
# Turned framings with a rescaled normal component

The part of a framed tangle between two levels is parametrised by an affine change of the
parameter, so a framing `cos θ • ν + sin θ • (γ' × ν)` of the tangle becomes
`cos θ • ν + r sin θ • (γ' × ν)` on the part, with a constant `r > 0`.  The framing number does
not see the factor `r`:

* `FramedTangleB.framingNumber_eq_of_arcFrame_eq_cos_sin`: an arc whose framing is the framing
  `ν` of a second framed tangle on the same tangle, turned by the angle `ϑ` towards `r • (γ' × ν)`,
  has the framing number of the second arc plus the number of turns of `ϑ`.
* `FramedTangleB.framingNumber_eq_of_isMorseWord_nil_of_cos_sin`: the case of the blackboard
  framing along a strand of a bundle, where the framing number is the number of turns.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- **The framing number of a turned framing.** Let `X` and `B` be framed tangles with the same
underlying tangle, and along the `i`-th arc let the framing of `X` be the framing `ν` of `B`
turned by the angle `ϑ` towards a positive multiple of `γ' × ν`:
`cos ϑ • ν + (r sin ϑ) • (γ' × ν)` with `r > 0`, where `ϑ` is smooth and an integer multiple of
`2π` at both ends. Then the framing number of the arc in `X` is its framing number in `B` plus
the number of turns of `ϑ`. -/
theorem framingNumber_eq_of_arcFrame_eq_cos_sin {X B : FramedTangleB a c}
    (h : X.toTangleB = B.toTangleB) (i : Fin a) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) {k₀ k₁ : ℤ}
    (h0 : ϑ 0 = k₀ * (2 * Real.pi)) (h1 : ϑ 1 = k₁ * (2 * Real.pi)) {r : ℝ} (hr : 0 < r)
    (hframe : ∀ u ∈ Icc (0 : ℝ) 1, X.arcFrame i u = Real.cos (ϑ u) • B.arcFrame i u +
      (r * Real.sin (ϑ u)) • TangleB.cross (deriv (B.arc i) u) (B.arcFrame i u)) :
    X.framingNumber i = B.framingNumber i + (k₁ - k₀) := by
  classical
  have hpi := Real.pi_pos
  -- the framing of `B` turned by `ϑ` along the arc `i`
  have hA : ∀ j, ContDiff ℝ ∞ (if j = i then ϑ else fun _ => (0 : ℝ)) := fun j => by
    split_ifs
    · exact hϑ
    · exact contDiff_const
  have hA0 : ∀ j, ∃ k : ℤ, (if j = i then ϑ else fun _ => (0 : ℝ)) 0 = k * (2 * Real.pi) :=
    fun j => by
      split_ifs
      · exact ⟨k₀, h0⟩
      · exact ⟨0, by simp⟩
  have hA1 : ∀ j, ∃ k : ℤ, (if j = i then ϑ else fun _ => (0 : ℝ)) 1 = k * (2 * Real.pi) :=
    fun j => by
      split_ifs
      · exact ⟨k₁, h1⟩
      · exact ⟨0, by simp⟩
  have hC : ∀ j : Fin c, ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := fun _ => contDiff_const
  have hCp : ∀ _ : Fin c, ∃ k : ℤ, ∀ t : ℝ, (0 : ℝ) = 0 + k * (2 * Real.pi) :=
    fun _ => ⟨0, fun _ => by simp⟩
  have e1 := B.framingNumber_turn hA hC hA0 hA1 hCp i
  rw [if_pos rfl, h1, h0] at e1
  have e2 : B.framingNumber i + (k₁ * (2 * Real.pi) - k₀ * (2 * Real.pi)) / (2 * Real.pi) =
      B.framingNumber i + (k₁ - k₀) := by
    field_simp
  rw [← e2, ← e1]
  -- the frames with the factor `(1 - v) + v r`
  have hγ : ContDiff ℝ ∞ (B.arc i) := B.arc_contDiff i
  have hτ : ContDiff ℝ ∞ (deriv (B.arc i)) := (contDiff_infty_iff_deriv.1 hγ).2
  have hν : ContDiff ℝ ∞ (B.arcFrame i) := B.arcFrame_contDiff i
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hfam : ContDiff ℝ 1 fun p : ℝ × ℝ => Real.cos (ϑ p.2) • B.arcFrame i p.2 +
      ((1 - p.1 + p.1 * r) * Real.sin (ϑ p.2)) •
        TangleB.cross (deriv (B.arc i) p.2) (B.arcFrame i p.2) := by
    have hϑ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ϑ p.2 := hϑ.comp contDiff_snd
    have hν2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => B.arcFrame i p.2 := hν.comp contDiff_snd
    have hτ2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (B.arc i) p.2 := hτ.comp contDiff_snd
    have hμ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 + p.1 * r :=
      (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)
    exact (((Real.contDiff_cos.comp hϑ2).smul hν2).add
      ((hμ.mul (Real.contDiff_sin.comp hϑ2)).smul
        (TangleB.Curve.contDiff_cross_comp hτ2 hν2))).of_le hle
  refine framingNumber_eq_of_arc_family (T := B.turn _ _ hA hC hA0 hA1 hCp) (T' := X) (i := i)
    (i' := i) (γ := fun _ => B.arc i)
    (ν := fun v u => Real.cos (ϑ u) • B.arcFrame i u +
      ((1 - v + v * r) * Real.sin (ϑ u)) • TangleB.cross (deriv (B.arc i) u) (B.arcFrame i u))
    ((hγ.comp contDiff_snd).of_le hle) hfam (fun v hv => ?_) (fun _ _ => rfl) (fun u _ => ?_)
    (fun u _ => ?_) (fun u hu => ?_)
  · -- every member is a framed arc
    have hB := B.isFramedArc i
    have hμ : 0 < 1 - v + v * r := by
      rcases hv.2.lt_or_eq with hlt | rfl
      · linarith [mul_nonneg hv.1 hr.le]
      · linarith
    refine ⟨hB.injOn, fun t ht => ?_, ?_, ?_, hB.snd_zero, hB.snd_one, hB.abs_snd_lt,
      hB.eq_of_line⟩
    · have hD := (TangleB.Curve.det3_cross_pos (hB.indep t ht)).ne'
      have hcs : Real.cos (ϑ t) ≠ 0 ∨ (1 - v + v * r) * Real.sin (ϑ t) ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        have hs : Real.sin (ϑ t) = 0 := by
          rcases mul_eq_zero.1 hcon.2 with h3 | h3
          · exact absurd h3 hμ.ne'
          · exact h3
        have := Real.sin_sq_add_cos_sq (ϑ t)
        rw [hcon.1, hs] at this
        norm_num at this
      refine (LinearIndependent.pair_iff' (B.arc_deriv_ne_zero i t ht)).2 fun r' hr' => ?_
      have := TangleB.Curve.combo_ne_smul hD hcs 0 r'
      rw [zero_smul, zero_add] at this
      exact this hr'.symm
    · have hs : Real.sin (ϑ 0) = 0 :=
        Real.sin_eq_zero_iff.2 ⟨2 * k₀, by rw [h0]; push_cast; ring⟩
      show Real.cos (ϑ 0) • B.arcFrame i 0 + ((1 - v + v * r) * Real.sin (ϑ 0)) • _ = _
      rw [hs, h0, Real.cos_int_mul_two_pi, one_smul, mul_zero, zero_smul, add_zero,
        B.arcFrame_zero i]
    · have hs : Real.sin (ϑ 1) = 0 :=
        Real.sin_eq_zero_iff.2 ⟨2 * k₁, by rw [h1]; push_cast; ring⟩
      show Real.cos (ϑ 1) • B.arcFrame i 1 + ((1 - v + v * r) * Real.sin (ϑ 1)) • _ = _
      rw [hs, h1, Real.cos_int_mul_two_pi, one_smul, mul_zero, zero_smul, add_zero,
        B.arcFrame_one i]
  · show _ = (B.turn _ _ hA hC hA0 hA1 hCp).arcFrame i u
    rw [turn_arcFrame, if_pos rfl]
    simp
  · show B.arc i u = X.arc i u
    rw [h]
  · show _ = X.arcFrame i u
    rw [hframe u hu]
    simp

/-- **The framing number of a turned blackboard framing of a strand.** Let the diagram of `X`
read as the empty word, so that `X` is a bundle of strands, and along the `i`-th arc let the
framing of `X` be the blackboard framing `(0, -1, 0)` turned by the angle `ϑ` towards a positive
multiple of `γ' × (0, -1, 0)`, where `ϑ` is smooth and an integer multiple of `2π` at both ends.
Then the framing number of the arc is the number of turns of `ϑ`. -/
theorem framingNumber_eq_of_isMorseWord_nil_of_cos_sin {X : FramedTangleB a c}
    (hX : X.toTangleB.IsMorseWord []) (i : Fin a) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) {k₀ k₁ : ℤ}
    (h0 : ϑ 0 = k₀ * (2 * Real.pi)) (h1 : ϑ 1 = k₁ * (2 * Real.pi)) {r : ℝ} (hr : 0 < r)
    (hframe : ∀ u ∈ Icc (0 : ℝ) 1, X.arcFrame i u = Real.cos (ϑ u) • ((0, -1, 0) : ℝ × ℝ × ℝ) +
      (r * Real.sin (ϑ u)) • TangleB.cross (deriv (X.arc i) u) (0, -1, 0)) :
    X.framingNumber i = k₁ - k₀ := by
  have hB := hX.isBundle
  obtain rfl : c = 0 := hB.1
  obtain ⟨d, hd⟩ := X.toTangleB.exists_isStrandArc i (hB.2.1 i)
  have hb : (blackboard X.toTangleB (fun j t ht => Or.inr (hB.2.1 j t ht))
      fun j => j.elim0).framingNumber i = 0 :=
    framingNumber_eq_zero_of_isStrandArc (blackboard X.toTangleB _ _) i (d := d) hd fun _ _ => rfl
  rw [framingNumber_eq_of_arcFrame_eq_cos_sin (X := X)
    (B := blackboard X.toTangleB (fun j t ht => Or.inr (hB.2.1 j t ht)) fun j => j.elim0) rfl i hϑ
    h0 h1 hr hframe, hb, zero_add]

end FramedTangleB
