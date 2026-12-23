/-
The curve of a guide in frames of the quarter turns.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GraphShear
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SqueezedStrip

/-!
# Curves of guides

The field of a guide follows a moving curve. We bound the field and the velocity of the curve in the
frames of the quarter turns.

## Main definitions

* `SeibergWitten.HeegaardPlug.guideTurn`: the quarter turns along the curve.
* `SeibergWitten.HeegaardPlug.guideSpeed`: the velocity of the curve.
* `SeibergWitten.HeegaardPlug.guidePart`: the part of the field across the lines.
* `SeibergWitten.HeegaardPlug.IsSqueezedGuide`: guides behind an edge.
-/

open Complex Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The quarter turn at the points of a curve. -/
def guideTurn (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := ν (ξ q, q.2)

/-- A field along a curve. -/
def guideField (ξ : ℝ × ℝ → ℂ) (V : ℝ × ℂ × ℝ → ℂ × ℝ) (q : ℝ × ℝ) : ℂ × ℝ := V (q.1, ξ q, q.2)

/-- The velocity of the curve in the frame of the quarter turn. -/
def guideSpeed (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  turnCoord (guideTurn ν ξ q) (fderiv ℝ ξ q (1, 0))

/-- The first component of the field along a curve, in the frame of the quarter turn. -/
def guidePart (ν : ℂ × ℝ → ℂ) (ξ : ℝ × ℝ → ℂ) (V : ℝ × ℂ × ℝ → ℂ × ℝ) (q : ℝ × ℝ) : ℂ :=
  turnCoord (guideTurn ν ξ q) (guideField ξ V q).1

theorem map_eq_fst_snd (L : ℝ × ℝ →L[ℝ] ℂ) (a : ℝ × ℝ) :
    L a = a.1 * L (1, 0) + a.2 * L (0, 1) := by
  rw [← real_smul, ← real_smul, ← map_smul, ← map_smul, ← map_add]
  simp

theorem stripNorm_nonneg (h : ℝ) (u : ℂ × ℝ) : 0 ≤ stripNorm h u := by
  unfold stripNorm
  positivity

theorem abs_snd_le_stripNorm {h : ℝ} (u : ℂ × ℝ) : |u.2| ≤ stripNorm h u :=
  le_add_of_nonneg_left (by positivity)

theorem stripNorm_fst_le {h : ℝ} (u : ℂ × ℝ) : stripNorm h (u.1, 0) ≤ stripNorm h u := by
  simp [stripNorm]

/-- A guide behind an edge at which the circles are squeezed by `ν`. Its curve lies in the inner
half of the strip. -/
structure IsSqueezedGuide (σ K κ ℓ η k d μ D : ℝ) (ν : ℂ × ℝ → ℂ) (r h : ℝ → ℝ) (ξ : ℝ × ℝ → ℂ)
    (V : ℝ × ℂ × ℝ → ℂ × ℝ) : Prop where
  isStripHeight : IsStripHeight k d μ D r h
  mul_lt : 2 * K * μ < η
  isGuide : IsGuide σ K κ ℓ η μ d D (stripTurn μ ν h) h ξ V

theorem isOpen_guideStrip {D : ℝ} {h : ℝ → ℝ} (hh : Continuous h) (η : ℝ) :
    IsOpen (guideStrip η D h) :=
  (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt
    (f := fun p : ℂ × ℝ => |p.1.im|) (g := fun p => η * h p.2) (by fun_prop) (by fun_prop))

section

variable {σ K κ ℓ η w δ k d μ D : ℝ} {ν : ℂ × ℝ → ℂ} {r h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
  {V : ℝ × ℂ × ℝ → ℂ × ℝ} (G : IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V)
  (H : IsSqueezedStrip w δ k d ν r) {q : ℝ × ℝ}

include G H

namespace IsSqueezedGuide

theorem length_pos : μ < D := by
  have h1 := G.isStripHeight.lt
  nlinarith [G.isStripHeight.pos, H.one_le]

theorem mem (hq : q.2 ∈ Ioo 0 D) : (ξ q, q.2) ∈ guideStrip (η / 2) D h := by
  obtain ⟨h1, -⟩ := G.isGuide.norm_curve_le q.1 q.2 ⟨hq.1.le, hq.2⟩
  have h2 := H.height_apply_pos G.isStripHeight q.2
  have h3 : |(ξ q).im| ≤ K * μ * h q.2 := (le_add_of_nonneg_right (abs_nonneg _)).trans h1
  refine ⟨hq, h3.trans_lt ?_⟩
  gcongr
  linarith [G.mul_lt]

theorem mem' (hq : q.2 ∈ Ioo 0 D) : (ξ q, q.2) ∈ guideStrip η D h := by
  have h1 := H.height_apply_pos G.isStripHeight q.2
  have h2 := (G.mem H hq).2
  have h3 : 0 < η / 2 := pos_of_mul_pos_left ((abs_nonneg _).trans_lt h2) h1.le
  exact ⟨hq, h2.trans (by gcongr; linarith)⟩

theorem contDiffAt_field (hq : q.2 ∈ Ioo 0 D) : ContDiffAt ℝ ∞ V (q.1, ξ q, q.2) :=
  G.isGuide.contDiffOn_field.contDiffAt ((isOpen_univ.prod (isOpen_guideStrip (H.contDiff_height
    G.isStripHeight).continuous η)).mem_nhds ⟨trivial, G.mem' H hq⟩)

theorem differentiableAt_field (hq : q.2 ∈ Ioo 0 D) : DifferentiableAt ℝ V (q.1, ξ q, q.2) :=
  (G.contDiffAt_field H hq).differentiableAt (by simp)

end IsSqueezedGuide

end

variable {σ K κ ℓ w δ k d : ℝ} {ν : ℂ × ℝ → ℂ} {r : ℝ → ℝ}

/-- Bounds at the points of the curve of a guide. -/
theorem IsSqueezedStrip.exists_curve_bounds (H : IsSqueezedStrip w δ k d ν r) (hσ : |σ| = 1)
    (hK : 1 ≤ K) (hκ : 0 ≤ κ) : ∃ C μ₀, 1 ≤ C ∧ 0 < μ₀ ∧ ∀ {η μ D : ℝ} {h : ℝ → ℝ}
      {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}, IsSqueezedGuide σ K κ ℓ η k d μ D ν r h ξ V →
      μ ≤ μ₀ → ∀ q : ℝ × ℝ, q.2 ∈ Ioo 0 D →
      let ν' := stripTurn μ ν h
      let u := (guideField ξ V q).2
      let v := guidePart ν' ξ V q
      let x := guideSpeed ν' ξ q
      let y := turnCoord (guideTurn ν' ξ q) (fderiv ℝ ξ q (0, 1))
      |(ξ q).im| ≤ δ / 2 ∧ u ∈ Icc (15 / 16) 1 ∧ ‖v‖ ^ 2 + u ^ 2 = 1 ∧
        1 / 4 ≤ u - σ * (conj v * x).im ∧ y = graphSlope σ u v x ∧
        ‖y‖ ≤ C ∧ ‖x‖ ≤ C * √(h q.2) ∧ (q.2 ≤ D - μ * d → ‖v‖ ≤ C * μ ∧ |u - 1| ≤ C * μ) := by
  obtain ⟨C, hC, h1⟩ := H.exists_turn_bounds
  have hδ := H.width_pos
  refine ⟨30 * C ^ 4 * K ^ 2, min (δ / (2 * K * C ^ 2)) (1 / (8 * C ^ 3 * K ^ 2)), ?_,
    by positivity, fun {η μ D h ξ V} G' hμ q hq => ?_⟩
  · rw [mul_assoc]
    linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC (n := 4)) (one_le_pow₀ hK (n := 2))]
  obtain ⟨h2, -, G⟩ := id G'
  intro ν' u v x y
  have hμ0 := h2.pos
  obtain ⟨m2, m3⟩ := le_min_iff.1 hμ
  rw [le_div_iff₀ (by positivity)] at m2 m3
  have h3 := H.height_apply_pos h2 q.2
  have h5 := Real.sq_sqrt h3.le
  have hq' : q.2 ∈ Ico 0 D := ⟨hq.1.le, hq.2⟩
  obtain ⟨g1, g2, -⟩ := G.norm_curve_le q.1 q.2 hq'
  have h6 : √(h q.2) ≤ C := (h1 h2 0 q.2 (by simpa using (half_pos hδ).le) hq').2.1
  have h7 : |(ξ q).im| ≤ K * μ * h q.2 := by linarith [abs_nonneg (fderiv ℝ ξ (q.1, q.2) (1, 0)).im]
  have h8 : |(ξ q).im| ≤ δ / 2 := by
    have : h q.2 ≤ C ^ 2 := by rw [← h5]; gcongr
    calc _ ≤ K * μ * C ^ 2 := h7.trans (by gcongr)
      _ ≤ _ := by linarith
  obtain ⟨f1, -, f3, f4, f5, f6⟩ := h1 h2 (ξ q) q.2 h8 hq'
  set n := stripTurn μ ν h (ξ q, q.2) with hn
  have hn0 : 0 < n.im := H.stripTurn_pos h2 (by linarith) _
  have e1 : (guideField ξ V q).1 = turnFrame n v := (turnFrame_turnCoord hn0 _).symm
  have e2 : fderiv ℝ ξ q (1, 0) = turnFrame n x := (turnFrame_turnCoord hn0 _).symm
  have e3 : fderiv ℝ ξ q (0, 1) = turnFrame n y := (turnFrame_turnCoord hn0 _).symm
  have h11 : ‖v‖ ^ 2 + u ^ 2 = 1 := by
    rw [← turnSq_turnFrame hn0, ← e1]
    exact G.turnSq_eq_one q.1 q.2 hq
  have h12 : |u - 1| ≤ 1 / 16 := by
    exact (abs_snd_le_stripNorm (V (q.1, ξ q, q.2) - (0, 1))).trans
      (G.stripNorm_sub_le q.1 _ (G'.mem' H hq))
  have h13 : u ∈ Icc (15 / 16) 1 := by
    rw [abs_le] at h12
    exact ⟨by linarith, le_of_abs_le ((sq_le_one_iff_abs_le_one u).1 (by linarith [sq_nonneg ‖v‖]))⟩
  have h29 : ‖v‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg v)).1 (by linarith [sq_nonneg u])
  have h14 : ‖x‖ ≤ 2 * C * K * √(h q.2) := by
    have i1 : ‖fderiv ℝ ξ q (1, 0)‖ ≤ K := by
      have i2 : K * Real.exp (-κ * |q.1|) ≤ K := mul_le_of_le_one_right (by linarith)
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ) (abs_nonneg _)))
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (g2.trans i2)
    have i3 : |(fderiv ℝ ξ q (1, 0)).im| ≤ K * μ * h q.2 :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans g1
    refine (f3 _).trans ?_
    simp only [stripNorm, abs_zero, add_zero]
    calc _ ≤ C * (√(h q.2) * K + K * μ * h q.2 / √(h q.2)) := by
          gcongr
          exact (abs_re_le_norm _).trans i1
      _ = C * K * √(h q.2) * (1 + μ) := by
          rw [mul_div_assoc, Real.div_sqrt]
          ring
      _ ≤ C * K * √(h q.2) * (1 + 1) := by
          gcongr
          exact h2.le_one
      _ = _ := by ring
  have h15 : q.2 ≤ D - μ * d → ‖v‖ ≤ C * K * μ ∧ |u - 1| ≤ K * μ := fun ht => by
    have i1 := G.stripNorm_sub_le_mul q.1 _ (G'.mem H hq) ht
    refine ⟨?_, (abs_snd_le_stripNorm (V (q.1, ξ q, q.2) - (0, 1))).trans i1⟩
    have i2 : stripNorm (h q.2) ((guideField ξ V q).1, 0) ≤ K * μ := by
      simpa [guideField] using (stripNorm_fst_le (V (q.1, ξ q, q.2) - (0, 1))).trans i1
    calc _ ≤ C * (K * μ) := (f3 _).trans (by gcongr)
      _ = _ := by ring
  have h16 : ‖v‖ * ‖x‖ ≤ 2 * C ^ 3 * K ^ 2 * μ := by
    obtain ht | ht := le_total q.2 (D - μ * d)
    · calc _ ≤ C * K * μ * (2 * C * K * C) := by
            gcongr
            exacts [(h15 ht).1, h14.trans (by gcongr)]
        _ = _ := by ring
    · have i1 : √(h q.2) = μ := by rw [H.height_eq_sq h2 ht, Real.sqrt_sq hμ0.le]
      calc _ ≤ 1 * (2 * C * K * μ) := by gcongr; rwa [← i1]
        _ = 2 * (C * K) * 1 * μ := by ring
        _ ≤ 2 * (C * K) * (C ^ 2 * K) * μ := by
            gcongr
            exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hK
        _ = _ := by ring
  obtain ⟨c, hc, h17⟩ := G.exists_smul_eq q.1 q.2 hq
  have h18 : 0 < u - σ * (conj v * x).im ∧ y = graphSlope σ u v x := by
    have i1 : (c : ℂ) * (guideField ξ V q).1 = fderiv ℝ ξ q (0, 1) + σ * quarterTurn n
        (fderiv ℝ ξ q (1, 0)) := congrArg Prod.fst h17
    have i2 : c * (guideField ξ V q).2 = 1 - σ * (conj (fderiv ℝ ξ q (1, 0)) *
        fderiv ℝ ξ q (0, 1)).im := congrArg Prod.snd h17
    rw [e1, e2, e3, quarterTurn_turnFrame hn0, ← map_ofReal_mul, ← map_ofReal_mul, ← map_add] at i1
    rw [e2, e3, im_conj_turnFrame_mul hn0] at i2
    exact eq_graphSlope hσ hc
      (by simpa only [turnCoord_turnFrame hn0] using congrArg (turnCoord n) i1) i2
  have h19 : |σ * (conj v * x).im| ≤ 1 / 4 := by
    rw [abs_mul, hσ, one_mul]
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_conj]
    linarith
  have h20 : 1 / 4 ≤ u - σ * (conj v * x).im := by linarith [(abs_le.1 h19).2, h13.1]
  have h21 : ‖x‖ ≤ 2 * C ^ 2 * K := h14.trans (by
    calc _ ≤ 2 * C * K * C := by gcongr
      _ = _ := by ring)
  have h22 : |graphScale σ u v x| ≤ 4 * (1 + (2 * C ^ 2 * K) ^ 2) := by
    rw [graphScale, abs_div, abs_of_pos h18.1, div_le_iff₀ h18.1, abs_of_pos (by positivity)]
    calc _ ≤ 4 * (1 + (2 * C ^ 2 * K) ^ 2) * (1 / 4) := by
          rw [mul_right_comm]
          norm_num
          gcongr
      _ ≤ _ := by gcongr
  have h24 : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
  have h25 : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
  have h27 : K ≤ C ^ 4 * K ^ 2 := h25.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC))
  have h28 : C ^ 2 * K ≤ C ^ 4 * K ^ 2 := by gcongr; norm_num
  have h30 : ‖(σ : ℂ)‖ = 1 := by rw [norm_real, Real.norm_eq_abs, hσ]
  refine ⟨h8, h13, h11, h20, h18.2, ?_, h14.trans ?_, fun ht => ⟨(h15 ht).1.trans ?_,
    (h15 ht).2.trans ?_⟩⟩
  · rw [h18.2, graphSlope]
    refine (norm_sub_le_of_le (norm_mul_le_of_le ((norm_real _).trans_le h22) h29)
      (norm_mul_le_of_le (norm_mul_le_of_le h30.le norm_I.le) h21)).trans ?_
    calc _ = 4 + 16 * (C ^ 4 * K ^ 2) + 2 * (C ^ 2 * K) := by ring
      _ ≤ _ := by linarith
  · gcongr
    linarith
  · gcongr
    linarith
  · gcongr
    linarith

end SeibergWitten.HeegaardPlug
