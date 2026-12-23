/-
The local models of a branched cover near critical points and nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Roots

/-!
# The models glued into a curve

The parameters give a critical value `δ` at each of `c` critical points, a value `δ` and a
smoothing `t` at each of `N` nodes and a value at each of `n` marks.  The model at a critical
point is the set of `u` with `‖u² + δ‖ < 4`, glued to the annulus `1 < ‖z‖ < 2` by `u² + δ = z²`.
At a node it is, for `t = 0`, one disc `‖u + δ‖ < 2` for each branch and, for `t ≠ 0`, the single
neck of the `u ≠ 0` with `‖u + t/u + δ‖ < 2`, glued to both annuli by `u + t/u + δ = z`.

## Main definitions

* `Cut c N`: the discs cut out; `Param c N n`: the parameters.
* `pieceDom w p`: the model that replaces the disc `p`; `pieceRadius w p`: the function `‖z‖` on it.
* `pieceSource w s`, `toPiece w s`: the model and the map to it of the annulus at the disc `s`.
* `fromSide w p`, `fromPiece w p`: their inverse.
-/

open Set Metric Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- The discs cut out: one at each critical point and one at each branch. -/
abbrev Cut (c N : ℕ) : Type :=
  Fin c ⊕ Fin N × Bool

/-- The parameters: values at critical points, value and smoothing at nodes, values at marks. -/
abbrev Param (c N n : ℕ) : Type :=
  (Fin c → ℂ) × (Fin N → ℂ × ℂ) × (Fin n → ℂ)

variable {c N n : ℕ} {w : Param c N n}

/-- The value of the parameter at a critical point, node or mark is small. -/
theorem Param.norm_crit_lt {r : ℝ} (hw : ‖w‖ < r) (j : Fin c) : ‖w.1 j‖ < r :=
  ((norm_le_pi_norm w.1 j).trans (norm_fst_le w)).trans_lt hw

/-- The two parameters at a node are small. -/
theorem Param.norm_node_lt {r : ℝ} (hw : ‖w‖ < r) (k : Fin N) :
    ‖(w.2.1 k).1‖ < r ∧ ‖(w.2.1 k).2‖ < r :=
  have h := ((norm_le_pi_norm w.2.1 k).trans ((norm_fst_le w.2).trans (norm_snd_le w))).trans_lt hw
  ⟨(norm_fst_le _).trans_lt h, (norm_snd_le _).trans_lt h⟩

/-- The parameter at a mark is small. -/
theorem Param.norm_mark_lt {r : ℝ} (hw : ‖w‖ < r) (i : Fin n) : ‖w.2.2 i‖ < r :=
  ((norm_le_pi_norm w.2.2 i).trans ((norm_snd_le w.2).trans (norm_snd_le w))).trans_lt hw

/-- Two parameters smooth the same nodes. -/
def SameNodes (w w' : Param c N n) : Prop :=
  ∀ k, (w.2.1 k).2 = 0 ↔ (w'.2.1 k).2 = 0

open scoped Classical in
/-- The model to which the annulus at a cut disc is glued. -/
def pieceSource (w : Param c N n) : Cut c N → Cut c N
  | .inl j => .inl j
  | .inr (k, b) => .inr (k, b && decide ((w.2.1 k).2 = 0))

open scoped Classical in
/-- The map of the annulus at a cut disc to its model. -/
def toPiece (w : Param c N n) : Cut c N → ℂ → ℂ
  | .inl j, z => critRoot (-w.1 j) z
  | .inr (k, b), z =>
    if b = true ∧ (w.2.1 k).2 ≠ 0 then
      (w.2.1 k).2 / neckRoot (z - (w.2.1 k).1) (w.2.1 k).2
    else neckRoot (z - (w.2.1 k).1) (w.2.1 k).2

/-- The function on a model whose value is `‖z‖` where it is glued to an annulus. -/
def pieceRadius (w : Param c N n) : Cut c N → ℂ → ℝ
  | .inl j, u => Real.sqrt ‖u ^ 2 + w.1 j‖
  | .inr (k, _), u => ‖u + (w.2.1 k).2 / u + (w.2.1 k).1‖

/-- The points allowed in a model: the second disc of a smoothed node is absent, and its first is
punctured. -/
def pieceRoom (w : Param c N n) : Cut c N → Set ℂ
  | .inl _ => univ
  | .inr (k, b) => {u | (w.2.1 k).2 = 0 ∨ (u ≠ 0 ∧ b = false)}

/-- The model that replaces a cut disc. -/
def pieceDom (w : Param c N n) (p : Cut c N) : Set ℂ :=
  {u | u ∈ pieceRoom w p ∧ pieceRadius w p u < 2}

open scoped Classical in
/-- The disc to whose annulus a point of a model is glued. -/
def fromSide (w : Param c N n) : Cut c N → ℂ → Cut c N
  | .inl j, _ => .inl j
  | .inr (k, b), u =>
    .inr (k, if (w.2.1 k).2 = 0 then b else decide (‖u‖ ^ 2 < ‖(w.2.1 k).2‖))

/-- The coordinate in that annulus of a point of a model. -/
def fromPiece (w : Param c N n) : Cut c N → ℂ → ℂ
  | .inl j, u => critRoot (w.1 j) u
  | .inr (k, _), u => u + (w.2.1 k).2 / u + (w.2.1 k).1

/-- Membership in a model. -/
theorem mem_pieceDom {p : Cut c N} {u : ℂ} :
    u ∈ pieceDom w p ↔ u ∈ pieceRoom w p ∧ pieceRadius w p u < 2 :=
  Iff.rfl

/-- A point of the annulus is far enough from the critical values of the node. -/
theorem four_norm_lt_sub_sq (hw : ‖w‖ < 1 / 8) (k : Fin N) {z : ℂ} (hz : 1 < ‖z‖) :
    4 * ‖(w.2.1 k).2‖ < ‖z - (w.2.1 k).1‖ ^ 2 := by
  obtain ⟨hd, ht⟩ := Param.norm_node_lt hw k
  have h : 7 / 8 < ‖z - (w.2.1 k).1‖ := by
    have := norm_sub_norm_le z (w.2.1 k).1
    linarith
  nlinarith

/-- A point of the annulus is far enough from the critical value. -/
theorem norm_crit_lt_sq (hw : ‖w‖ < 1 / 8) (j : Fin c) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖-w.1 j‖ < ‖z‖ ^ 2 := by
  rw [norm_neg]
  nlinarith [Param.norm_crit_lt hw j]

/-- The radius at the image of a point of an annulus is its distance from the centre. -/
theorem pieceRadius_toPiece (hw : ‖w‖ < 1 / 8) (s : Cut c N) {z : ℂ} (hz : 1 < ‖z‖) :
    pieceRadius w (pieceSource w s) (toPiece w s z) = ‖z‖ := by
  rcases s with j | ⟨k, b⟩
  · simp only [pieceSource, toPiece, pieceRadius]
    rw [critRoot_sq (norm_crit_lt_sq hw j hz), neg_add_cancel_right, norm_pow,
      Real.sqrt_sq (norm_nonneg z)]
  · have h := four_norm_lt_sub_sq hw k hz
    have h0 := neckRoot_ne_zero h
    have he := neckRoot_add_div h
    simp only [pieceSource, toPiece, pieceRadius]
    split_ifs with hb
    · rw [div_div_cancel₀ hb.2, add_comm (_ / _) (neckRoot _ _), he, sub_add_cancel]
    · rw [he, sub_add_cancel]

/-- The annuli map into the models. -/
theorem toPiece_mem (hw : ‖w‖ < 1 / 8) (s : Cut c N) {z : ℂ} (hz : 1 < ‖z‖) (hz' : ‖z‖ < 2) :
    toPiece w s z ∈ pieceDom w (pieceSource w s) := by
  refine ⟨?_, (pieceRadius_toPiece hw s hz).trans_lt hz'⟩
  rcases s with j | ⟨k, b⟩
  · trivial
  · simp only [pieceSource, pieceRoom, mem_ofPred_eq]
    by_cases ht : (w.2.1 k).2 = 0
    · exact Or.inl ht
    · refine Or.inr ⟨?_, by simp [ht]⟩
      have h0 := neckRoot_ne_zero (four_norm_lt_sub_sq hw k hz)
      simp only [toPiece]
      split_ifs with hb
      exacts [div_ne_zero hb.2 h0, h0]

/-- Going back from the model gives the disc and the point. -/
theorem from_toPiece (hw : ‖w‖ < 1 / 8) (s : Cut c N) {z : ℂ} (hz : 1 < ‖z‖) :
    fromSide w (pieceSource w s) (toPiece w s z) = s ∧
      fromPiece w (pieceSource w s) (toPiece w s z) = z := by
  rcases s with j | ⟨k, b⟩
  · simp only [pieceSource, fromSide, fromPiece, toPiece, true_and]
    have h := norm_crit_lt_sq hw j hz
    have h' : ‖-w.1 j‖ < ‖z ^ 2 + -w.1 j‖ := by
      have := norm_sub_norm_le (z ^ 2) (w.1 j)
      rw [norm_neg, ← sub_eq_add_neg]
      have := Param.norm_crit_lt hw j
      rw [norm_pow] at *
      nlinarith
    simpa using critRoot_critRoot h h'
  · have h := four_norm_lt_sub_sq hw k hz
    have hlt := norm_lt_norm_neckRoot_sq h
    have he := neckRoot_add_div h
    have h0 := neckRoot_ne_zero h
    simp only [pieceSource, fromSide, fromPiece, toPiece, Sum.inr.injEq, Prod.mk.injEq, true_and]
    by_cases ht : (w.2.1 k).2 = 0
    · simp [ht]
    · rcases b with _ | _
      · simp only [Bool.false_eq_true, false_and, if_false, ht]
        exact ⟨by simp [hlt.le], by rw [he, sub_add_cancel]⟩
      · simp only [ne_eq, ht, not_false_eq_true, and_self, if_true, if_false]
        refine ⟨?_, by rw [div_div_cancel₀ ht, add_comm (_ / _) (neckRoot _ _), he,
          sub_add_cancel]⟩
        rw [decide_eq_true_eq, norm_div, div_pow, div_lt_iff₀ (by positivity)]
        nlinarith [norm_pos_iff.2 ht]

/-- The part of a model outside radius `1` comes from the annuli. -/
theorem to_fromPiece (hw : ‖w‖ < 1 / 8) {p : Cut c N} {u : ℂ} (hu : u ∈ pieceRoom w p)
    (hr : 1 < pieceRadius w p u) :
    pieceSource w (fromSide w p u) = p ∧
      toPiece w (fromSide w p u) (fromPiece w p u) = u ∧
      ‖fromPiece w p u‖ = pieceRadius w p u := by
  rcases p with j | ⟨k, b⟩
  · simp only [pieceRadius] at hr
    have hd := Param.norm_crit_lt hw j
    have h4 : 1 < ‖u ^ 2 + w.1 j‖ := by
      by_contra h
      have := Real.sqrt_le_sqrt (not_lt.1 h)
      rw [Real.sqrt_one] at this
      linarith
    have h : ‖w.1 j‖ < ‖u‖ ^ 2 := by
      have := norm_add_le (u ^ 2) (w.1 j)
      rw [norm_pow] at this
      linarith
    refine ⟨rfl, critRoot_critRoot h (by linarith), ?_⟩
    simp only [fromPiece, pieceRadius]
    rw [← critRoot_sq h, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  · refine and_assoc.1 ⟨?_, rfl⟩
    simp only [pieceRadius] at hr
    obtain ⟨hd, ht'⟩ := Param.norm_node_lt hw k
    have h : 4 * ‖(w.2.1 k).2‖ < ‖u + (w.2.1 k).2 / u‖ ^ 2 := by
      have := norm_add_le (u + (w.2.1 k).2 / u) (w.2.1 k).1
      nlinarith
    simp only [pieceSource, fromSide, fromPiece, toPiece, add_sub_cancel_right, Sum.inr.injEq,
      Prod.mk.injEq, true_and]
    by_cases ht : (w.2.1 k).2 = 0
    · simp [ht]
    · obtain ⟨hu0, rfl⟩ := hu.resolve_left ht
      refine ⟨by simp [ht], ?_⟩
      rcases lt_or_gt_of_ne (norm_sq_ne_of_lt h) with hlt | hgt
      · rw [if_pos ⟨by simp [ht, hlt], ht⟩, div_neckRoot_eq hu0 hlt h]
      · rw [if_neg (by simp [ht, hgt.le]), neckRoot_eq hgt h]

/-- The models are bounded. -/
theorem norm_lt_three (hw : ‖w‖ < 1 / 8) {p : Cut c N} {u : ℂ} (hu : pieceRadius w p u < 2) :
    ‖u‖ < 3 := by
  by_contra hge
  rw [not_lt] at hge
  rcases p with j | ⟨k, b⟩
  · simp only [pieceRadius] at hu
    rw [Real.sqrt_lt' two_pos] at hu
    have h := norm_sub_norm_le (u ^ 2) (-w.1 j)
    rw [sub_neg_eq_add, norm_neg, norm_pow] at h
    nlinarith [Param.norm_crit_lt hw j]
  · simp only [pieceRadius] at hu
    obtain ⟨hd, ht⟩ := Param.norm_node_lt hw k
    have h₁ := norm_sub_le (u + (w.2.1 k).2 / u + (w.2.1 k).1) ((w.2.1 k).2 / u + (w.2.1 k).1)
    rw [show u + (w.2.1 k).2 / u + (w.2.1 k).1 - ((w.2.1 k).2 / u + (w.2.1 k).1) = u by ring] at h₁
    have h₂ : ‖(w.2.1 k).2 / u‖ ≤ 1 / 8 := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [norm_add_le ((w.2.1 k).2 / u) (w.2.1 k).1]

/-- The models up to radius `3 / 2` are compact. -/
theorem isCompact_pieceRoom_le (hw : ‖w‖ < 1 / 8) (p : Cut c N) :
    IsCompact {u | u ∈ pieceRoom w p ∧ pieceRadius w p u ≤ 3 / 2} := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · rcases p with j | ⟨k, b⟩
    · simp only [pieceRoom, mem_univ, true_and]
      exact isClosed_le (Real.continuous_sqrt.comp (by fun_prop)) continuous_const
    · by_cases ht : (w.2.1 k).2 = 0
      · simp only [pieceRoom, pieceRadius, ht, true_or, mem_ofPred_eq, true_and, zero_div, add_zero]
        exact isClosed_le (by fun_prop) continuous_const
      · cases b
        · have e : {u | u ∈ pieceRoom w (.inr (k, false)) ∧
              pieceRadius w (.inr (k, false)) u ≤ 3 / 2} =
              {u : ℂ | ‖u * u + (w.2.1 k).2 + (w.2.1 k).1 * u‖ ≤ 3 / 2 * ‖u‖} := by
            ext u
            rcases eq_or_ne u 0 with rfl | hu
            · simp [pieceRoom, ht]
            · simp only [pieceRoom, pieceRadius, mem_ofPred_eq, hu, ne_eq, not_false_eq_true,
                and_self, or_true, true_and]
              rw [← mul_le_mul_iff_of_pos_right (norm_pos_iff.2 hu), ← norm_mul]
              congr! 2
              field_simp
          rw [e]
          exact isClosed_le (by fun_prop) (by fun_prop)
        · simp [pieceRoom, ht]
  · refine (isBounded_ball (x := (0 : ℂ)) (r := 3)).subset fun u hu => ?_
    exact mem_ball_zero_iff.2 (norm_lt_three hw (hu.2.trans_lt (by norm_num)))

end StableMappingClass.Moduli
