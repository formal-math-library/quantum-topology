/-
The quarter turn of the disk in the coordinates of the strip.
-/
import Canon.Lemmas.Published5.BrokenStrips
import Canon.Lemmas.Published5.RectangleStrip

/-!
# The quarter turn in the coordinates of the strip

The rotation `z ↦ i z` of the disk carries the point of the left edge of the strip at the height
`a > 0` to the point of this edge at the height `log (tanh (π a / 2)) / π`, and the point at the
height `-a` to the point of the right edge at the same height.

## Main results

* `Published5.I_mul_stripPoint`: these points.
* `Published5.exists_glued_left`: a disk can be glued to a map at the point `-1`.
* `Published5.limit_left`: when maps break at this point, their limits have the same edges there.
-/

noncomputable section

open Set Metric Filter
open FloerAnalysis FloerAnalysis.StripPath
open scoped unitInterval Real Topology

namespace Published5

/-- The right edge of the strip is the mirror image of the left one. -/
theorem coe_stripPoint_one (t : ℝ) :
    (stripPoint (t, 1) : ℂ) = -(starRingEnd ℂ) (stripPoint (t, 0) : ℂ) := by
  have h1 : Complex.exp (π * Complex.I * stripPair (t, 1)) = -(Real.exp (-(π * t)) : ℂ) := by
    rw [show (π : ℂ) * Complex.I * stripPair (t, 1) = π * Complex.I + (-(π * t) : ℝ) by
      simp only [stripPair, Icc.coe_one, Complex.ofReal_one]
      push_cast
      linear_combination (π * t : ℂ) * Complex.I_mul_I]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]
    ring
  have h0 : Complex.exp (π * Complex.I * stripPair (t, 0)) = (Real.exp (-(π * t)) : ℂ) := by
    rw [show (π : ℂ) * Complex.I * stripPair (t, 0) = (-(π * t) : ℝ) by
      simp only [stripPair, Icc.coe_zero, Complex.ofReal_zero]
      push_cast
      linear_combination (π * t : ℂ) * Complex.I_mul_I]
    rw [Complex.ofReal_exp]
  rw [coe_stripPoint, coe_stripPoint, HeegaardFloer.stripMap, HeegaardFloer.stripMap, h1, h0]
  generalize Real.exp (-(π * t)) = e
  simp only [map_div₀, map_mul, map_neg, map_sub, map_add, Complex.conj_I, Complex.conj_ofReal]
  rw [← neg_div_neg_eq]
  ring_nf

/-- The lower half of the left edge is the mirror image of the upper half. -/
theorem coe_stripPoint_neg (t : ℝ) :
    (stripPoint (-t, 0) : ℂ) = (starRingEnd ℂ) (stripPoint (t, 0) : ℂ) := by
  simp only [coe_stripPoint_zero, fourthVertex, stripPoint_zero_eq_arcPoint]
  rw [show π * -t / 2 = -(π * t / 2) by ring, Real.tanh_neg, arcPoint, arcPoint]
  simp only [map_div₀, map_mul, map_one, map_sub, map_add, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

/-- The height of the quarter turn of a point of the left edge at the height `a > 0`. -/
def turnHeight (a : ℝ) : ℝ :=
  Real.log (Real.tanh (π * a / 2)) / π

/-- The hyperbolic tangent is positive for positive numbers. -/
theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos _)

/-- The quarter turn of the left edge of the strip: the points at the heights `a` and `-a` go to
the points of the left and the right edge at one height. -/
theorem I_mul_stripPoint {a : ℝ} (ha : 0 < a) :
    Complex.I * (stripPoint (a, 0) : ℂ) = stripPoint (turnHeight a, 0) ∧
      Complex.I * (stripPoint (-a, 0) : ℂ) = stripPoint (turnHeight a, 1) := by
  have hq : 0 < Real.tanh (π * a / 2) := tanh_pos (by positivity)
  have e1 : ∀ t : ℝ, (stripPoint (t, 0) : ℂ) = arcPoint (Real.tanh (π * t / 2)) := fun t => by
    rw [coe_stripPoint_zero, fourthVertex, stripPoint_zero_eq_arcPoint]
  have e2 : Real.tanh (π * turnHeight a / 2) =
      (Real.tanh (π * a / 2) - 1) / (Real.tanh (π * a / 2) + 1) := by
    rw [turnHeight]
    set q := Real.tanh (π * a / 2)
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      Real.exp_neg]
    have h2 : Real.exp (Real.log q / 2) * Real.exp (Real.log q / 2) = q := by
      rw [← Real.exp_add, add_halves, Real.exp_log hq]
    have h3 := Real.exp_pos (Real.log q / 2)
    generalize Real.exp (Real.log q / 2) = e at h2 h3
    rw [← h2]
    field_simp
  have e3 : Complex.I * (stripPoint (a, 0) : ℂ) = stripPoint (turnHeight a, 0) := by
    rw [e1, e1, e2]
    set q := Real.tanh (π * a / 2)
    have h1 := I_mul_add_one_ne_zero q
    have h2 := I_mul_add_one_ne_zero ((q - 1) / (q + 1))
    have h3 : (q + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : q + 1 ≠ 0)
    rw [arcPoint, arcPoint, ← mul_div_assoc, div_eq_div_iff h1 h2]
    push_cast
    field_simp
    linear_combination (Complex.I * (q ^ 2 - q) + (q + 1)) * Complex.I_sq
  refine ⟨e3, ?_⟩
  rw [coe_stripPoint_one, ← e3, coe_stripPoint_neg, map_mul, Complex.conj_I, neg_mul, neg_neg]

/-- The quarter turn of the right edge: the mirror image. -/
theorem I_mul_stripPoint_one {a : ℝ} (ha : 0 < a) :
    Complex.I * (stripPoint (a, 1) : ℂ) = stripPoint (-turnHeight a, 0) ∧
      Complex.I * (stripPoint (-a, 1) : ℂ) = stripPoint (-turnHeight a, 1) := by
  obtain ⟨h1, h2⟩ := I_mul_stripPoint ha
  have h3 : ∀ t : ℝ,
      (stripPoint (-t, 1) : ℂ) = (starRingEnd ℂ) (stripPoint (t, 1) : ℂ) := fun t => by
    rw [coe_stripPoint_one, coe_stripPoint_one, coe_stripPoint_neg, map_neg]
  constructor
  · rw [coe_stripPoint_neg, ← h1, coe_stripPoint_one, map_mul, Complex.conj_I]
    ring
  · rw [h3, h3, ← h2, coe_stripPoint_one, coe_stripPoint_neg, map_mul, Complex.conj_I, map_neg]
    ring

/-- The heights are in the same order after the quarter turn. -/
theorem turnHeight_le_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    turnHeight a ≤ turnHeight b ↔ a ≤ b := by
  rw [turnHeight, turnHeight, div_le_div_iff_of_pos_right Real.pi_pos,
    Real.log_le_log_iff (tanh_pos (by positivity)) (tanh_pos (by positivity)),
    ← Real.artanh_le_artanh_iff (abs_lt.1 (Real.abs_tanh_lt_one _))
      (abs_lt.1 (Real.abs_tanh_lt_one _)), Real.artanh_tanh, Real.artanh_tanh,
    div_le_div_iff_of_pos_right two_pos, mul_le_mul_iff_right₀ Real.pi_pos]

/-- The quarter turns are exactly the points of negative height. -/
theorem exists_turnHeight_eq {t : ℝ} : t < 0 ↔ ∃ a, 0 < a ∧ turnHeight a = t := by
  constructor
  · intro ht
    have h1 : Real.exp (π * t) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos ht)⟩
    refine ⟨2 * Real.artanh (Real.exp (π * t)) / π,
      div_pos (mul_pos two_pos (Real.artanh_pos h1)) Real.pi_pos, ?_⟩
    rw [turnHeight, mul_div_cancel₀ _ Real.pi_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
      Real.tanh_artanh ⟨by linarith [h1.1], h1.2⟩, Real.log_exp,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · rintro ⟨a, ha, rfl⟩
    exact div_neg_of_neg_of_pos (Real.log_neg (tanh_pos (by positivity))
      (abs_lt.1 (Real.abs_tanh_lt_one _)).2) Real.pi_pos

variable {X : Type*} [TopologicalSpace X]

/-- The map `u'` is `u` after a quarter turn: its value at `i z` is that of `u` at `z`. -/
def IsTurned (u u' : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ z z' : closedBall (0 : ℂ) 1, (z' : ℂ) = Complex.I * z → u' z' = u z

/-- Every map is a quarter turn. -/
theorem exists_isTurned (u' : C(closedBall (0 : ℂ) 1, X)) : ∃ u, IsTurned u u' :=
  ⟨u'.comp ⟨fun z => ⟨Complex.I * z, by simpa using mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩,
    fun _ _ h => congrArg u' (Subtype.ext h)⟩

section Turned

variable {u u' : C(closedBall (0 : ℂ) 1, X)}

/-- The values of the quarter turn on the edges. -/
theorem IsTurned.edges (h : IsTurned u u') {a : ℝ} (ha : 0 < a) :
    (stripArc u' (turnHeight a) 0 = stripArc u a 0 ∧
      stripArc u' (turnHeight a) 1 = stripArc u (-a) 0) ∧
      stripArc u' (-turnHeight a) 0 = stripArc u a 1 ∧
        stripArc u' (-turnHeight a) 1 = stripArc u (-a) 1 :=
  ⟨⟨h _ _ (I_mul_stripPoint ha).1.symm, h _ _ (I_mul_stripPoint ha).2.symm⟩,
    h _ _ (I_mul_stripPoint_one ha).1.symm, h _ _ (I_mul_stripPoint_one ha).2.symm⟩

/-- The values of the quarter turn at the points between the edges. -/
theorem IsTurned.vertices (h : IsTurned u u') :
    (u' bottomPoint = stripArc u 0 0 ∧ u' topPoint = stripArc u 0 1) ∧
      stripArc u' 0 0 = u topPoint ∧ stripArc u' 0 1 = u bottomPoint := by
  have h0 := coe_stripPoint_zero_zero
  have h1 : (stripPoint (0, 1) : ℂ) = 1 := by rw [coe_stripPoint_one, h0, map_neg, map_one, neg_neg]
  refine ⟨⟨h _ _ ?_, h _ _ ?_⟩, h _ _ ?_, h _ _ ?_⟩
  · rw [h0]
    simp [bottomPoint]
  · rw [h1]
    simp [topPoint]
  · rw [h0]
    simp [topPoint]
  · rw [h1]
    simp [bottomPoint]

end Turned

/-! ### Gluing at the point `-1` -/

variable {d q q' : C(closedBall (0 : ℂ) 1, X)}

/-- The map `d` can be glued to `q` at the point `-1`: the result is `q` away from this point, and
the edges near it stay in the sets that contain those of both maps. -/
theorem exists_glued_left (hq : IsTurned q q') (hdq : d topPoint = stripArc q 0 0) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ r in atTop, ∃ u u' : C(closedBall (0 : ℂ) 1, X), IsTurned u u' ∧
      IsGlued r d q' (translate (-r) u') ∧
      (stripArc u 0 0 = d bottomPoint ∧ u bottomPoint = q bottomPoint ∧ u topPoint = q topPoint) ∧
      (∀ t, stripArc u t 1 = stripArc q t 1) ∧ (∀ t, δ ≤ |t| → stripArc u t 0 = stripArc q t 0) ∧
      ∀ S : Set X, d topPoint ∈ S → ((∀ t, stripArc d t 0 ∈ S) →
        (∀ t ∈ Ioc 0 δ, stripArc q t 0 ∈ S) → ∀ t ∈ Ioc 0 δ, stripArc u t 0 ∈ S) ∧
          ((∀ t, stripArc d t 1 ∈ S) → (∀ t ∈ Ioc 0 δ, stripArc q (-t) 0 ∈ S) →
            ∀ t ∈ Ioc 0 δ, stripArc u (-t) 0 ∈ S) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (-4 * turnHeight δ)] with r hr hrδ
  obtain ⟨u', h1, h2, h3, h4, h5⟩ := exists_glued_bottom (hdq.trans hq.vertices.1.1.symm) hr
  obtain ⟨u, hu⟩ := exists_isTurned u'
  have key : ∀ a > 0, ∀ s : I, turnHeight a ≤ -(r / 4) ∨
      stripArc u' (turnHeight a) s = stripArc q' (turnHeight a) s := fun a _ s =>
    (le_total _ _).imp_right fun h => by rw [h4 _ h]
  have hneg : ∀ a > 0, 0 ≤ -turnHeight a := fun a ha =>
    neg_nonneg.2 (exists_turnHeight_eq.2 ⟨a, ha, rfl⟩).le
  have h0 : (0 : ℝ) ≥ -(r / 4) := by linarith
  refine ⟨u, u', hu, h1, ⟨hu.vertices.1.1.symm.trans h2, ?_, ?_⟩, fun t => ?_, fun t ht => ?_,
    fun S hS => ⟨fun hd hqS t ht => ?_, fun hd hqS t ht => ?_⟩⟩
  · rw [← hu.vertices.2.2, h4 0 h0, hq.vertices.2.2]
  · rw [← hu.vertices.2.1, h4 0 h0, hq.vertices.2.1]
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · have ht' := neg_pos.2 ht
      have e1 := (hu.edges ht').2.2
      have e2 := (hq.edges ht').2.2
      rw [neg_neg] at e1 e2
      rw [← e1, ← e2, h4 _ (by linarith [hneg _ ht'])]
    · rw [← hu.vertices.1.2, ← hq.vertices.1.2, h3]
    · rw [← (hu.edges ht).2.1, ← (hq.edges ht).2.1, h4 _ (by linarith [hneg _ ht])]
  · have h6 : ∀ a, δ ≤ a → turnHeight a ≥ -(r / 4) := fun a ha => by
      have := (turnHeight_le_iff hδ (hδ.trans_le ha)).2 ha
      linarith
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [← (hu.edges (hδ.trans_le ht)).1.1, ← (hq.edges (hδ.trans_le ht)).1.1, h4 _ (h6 t ht)]
    · rw [abs_of_nonpos h] at ht
      have e1 := (hu.edges (hδ.trans_le ht)).1.2
      have e2 := (hq.edges (hδ.trans_le ht)).1.2
      rw [neg_neg] at e1 e2
      rw [← e1, ← e2, h4 _ (h6 _ ht)]
  · rw [← (hu.edges ht.1).1.1]
    rcases key t ht.1 0 with h | h
    · refine h5 0 S hS hd (fun t' ht' => ?_) _ h
      obtain ⟨a, ha, rfl⟩ := exists_turnHeight_eq.1 (ht'.trans_lt (by linarith) : t' < 0)
      rw [(hq.edges ha).1.1]
      exact hqS a ⟨ha, ((turnHeight_le_iff ha hδ).1 (by linarith))⟩
    · rw [h, (hq.edges ht.1).1.1]
      exact hqS t ht
  · rw [← (hu.edges ht.1).1.2]
    rcases key t ht.1 1 with h | h
    · refine h5 1 S hS hd (fun t' ht' => ?_) _ h
      obtain ⟨a, ha, rfl⟩ := exists_turnHeight_eq.1 (ht'.trans_lt (by linarith) : t' < 0)
      rw [(hq.edges ha).1.2]
      exact hqS a ⟨ha, ((turnHeight_le_iff ha hδ).1 (by linarith))⟩
    · rw [h, (hq.edges ht.1).1.2]
      exact hqS t ht

end Published5

end
