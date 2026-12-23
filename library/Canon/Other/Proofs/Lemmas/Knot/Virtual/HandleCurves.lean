import Canon.Other.Proofs.Lemmas.Knot.Virtual.HandlePlane
import Canon.Other.Proofs.Knot.Virtual.SurfaceLink

/-!
# Curves on the surface with a handle for each edge

Straight segments through the crossings of the plane picture continue into one another through
the handles, so the ends of the arrows of a Gauss diagram string up to closed curves. Two points
of the segments meet on the surface only at the crossings. The components without crossings
become round circles far from the handles.

## Main definitions

* `Canon.GaussDiagram.handlePoint`: the point of the surface of a point of the plane;
* `Canon.GaussDiagram.visitLine`: the line through a crossing along one of its visits;
* `Canon.GaussDiagram.spareCircle`: a round circle for a circle without arrows.
-/

noncomputable section

open Set Filter Function Complex Module
open scoped Topology ContDiff Manifold ComplexConjugate

namespace Canon.GaussDiagram

variable (G : GaussDiagram)

/-- The direction of a visit: that of the slot by which it leaves. -/
def visitDir (v : Fin G.numArrows × Bool) : ℂ := slotDir (G.outEnd v).2

/-- The line through a crossing in the direction of a visit. -/
def visitLine (v : Fin G.numArrows × Bool) (s : ℝ) : ℂ :=
  G.crossingPoint v.1 + (s : ℂ) * G.visitDir v

/-- A round circle above the real axis, one for each circle without arrows. -/
def spareCircle (j : Fin G.numEmptyCircles) (t : ℝ) : ℂ :=
  ((4 * ((j : ℕ) + 1) : ℝ) : ℂ) * I + exp (((2 * Real.pi * t : ℝ) : ℂ) * I)

/-- A visit enters from the direction opposite to that in which it leaves. -/
theorem slotDir_inEnd (v : Fin G.numArrows × Bool) :
    slotDir (G.inEnd v).2 = -G.visitDir v := by
  obtain ⟨a, b⟩ := v
  cases b <;> cases h : G.isPositive a <;> simp [visitDir, outEnd, inEnd, slotDir, h]

/-- The port at which a visit leaves. -/
theorem port_outEnd (v : Fin G.numArrows × Bool) :
    G.port (G.outEnd v) = G.crossingPoint v.1 + G.visitDir v := rfl

/-- The port at which a visit enters. -/
theorem port_inEnd (v : Fin G.numArrows × Bool) :
    G.port (G.inEnd v) = G.crossingPoint v.1 - G.visitDir v := by
  rw [port, slotDir_inEnd]
  exact (sub_eq_add_neg _ _).symm

/-- Directions of visits are unit vectors. -/
theorem norm_visitDir (v : Fin G.numArrows × Bool) : ‖G.visitDir v‖ = 1 := norm_slotDir _

/-- Different crossing points are at least four apart. -/
theorem crossingPoint_separated {a b : Fin G.numArrows} (h : a ≠ b) :
    4 ≤ ‖G.crossingPoint a - G.crossingPoint b‖ := by
  rw [crossingPoint, crossingPoint, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← mul_sub,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hne : ((a : ℕ) : ℤ) ≠ (b : ℕ) := by simpa [Fin.val_inj] using h
  have : (1 : ℤ) ≤ |((a : ℕ) : ℤ) - (b : ℕ)| := Int.one_le_abs (sub_ne_zero.2 hne)
  have : (1 : ℝ) ≤ |((a : ℕ) : ℝ) - (b : ℕ)| := by exact_mod_cast this
  linarith

/-- The parameter of a line is the distance from its crossing. -/
theorem norm_visitLine_sub (v : Fin G.numArrows × Bool) (s : ℝ) :
    ‖G.visitLine v s - G.crossingPoint v.1‖ = |s| := by
  rw [visitLine, add_sub_cancel_left, norm_mul, norm_real, norm_visitDir, mul_one,
    Real.norm_eq_abs]

/-- A port near a short segment through a crossing is one of the two ends of the segment. -/
theorem port_near_visitLine {v : Fin G.numArrows × Bool} {s : ℝ} (hs : |s| < 2 / 3)
    (h : Fin G.numArrows × Fin 4) :
    (h = G.outEnd v ∧ ‖G.visitLine v s - G.port h‖ = 1 - s) ∨
      (h = G.inEnd v ∧ ‖G.visitLine v s - G.port h‖ = 1 + s) ∨
      1 ≤ ‖G.visitLine v s - G.port h‖ := by
  have hs' := abs_lt.1 hs
  rcases eq_or_ne h (G.outEnd v) with rfl | ho
  · refine .inl ⟨rfl, ?_⟩
    rw [port_outEnd, visitLine, show G.crossingPoint v.1 + s * G.visitDir v -
      (G.crossingPoint v.1 + G.visitDir v) = ((s - 1 : ℝ) : ℂ) * G.visitDir v by push_cast; ring,
      norm_mul, norm_real, norm_visitDir, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rcases eq_or_ne h (G.inEnd v) with rfl | hi
  · refine .inr (.inl ⟨rfl, ?_⟩)
    rw [port_inEnd, visitLine, show G.crossingPoint v.1 + s * G.visitDir v -
      (G.crossingPoint v.1 - G.visitDir v) = ((s + 1 : ℝ) : ℂ) * G.visitDir v by push_cast; ring,
      norm_mul, norm_real, norm_visitDir, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    ring
  right; right
  obtain ⟨b, t⟩ := h
  obtain ⟨a, β⟩ := v
  rcases eq_or_ne b a with rfl | hba
  · rw [show G.visitLine (b, β) s - G.port (b, t) =
      (s : ℂ) * G.visitDir (b, β) - slotDir t by simp [visitLine, port]]
    have key : 1 ≤ ‖(s : ℂ) * G.visitDir (b, β) - slotDir t‖ ^ 2 := by
      rw [← normSq_eq_norm_sq]
      cases β <;> cases hp : G.isPositive b <;> fin_cases t <;>
        simp_all [visitDir, outEnd, inEnd, slotDir, normSq_apply] <;> nlinarith [sq_nonneg s]
    nlinarith [norm_nonneg ((s : ℂ) * G.visitDir (b, β) - slotDir t)]
  · have h₁ := G.crossingPoint_separated hba
    have h₂ := G.norm_visitLine_sub (a, β) s
    have h₃ : ‖G.port (b, t) - G.crossingPoint b‖ = 1 := by
      rw [port, add_sub_cancel_left, norm_slotDir]
    linarith [norm_sub_le_norm_sub_add_norm_sub (G.crossingPoint b) (G.port (b, t))
        (G.crossingPoint a),
      norm_sub_le_norm_sub_add_norm_sub (G.port (b, t)) (G.visitLine (a, β) s) (G.crossingPoint a),
      norm_sub_rev (G.port (b, t)) (G.visitLine (a, β) s),
      norm_sub_rev (G.port (b, t)) (G.crossingPoint b)]

/-- Short segments are far from `-4` and from the rim and close to the real axis. -/
theorem three_le_norm_visitLine {v : Fin G.numArrows × Bool} {s : ℝ} (hs : |s| < 2 / 3) :
    3 ≤ ‖G.visitLine v s + 4‖ ∧ ‖G.visitLine v s‖ + 7 ≤ G.outerRadius ∧
      |(G.visitLine v s).im| < 1 := by
  have h₁ := abs_le.1 ((abs_re_le_norm _).trans (G.norm_visitLine_sub v s).le)
  have h₂ := abs_le.1 ((abs_im_le_norm _).trans (G.norm_visitLine_sub v s).le)
  simp [crossingPoint] at h₁ h₂
  have h₃ : (0 : ℝ) ≤ (v.1 : ℕ) := Nat.cast_nonneg _
  refine ⟨le_trans ?_ (re_le_norm _), ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · simp; linarith
  · have h₄ := norm_le_norm_add_norm_sub' (G.visitLine v s) (G.crossingPoint v.1)
    rw [G.norm_visitLine_sub] at h₄
    have h₅ := G.norm_crossingPoint_le v.1
    have h₆ : (1 : ℝ) ≤ G.numArrows := by exact_mod_cast Fin.pos v.1
    have h₇ : (0 : ℝ) ≤ G.numEmptyCircles := Nat.cast_nonneg _
    unfold outerRadius
    push_cast
    linarith

/-- Short segments lie in the region. -/
theorem visitLine_mem {v : Fin G.numArrows × Bool} {s : ℝ} (hs : |s| < 2 / 3) :
    G.visitLine v s ∈ G.handleDomain := by
  obtain ⟨h₁, h₂, -⟩ := G.three_le_norm_visitLine (v := v) hs
  refine ⟨by linarith [G.sixteen_le_outerRadius], by linarith, fun h => ?_⟩
  have hs' := abs_lt.1 hs
  rcases G.port_near_visitLine (v := v) hs h with ⟨-, h'⟩ | ⟨-, h'⟩ | h' <;> linarith

/-- Near the middle of an edge the two segments are identified. -/
theorem handleFlip_visitLine {v : Fin G.numArrows × Bool} {s : ℝ} (h₁ : 1 / 3 < s)
    (h₂ : s < 2 / 3) : G.visitLine v s ∈ G.handleOverlap ∧
      G.handleFlip (G.visitLine v s) = G.visitLine (G.next v) (s - 1) := by
  have hs : |s| < 2 / 3 := abs_lt.2 ⟨by linarith, h₂⟩
  have hd : G.visitLine v s - G.port (G.outEnd v) = ((s - 1 : ℝ) : ℂ) * G.visitDir v := by
    rw [port_outEnd, visitLine]; push_cast; ring
  have hn : ‖G.visitLine v s - G.port (G.outEnd v)‖ = 1 - s := by
    rw [hd, norm_mul, norm_real, norm_visitDir, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  refine ⟨.inr (mem_iUnion.2 ⟨G.outEnd v, by rw [hn]; linarith, by rw [hn]; linarith⟩), ?_⟩
  rw [G.handleFlip_of_port (h := G.outEnd v) (by rw [hn]; linarith), portMap, turnInside, hn, hd,
    G.edgeFun_outEnd, port_inEnd, slotDir_inEnd, visitLine]
  have hmul : G.visitDir v * conj (G.visitDir v) = 1 := slotDir_mul_conj _
  have hne : (1 : ℝ) - s ≠ 0 := by linarith
  rw [map_mul, conj_ofReal]
  have hr : ((s - 1 : ℝ) : ℂ) * (((1 - s)⁻¹ - 1 : ℝ) : ℂ) = -(s : ℂ) := by
    rw [← ofReal_mul, ← ofReal_neg, ofReal_inj]
    field_simp
    ring
  show G.crossingPoint (G.next v).1 - G.visitDir (G.next v) +
    G.visitDir v * -G.visitDir (G.next v) *
      ((((s - 1 : ℝ) : ℂ) * conj (G.visitDir v)) * (((1 - s)⁻¹ - 1 : ℝ) : ℂ)) = _
  push_cast at hr ⊢
  linear_combination (-(G.visitDir (G.next v)) * G.visitDir v * conj (G.visitDir v)) * hr +
    (G.visitDir (G.next v) * (s : ℂ)) * hmul

/-- Two short segments meet only at a crossing. -/
theorem eq_of_visitLine_eq {v w : Fin G.numArrows × Bool} {s s' : ℝ} (hs : |s| < 2 / 3)
    (hs' : |s'| < 2 / 3) (h : G.visitLine v s = G.visitLine w s') :
    (v = w ∧ s = s') ∨ (v.1 = w.1 ∧ v.2 ≠ w.2 ∧ s = 0 ∧ s' = 0) := by
  have hv := G.norm_visitLine_sub v s
  have hw := G.norm_visitLine_sub w s'
  obtain ⟨a, β⟩ := v
  obtain ⟨b, γ⟩ := w
  obtain rfl : a = b := by
    by_contra hab
    have := G.crossingPoint_separated hab
    rw [h] at hv
    linarith [norm_sub_le_norm_sub_add_norm_sub (G.crossingPoint a) (G.visitLine (b, γ) s')
      (G.crossingPoint b), norm_sub_rev (G.crossingPoint a) (G.visitLine (b, γ) s')]
  simp only [visitLine, add_right_inj] at h
  cases β <;> cases γ <;> cases hp : G.isPositive a <;>
    simp [visitDir, outEnd, slotDir, hp, Complex.ext_iff] at h <;> simp_all

/-- The image in the Euclidean plane of a point of the region. -/
theorem toPlane_mem {z : ℂ} (h : z ∈ G.handleDomain) : toPlane z ∈ G.handleGluing.domain :=
  show toPlane.symm (toPlane z) ∈ G.handleDomain by simpa using h

/-- The point `10i` lies in the region. -/
theorem ten_mul_I_mem : (10 : ℂ) * I ∈ G.handleDomain := by
  have h₁ : ‖(10 : ℂ) * I‖ = 10 := by simp
  refine ⟨by linarith [G.sixteen_le_outerRadius], ?_, fun h => ?_⟩
  · refine lt_of_lt_of_le ?_ (im_le_norm _)
    simp
    norm_num
  · refine lt_of_lt_of_le ?_ (im_le_norm _)
    have := (im_le_norm (slotDir h.2)).trans (norm_slotDir h.2).le
    simp [port, crossingPoint]
    linarith

open scoped Classical in
/-- The point of the surface given by a point of the plane; points outside the region are sent to
an arbitrary point. -/
def handlePoint (z : ℂ) : G.handleGluing.Space :=
  if h : z ∈ G.handleDomain then G.handleGluing.fold ⟨toPlane z, G.toPlane_mem h⟩
  else G.handleGluing.fold ⟨toPlane (10 * I), G.toPlane_mem G.ten_mul_I_mem⟩

/-- The image of a point of the region. -/
theorem handlePoint_of_mem {z : ℂ} (hz : z ∈ G.handleDomain) :
    G.handlePoint z = G.handleGluing.fold ⟨toPlane z, G.toPlane_mem hz⟩ :=
  dif_pos hz

/-- When two points of the region give one point of the surface. -/
theorem handlePoint_eq_iff {z w : ℂ} (hz : z ∈ G.handleDomain) (hw : w ∈ G.handleDomain) :
    G.handlePoint z = G.handlePoint w ↔
      z = w ∨ z ∈ G.handleOverlap ∧ G.handleFlip z = w := by
  rw [G.handlePoint_of_mem hz, G.handlePoint_of_mem hw, InvolutionGluing.fold_eq_fold_iff,
    Subtype.ext_iff]
  simp [handleGluing]

/-- On the surface a segment runs on into the next one. -/
theorem handlePoint_visitLine {v : Fin G.numArrows × Bool} {s : ℝ} (h₁ : 1 / 3 < s)
    (h₂ : s < 2 / 3) :
    G.handlePoint (G.visitLine v s) = G.handlePoint (G.visitLine (G.next v) (s - 1)) :=
  (G.handlePoint_eq_iff (G.visitLine_mem (abs_lt.2 ⟨by linarith, h₂⟩))
    (G.visitLine_mem (abs_lt.2 ⟨by linarith, by linarith⟩))).2
    (.inr (G.handleFlip_visitLine h₁ h₂))

/-- Two points of the half-open segments meet on the surface only where two visits of one
crossing cross. -/
theorem eq_of_handlePoint_visitLine_eq {v w : Fin G.numArrows × Bool} {s s' : ℝ}
    (hs : s ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) (hs' : s' ∈ Ico (-(1 / 2) : ℝ) (1 / 2))
    (h : G.handlePoint (G.visitLine v s) = G.handlePoint (G.visitLine w s')) :
    (v = w ∧ s = s') ∨ (v.1 = w.1 ∧ v.2 ≠ w.2 ∧ s = 0 ∧ s' = 0) := by
  have ha : |s| < 2 / 3 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ha' : |s'| < 2 / 3 := abs_lt.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  rcases (G.handlePoint_eq_iff (G.visitLine_mem ha) (G.visitLine_mem ha')).1 h with h | ⟨hA, hflip⟩
  · exact G.eq_of_visitLine_eq ha ha' h
  exfalso
  obtain ⟨h₁, h₂, -⟩ := G.three_le_norm_visitLine (v := v) ha
  rcases G.handleOverlap_cases hA with ⟨hz, -, -⟩ | ⟨hz, -, -⟩ | ⟨k, hz, -, -⟩
  · linarith [hz.1, G.sixteen_le_outerRadius]
  · linarith [hz.2]
  · rcases G.port_near_visitLine (v := v) ha k with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | hk
    · have hk2 := hz.2
      rw [hk] at hk2
      rw [(G.handleFlip_visitLine (v := v) (s := s) (by linarith) (by linarith [hs.2])).2] at hflip
      rcases G.eq_of_visitLine_eq (abs_lt.2 ⟨by linarith, by linarith [hs.2]⟩) ha' hflip with
        ⟨-, e⟩ | ⟨-, -, e, -⟩
      · linarith [hs.2, hs'.1]
      · linarith [hs.2]
    · have hk2 := hz.2
      rw [hk] at hk2
      obtain ⟨u, rfl⟩ := G.next.surjective v
      have hf := G.handleFlip_visitLine (v := u) (s := s + 1) (by linarith [hs.1]) (by linarith)
      rw [add_sub_cancel_right] at hf
      rw [← hf.2, G.handleFlip_handleFlip hf.1] at hflip
      rcases G.eq_of_visitLine_eq (abs_lt.2 ⟨by linarith [hs.1], by linarith⟩) ha' hflip with
        ⟨-, e⟩ | ⟨-, -, e, -⟩
      · linarith [hs.1, hs'.2]
      · linarith [hs.1]
    · linarith [hz.2]

/-- The spare circles are away from the real axis, the ports and the rim. -/
theorem spareCircle_spec (j : Fin G.numEmptyCircles) (t : ℝ) :
    3 ≤ (G.spareCircle j t).im ∧ ‖G.spareCircle j t‖ + 7 ≤ G.outerRadius ∧
      ∀ h, 2 ≤ ‖G.spareCircle j t - G.port h‖ := by
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hj' : ((j : ℕ) : ℝ) + 1 ≤ G.numEmptyCircles := by exact_mod_cast j.2
  have he : ‖exp (((2 * Real.pi * t : ℝ) : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have him : 3 ≤ (G.spareCircle j t).im := by
    have hlow := (abs_le.1 ((abs_im_le_norm (exp (((2 * Real.pi * t : ℝ) : ℂ) * I))).trans he.le)).1
    simp only [spareCircle, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    linarith
  refine ⟨him, ?_, fun h => ?_⟩
  · have h₁ := norm_add_le (((4 * ((j : ℕ) + 1) : ℝ) : ℂ) * I)
      (exp (((2 * Real.pi * t : ℝ) : ℂ) * I))
    rw [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), he] at h₁
    have h₂ : (0 : ℝ) ≤ G.numArrows := Nat.cast_nonneg _
    unfold outerRadius spareCircle at *
    push_cast at *
    linarith
  · refine le_trans ?_ (im_le_norm _)
    have := (im_le_norm (slotDir h.2)).trans (norm_slotDir h.2).le
    simp only [sub_im, port, add_im, crossingPoint, ofReal_im]
    linarith

/-- The spare circles lie in the region and outside the overlap. -/
theorem spareCircle_mem (j : Fin G.numEmptyCircles) (t : ℝ) :
    G.spareCircle j t ∈ G.handleDomain ∧ G.spareCircle j t ∉ G.handleOverlap := by
  obtain ⟨h₁, h₂, h₃⟩ := G.spareCircle_spec j t
  have h₄ : 3 ≤ ‖G.spareCircle j t + 4‖ := le_trans (by simpa using h₁) (im_le_norm _)
  refine ⟨⟨by linarith [G.sixteen_le_outerRadius], by linarith, fun h => by linarith [h₃ h]⟩, ?_⟩
  rintro ((h | h) | h)
  · linarith [h.1]
  · linarith [h.2]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    linarith [hk.2, h₃ k]

/-- A circle without arrows meets nothing. -/
theorem eq_of_handlePoint_spareCircle_eq {j : Fin G.numEmptyCircles} {t : ℝ} {z : ℂ}
    (hz : z ∈ G.handleDomain) (h : G.handlePoint (G.spareCircle j t) = G.handlePoint z) :
    G.spareCircle j t = z :=
  ((G.handlePoint_eq_iff (G.spareCircle_mem j t).1 hz).1 h).resolve_right
    fun h' => (G.spareCircle_mem j t).2 h'.1

/-- The spare circles are disjoint and simple. -/
theorem spareCircle_injective {j k : Fin G.numEmptyCircles} {s t : ℝ}
    (h : G.spareCircle j s = G.spareCircle k t) : j = k ∧ ∃ m : ℤ, t = s + m := by
  have hn : ∀ u : ℝ, ‖exp ((u : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I
  have hd : ((4 * (((j : ℕ) : ℝ) - (k : ℕ)) : ℝ) : ℂ) * I =
      exp (((2 * Real.pi * t : ℝ) : ℂ) * I) - exp (((2 * Real.pi * s : ℝ) : ℂ) * I) := by
    unfold spareCircle at h
    push_cast at h ⊢
    linear_combination h
  obtain rfl : j = k := by
    by_contra hjk
    have h1 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (k : ℕ)| := by
      have : ((j : ℕ) : ℤ) ≠ (k : ℕ) := by simpa [Fin.val_inj] using hjk
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 this)
    have h2 := norm_sub_le (exp (((2 * Real.pi * t : ℝ) : ℂ) * I))
      (exp (((2 * Real.pi * s : ℝ) : ℂ) * I))
    rw [← hd, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), hn, hn] at h2
    linarith
  refine ⟨rfl, ?_⟩
  rw [sub_self, mul_zero, ofReal_zero, zero_mul, eq_comm, sub_eq_zero, exp_eq_exp_iff_exists_int]
    at hd
  obtain ⟨m, hm⟩ := hd
  refine ⟨m, ?_⟩
  have := congrArg Complex.im hm
  simp at this
  have hpi := Real.pi_pos
  nlinarith

open scoped Classical in
/-- The derivative of the passage from the plane to the surface. -/
def handlePointDeriv (z : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if h : z ∈ G.handleDomain then
    (differential (𝓡 2) (𝓡 2) G.handleGluing.fold ⟨toPlane z, G.toPlane_mem h⟩).comp
      toPlane.toContinuousLinearEquiv.toContinuousLinearMap
  else 0

/-- The passage to the surface is an immersion. -/
theorem injective_handlePointDeriv {z : ℂ} (hz : z ∈ G.handleDomain) :
    Injective (G.handlePointDeriv z) := by
  rw [handlePointDeriv, dif_pos hz]
  exact (bijective_differential (G.handleGluing.isLocalDiffeomorph_fold _) (by simp)).1.comp
    toPlane.injective

/-- A smooth curve in the region gives a smooth curve on the surface, with the velocity carried
over by the derivative. -/
theorem handlePoint_comp {c : ℝ → ℂ} {t : ℝ} {d : ℂ} (hc : ContDiffAt ℝ ∞ c t)
    (hd : HasDerivAt c d t) (ht : c t ∈ G.handleDomain) :
    ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ (fun u => G.handlePoint (c u)) t ∧
      (curveVelocity (𝓡 2) (fun u => G.handlePoint (c u)) t : EuclideanSpace ℝ (Fin 2)) =
        G.handlePointDeriv (c t) d := by
  set a : G.handleGluing.domain := ⟨toPlane (c t),
    show toPlane.symm (toPlane (c t)) ∈ G.handleDomain by simpa using ht⟩
  classical
  let g : ℝ → G.handleGluing.domain := fun u =>
    if h : toPlane (c u) ∈ G.handleGluing.domain then ⟨_, h⟩ else a
  have hga : g t = a := dif_pos a.2
  have hP : ContDiffAt ℝ ∞ (fun u => toPlane (c u)) t :=
    toPlane.toContinuousLinearEquiv.contDiff.contDiffAt.comp t hc
  have hnhds : ∀ᶠ u in 𝓝 t, c u ∈ G.handleDomain :=
    hc.continuousAt.preimage_mem_nhds (G.isOpen_handleDomain.mem_nhds ht)
  have hval : (Subtype.val ∘ g) =ᶠ[𝓝 t] fun u => toPlane (c u) := hnhds.mono fun u hu => by
    simp [g, show toPlane (c u) ∈ G.handleGluing.domain from
      show toPlane.symm (toPlane (c u)) ∈ G.handleDomain by simpa using hu]
  have hgs : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ g t :=
    (G.handleGluing.domain.isLocalDiffeomorph_val (g t)).contMDiffAt_of_comp_o
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hP.continuousAt.congr hval.symm))
      (hP.contMDiffAt.congr_of_eventuallyEq hval)
  have he : (fun u => G.handlePoint (c u)) =ᶠ[𝓝 t] G.handleGluing.fold ∘ g :=
    hnhds.mono fun u hu => by
      show G.handlePoint (c u) = G.handleGluing.fold (g u)
      rw [G.handlePoint_of_mem hu, show g u = ⟨_, G.toPlane_mem hu⟩ from dif_pos _]
  refine ⟨(((G.handleGluing.contMDiff_fold (g t)).comp t hgs).congr_of_eventuallyEq he), ?_⟩
  have hgd : differential 𝓘(ℝ) (𝓡 2) g t (1 : ℝ) = toPlane d := by
    have h1 : differential 𝓘(ℝ) (𝓡 2) (Subtype.val ∘ g) t (1 : ℝ) = toPlane d := by
      rw [show differential 𝓘(ℝ) (𝓡 2) (Subtype.val ∘ g) t = fderiv ℝ (fun u => toPlane (c u)) t
        from hval.mfderiv_eq.trans mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv.trans
        (toPlane.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hd).deriv
    rw [differential_comp (contMDiff_subtype_val (n := ∞) |>.mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp))] at h1
    exact (DFunLike.congr_fun (congrArg (fun A : _ →L[ℝ] _ => A.comp
      (differential 𝓘(ℝ) (𝓡 2) g t)) (mfderiv_opens_val G.handleGluing.domain (g t))) (1 : ℝ)).symm.trans h1
  show mfderiv 𝓘(ℝ) (𝓡 2) (fun u => G.handlePoint (c u)) t (1 : ℝ) = _
  rw [he.mfderiv_eq, handlePointDeriv, dif_pos ht]
  show differential 𝓘(ℝ) (𝓡 2) (G.handleGluing.fold ∘ g) t (1 : ℝ) = _
  rw [differential_comp ((G.handleGluing.contMDiff_fold _).mdifferentiableAt (by simp))
    (hgs.mdifferentiableAt (by simp)), hga]
  exact congrArg _ hgd

/-- The passage to the surface keeps the sign of a frame. -/
theorem isPositiveFrame_handlePointDeriv {z : ℂ} (hz : z ∈ G.handleDomain) (u v : ℂ) :
    IsPositiveFrame (G.handleGluing.surface.orientation.orient (G.handlePoint z))
      (planeFrame (G.handlePointDeriv z u) (G.handlePointDeriv z v)) ↔
      0 < u.re * v.im - u.im * v.re := by
  have hp := G.handleGluing.isOrientationPreserving_fold
    ⟨toPlane z, show toPlane.symm (toPlane z) ∈ G.handleDomain by simpa using hz⟩
  obtain ⟨hfr, hp⟩ := hp
  have he : frameMap (differential (𝓡 2) (𝓡 2) G.handleGluing.fold
      ⟨toPlane z, show toPlane.symm (toPlane z) ∈ G.handleDomain by simpa using hz⟩).toLinearMap
      hfr (planeFrame (toPlane u) (toPlane v)) =
      planeFrame (G.handlePointDeriv z u) (G.handlePointDeriv z v) := by
    funext k
    simp only [frameMap, planeFrame, Fin.cast_cast, handlePointDeriv, dif_pos hz]
    generalize Fin.cast _ k = i
    fin_cases i <;> rfl
  rw [G.handlePoint_of_mem hz, ← he, ← hp, InvolutionGluing.domainOrientation,
    standardOrientation, ManifoldOrientation.restrict_ofVectorSpace_orient, euclideanOrientation,
    Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, planeFrame, toPlane, mul_comm u.im v.re]

end Canon.GaussDiagram

end
