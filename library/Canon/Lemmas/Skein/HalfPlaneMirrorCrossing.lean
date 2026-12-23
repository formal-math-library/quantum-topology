/-
The crossing of two arcs of the half-plane next to a common end point, with the other ribbon on
top, and the skein triple it forms with the two smoothings in exchanged roles.
-/
import Canon.Lemmas.Skein.MarkedHalfPlane

/-!
# The mirrored crossing in the half-plane

`Skein.HalfPlaneCrossing.crossingTangle` is the crossing of the ribbons over the graphs
`x₀ = exp x₁` and `x₀ = exp (-x₁)` of the half-plane in which the first ribbon passes over the
second.  This file constructs the crossing of the same two curves in which the second ribbon
passes over the first, with the same ends.  Seen in the coordinate ball
`Skein.HalfPlaneCrossing.tiltBall` turned by a quarter turn about its vertical axis, it is the
standard crossing, and the two smoothings exchange their roles: the mirrored crossing, the
`∞`-smoothing and the `0`-smoothing of the original crossing form a skein triple.

## Main definitions and statements

* `Skein.HalfPlaneCrossing.turn`, `Skein.HalfPlaneCrossing.turnBall`: the quarter turn
  `(x, y, z) ↦ (-y, x, z)` and the turned coordinate ball.
* `Skein.HalfPlaneCrossing.mirrorLow`, `Skein.HalfPlaneCrossing.mirrorHigh`: the two ribbons of
  the mirrored crossing.
* `Skein.HalfPlaneCrossing.mirrorTangle`: the mirrored crossing, a stated tangle.
* `Skein.HalfPlaneCrossing.mem_mirrorTangle_iff`: its points next to the crossing point.
* `Skein.HalfPlaneCrossing.isSkeinTriple_mirrorTangle`: the skein triple.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneCrossing

open HalfPlaneBand

/-! ### The quarter turn -/

/-- The quarter turn `(x, y, z) ↦ (-y, x, z)` of `ℝ³` about the third coordinate axis. -/
def turn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The first coordinate of a turned point. -/
theorem turn_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : turn p 0 = -p 1 := by
  simp [turn]

/-- The second coordinate of a turned point. -/
theorem turn_apply_one (p : EuclideanSpace ℝ (Fin 3)) : turn p 1 = p 0 := by
  simp [turn]

/-- The third coordinate of a turned point. -/
theorem turn_apply_two (p : EuclideanSpace ℝ (Fin 3)) : turn p 2 = p 2 := by
  simp [turn]

/-- The quarter turn has determinant `1`. -/
theorem det_turn : turn.det = 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turn_apply_zero, turn_apply_one, turn_apply_two]

/-- The quarter turn is injective. -/
theorem injective_turn : Function.Injective turn := by
  intro p q h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [turn_apply_zero, turn_apply_one, turn_apply_two] at h0 h1 h2
  ext k
  fin_cases k
  · exact h1
  · change p 1 = q 1
    linarith
  · exact h2

/-- The quarter turn maps the standard ball into itself. -/
theorem turn_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    turn p ∈ standardBall := by
  intro k
  fin_cases k
  · change |turn p 0| ≤ 3
    rw [turn_apply_zero, abs_neg]
    exact hp 1
  · change |turn p 1| ≤ 3
    rw [turn_apply_one]
    exact hp 0
  · change |turn p 2| ≤ 3
    rw [turn_apply_two]
    exact hp 2

/-- The quarter turn maps the standard ball onto itself. -/
theorem image_turn_standardBall : turn '' standardBall = standardBall := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact turn_mem_standardBall hp
  · intro hq
    refine ⟨!₂[q 1, -q 0, q 2], ?_, ?_⟩
    · refine mk_mem_standardBall (hq 1) ?_ (hq 2)
      rw [abs_neg]
      exact hq 0
    · ext k
      fin_cases k
      · change turn !₂[q 1, -q 0, q 2] 0 = q 0
        rw [turn_apply_zero]
        simp
      · change turn !₂[q 1, -q 0, q 2] 1 = q 1
        rw [turn_apply_one]
        simp
      · change turn !₂[q 1, -q 0, q 2] 2 = q 2
        rw [turn_apply_two]
        simp

/-- The turned coordinate ball of the thickened half-plane: the tilted coordinate ball after the
quarter turn.  The point `(x, y, z)` of `ℝ³` goes to the point over `(exp (-y - x), x - y)` at
the height `z + x + y`. -/
def turnBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 × ℝ :=
  tiltBall (turn p)

/-- The turned coordinate ball has the same image of the standard ball as the tilted one. -/
theorem image_turnBall_standardBall : turnBall '' standardBall = tiltBall '' standardBall := by
  have : turnBall = tiltBall ∘ turn := rfl
  rw [this, image_comp, image_turn_standardBall]

/-- The tilted coordinate ball is injective. -/
theorem injective_tiltBall : Function.Injective tiltBall := by
  have he : tiltBall = fun p => crossBall (tilt p) := funext tiltBall_eq
  rw [he]
  exact injective_crossBall.comp injective_tilt

/-- The map `turnBall` parametrises an oriented coordinate ball of the thickened half-plane. -/
theorem isOrientedBall_turnBall :
    IsOrientedBall (thickenedOrientation halfPlaneOrientation) turnBall := by
  obtain ⟨h1, h2, -⟩ := isOrientedBall_tiltBall
  have ht : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => turn p) := turn.contDiff
  refine ⟨h1.comp ht.contMDiff, fun x => ?_, (injective_tiltBall.comp injective_turn).injOn⟩
  have hdet : 0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => turn p) x).det := by
    rw [turn.hasFDerivAt.fderiv, det_turn]
    exact one_pos
  have h3 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun p : EuclideanSpace ℝ (Fin 3) => turn p) (g := tiltBall) (x := x)
    (h2 (turn x)) h3 (h1.mdifferentiableAt (by simp)) (ht.contMDiff.mdifferentiableAt (by simp))

/-- If the points of the coordinate ball `φ` lying on `T` are those of the picture `P`, then `T`
meets the image of the ball `B` in the image of `P`. -/
theorem inter_image_of_forall_mem_iff {α β : Type*} {φ : α → β} {T : Set β} {P B : Set α}
    (h : ∀ p ∈ B, φ p ∈ T ↔ p ∈ P) : T ∩ φ '' B = φ '' (P ∩ B) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨p, ⟨(h p hp).1 hx, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpP, hp⟩, rfl⟩
    exact ⟨(h p hp).2 hpP, p, hp, rfl⟩

/-! ### The mirrored crossing -/

/-- The lower ribbon of the mirrored crossing: it stands over the graph
`x₀ = exp x₁ * cut (-8) r x₁`, `-8 ≤ x₁ ≤ r`, at the heights `-hill x₁ - x₁`. -/
def mirrorLow (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp w) (fun w => w) (fun w => -hill w - w) (-8) r

/-- The upper ribbon of the mirrored crossing: it stands over the graph
`x₀ = exp (-x₁) * cut (-10) 9 x₁`, `-10 ≤ x₁ ≤ 9`, at the heights `hill x₁ + x₁`. -/
def mirrorHigh : Set (EuclideanHalfSpace 2 × ℝ) :=
  ribbon (fun w => Real.exp (-w)) (fun w => w) (fun w => hill w + w) (-10) 9

section Param

variable {r : ℝ} (h9 : 9 ≤ r) (h10 : 1 / 2 < |r - 10|) {Z : Set (EuclideanHalfSpace 2)}
  (hZ : pt 0 (-8) ∈ Z ∧ pt 0 r ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)

include h9 h10 hZ

/-- The two ribbons of the mirrored crossing form a boundary tangle: the ribbon over the graph
`x₀ = exp x₁ * cut (-8) r x₁` at the heights `-hill x₁ - x₁`, and the ribbon over the graph
`x₀ = exp (-x₁) * cut (-10) 9 x₁` at the heights `hill x₁ + x₁`.  They have the ends of the
ribbons of the crossing, and over the point `(1, 0)` the second passes over the first. -/
theorem isTangleParam_mirror :
    IsTangleParam (𝓡∂ 2) Z (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun j => ribbonBand (![fun w => Real.exp w, fun w => Real.exp (-w)] j)
        (![fun w => w, fun w => w] j)
        (![fun w => -hill w - w, fun w => hill w + w] j)
        (![-8, -10] j) (![r, 9] j)) := by
  have hr1 : hill r = 0 := hill_of_ge (by linarith)
  refine isTangleParam_pair ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨Real.contDiff_exp, Real.contDiff_exp.comp contDiff_neg⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w => Real.exp_pos _, fun w => Real.exp_pos _⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_id, contDiff_id⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨contDiff_hill.neg.sub contDiff_id, contDiff_hill.add contDiff_id⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by norm_num⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero),
      fun w _ => Or.inr (by rw [deriv_id'']; exact one_ne_zero)⟩
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun w _ w' _ _ e => Or.inl e, fun w _ w' _ _ e => Or.inl e⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro w hw w' hw' e0 rfl
    rcases lt_trichotomy w 0 with hlt | rfl | hgt
    · exfalso
      rw [cut_eq_one (p := -10) (by linarith [hw.1]) (by linarith), mul_one] at e0
      have h1 : Real.exp w * cut (-8) r w ≤ Real.exp w :=
        mul_le_of_le_one_right (Real.exp_pos _).le (cut_le_one _ _ _)
      have h2 : Real.exp w < 1 := Real.exp_lt_one_iff.2 hlt
      have h3 : 1 < Real.exp (-w) := Real.one_lt_exp_iff.2 (by linarith)
      linarith
    · rw [hill_zero]
      norm_num
    · rcases le_or_gt w 8 with h8 | h8
      · exfalso
        rw [cut_eq_one (p := -8) (by linarith) (by linarith), mul_one] at e0
        have h1 : Real.exp (-w) * cut (-10) 9 w ≤ Real.exp (-w) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (cut_le_one _ _ _)
        have h2 : Real.exp (-w) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        have h3 : 1 < Real.exp w := Real.one_lt_exp_iff.2 hgt
        linarith
      · rw [hill_of_ge (by linarith), abs_of_neg (by linarith)]
        linarith
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hill_of_one_le (x := -8) (by norm_num), hr1, hill_of_one_le (x := -10) (by norm_num),
      hill_of_one_le (x := 9) (by norm_num)]
    constructor
    · rw [abs_of_pos (by linarith)]
      linarith
    · norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro w (rfl | rfl) w' (rfl | rfl)
    · rw [hill_of_one_le (x := -8) (by norm_num), hill_of_one_le (x := -10) (by norm_num)]
      norm_num
    · rw [hill_of_one_le (x := -8) (by norm_num), hill_of_one_le (x := 9) (by norm_num)]
      norm_num
    · rw [hr1, hill_of_one_le (x := -10) (by norm_num)]
      rw [show (-0 - w - (0 + -10) : ℝ) = -(w - 10) by ring, abs_neg]
      exact h10
    · rw [hr1, hill_of_one_le (x := 9) (by norm_num), abs_of_neg (by linarith)]
      linarith
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hZ.1, hZ.2.1⟩, hZ.2.2.1, hZ.2.2.2⟩

end Param

section Membership

variable {r : ℝ} {x : EuclideanHalfSpace 2 × ℝ}

/-- The points of the lower ribbon of the mirrored crossing. -/
theorem mem_mirrorLow : x ∈ mirrorLow r ↔ ∃ w ∈ Icc (-8 : ℝ) r,
    x.1.val 0 = Real.exp w * cut (-8) r w ∧ x.1.val 1 = w ∧ |x.2 - (-hill w - w)| ≤ 1 / 4 :=
  Iff.rfl

/-- The points of the upper ribbon of the mirrored crossing. -/
theorem mem_mirrorHigh : x ∈ mirrorHigh ↔ ∃ w ∈ Icc (-10 : ℝ) 9,
    x.1.val 0 = Real.exp (-w) * cut (-10) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - (hill w + w)| ≤ 1 / 4 := Iff.rfl

end Membership

section Pictures

variable {r : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

/-- In the tilted coordinate ball the lower ribbon of the mirrored crossing is the ribbon over
the first coordinate axis at the depth of the hill. -/
theorem tiltBall_mem_mirrorLow (h9 : 9 ≤ r) (hp : p ∈ standardBall) :
    tiltBall p ∈ mirrorLow r ↔ p 1 = 0 ∧ |p 2 + hill (p 0)| ≤ 1 / 4 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_mirrorLow]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, rfl, e2⟩
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have hp1 : p 1 = 0 := by linarith [Real.exp_injective e0]
    have e : p 2 + (p 1 - p 0) - (-hill (p 0 + p 1) - (p 0 + p 1)) = p 2 + hill (p 0) := by
      rw [hp1, add_zero]
      ring
    rw [e] at e2
    exact ⟨hp1, e2⟩
  · rintro ⟨hp1, e2⟩
    refine ⟨p 0, ⟨by linarith, by linarith⟩, ?_, by rw [hp1, add_zero], ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one, hp1, sub_zero]
    · have e : p 2 + (p 1 - p 0) - (-hill (p 0) - p 0) = p 2 + hill (p 0) := by
        rw [hp1]
        ring
      rw [e]
      exact e2

/-- In the tilted coordinate ball the upper ribbon of the mirrored crossing is the ribbon over
the second coordinate axis at the height of the hill. -/
theorem tiltBall_mem_mirrorHigh (hp : p ∈ standardBall) :
    tiltBall p ∈ mirrorHigh ↔ p 0 = 0 ∧ |p 2 - hill (p 1)| ≤ 1 / 4 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  rw [mem_mirrorHigh]
  simp only [tiltBall_val_zero, tiltBall_val_one, tiltBall_snd]
  constructor
  · rintro ⟨w, -, e0, rfl, e2⟩
    rw [cut_eq_one (by linarith) (by linarith), mul_one] at e0
    have hp0 : p 0 = 0 := by linarith [Real.exp_injective e0]
    have e : p 2 + (p 1 - p 0) - (hill (p 0 + p 1) + (p 0 + p 1)) = p 2 - hill (p 1) := by
      rw [hp0, zero_add]
      ring
    rw [e] at e2
    exact ⟨hp0, e2⟩
  · rintro ⟨hp0, e2⟩
    refine ⟨p 1, ⟨by linarith, by linarith⟩, ?_, by rw [hp0, zero_add], ?_⟩
    · rw [cut_eq_one (by linarith) (by linarith), mul_one, hp0, zero_sub]
    · have e : p 2 + (p 1 - p 0) - (hill (p 1) + p 1) = p 2 - hill (p 1) := by
        rw [hp0]
        ring
      rw [e]
      exact e2

end Pictures

section Outside

variable {r : ℝ} {x : EuclideanHalfSpace 2 × ℝ}

/-- Outside the coordinate ball the lower ribbon of the mirrored crossing and the upper ribbon
of the crossing coincide. -/
theorem mem_mirrorLow_iff_of_notMem (h9 : 9 ≤ r) (hx : x ∉ tiltBall '' standardBall) :
    x ∈ mirrorLow r ↔ x ∈ strandOver r := by
  have key : ∀ w : ℝ, x.1.val 0 = Real.exp w * cut (-8) r w → x.1.val 1 = w → w ∈ Icc (-8 : ℝ) r →
      (|x.2 - (-hill w - w)| ≤ 1 / 4 ∨ |x.2 - (hill w - w)| ≤ 1 / 4) → 1 ≤ |w| := by
    intro w h0 h1 hw h2
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    have hh0 := hill_nonneg w
    have hh1 := hill_le_one w
    refine hx (mem_image_tiltBall (u := w) (v := 0) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by norm_num) ?_ ?_ (by rw [h1, add_zero]))
    · rcases h2 with h2 | h2
      · have h2' := abs_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h2' := abs_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [h0, cut_eq_one (by linarith) (by linarith), mul_one, sub_zero]
  constructor
  · intro h
    obtain ⟨w, hw, h0, h1, h2⟩ := mem_mirrorLow.1 h
    have hw1 := key w h0 h1 hw (Or.inl h2)
    rw [hill_of_one_le hw1] at h2
    refine mem_strandOver.2 ⟨w, hw, h0, h1, ?_⟩
    rw [hill_of_one_le hw1]
    simpa using h2
  · intro h
    obtain ⟨w, hw, h0, h1, h2⟩ := mem_strandOver.1 h
    have hw1 := key w h0 h1 hw (Or.inr h2)
    rw [hill_of_one_le hw1] at h2
    refine mem_mirrorLow.2 ⟨w, hw, h0, h1, ?_⟩
    rw [hill_of_one_le hw1]
    simpa using h2

/-- Outside the coordinate ball the upper ribbon of the mirrored crossing and the lower ribbon
of the crossing coincide. -/
theorem mem_mirrorHigh_iff_of_notMem (hx : x ∉ tiltBall '' standardBall) :
    x ∈ mirrorHigh ↔ x ∈ strandUnder := by
  have key : ∀ w : ℝ, x.1.val 0 = Real.exp (-w) * cut (-10) 9 w → x.1.val 1 = w →
      w ∈ Icc (-10 : ℝ) 9 →
      (|x.2 - (hill w + w)| ≤ 1 / 4 ∨ |x.2 - (-hill w + w)| ≤ 1 / 4) → 1 ≤ |w| := by
    intro w h0 h1 hw h2
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    have hh0 := hill_nonneg w
    have hh1 := hill_le_one w
    refine hx (mem_image_tiltBall (u := 0) (v := w) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) ?_ ?_ (by rw [h1, zero_add]))
    · rcases h2 with h2 | h2
      · have h2' := abs_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h2' := abs_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [h0, cut_eq_one (by linarith) (by linarith), mul_one, zero_sub]
  constructor
  · intro h
    obtain ⟨w, hw, h0, h1, h2⟩ := mem_mirrorHigh.1 h
    have hw1 := key w h0 h1 hw (Or.inl h2)
    rw [hill_of_one_le hw1] at h2
    refine mem_strandUnder.2 ⟨w, hw, h0, h1, ?_⟩
    rw [hill_of_one_le hw1]
    simpa using h2
  · intro h
    obtain ⟨w, hw, h0, h1, h2⟩ := mem_strandUnder.1 h
    have hw1 := key w h0 h1 hw (Or.inr h2)
    rw [hill_of_one_le hw1] at h2
    refine mem_mirrorHigh.2 ⟨w, hw, h0, h1, ?_⟩
    rw [hill_of_one_le hw1]
    simpa using h2

end Outside

/-! ### The mirrored crossing as a stated tangle, and its skein triple -/

section Triple

variable {L : Type*} {Z : Set (EuclideanHalfSpace 2)} {r : ℝ} (h9 : 9 ≤ r)
  (h10 : 1 / 2 < |r - 10|) (hZ : pt 0 (-8) ∈ Z ∧ pt 0 r ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)
  (a₁ b₁ a₂ b₂ : L)

/-- The mirrored crossing: the stated tangle of the two ribbons `mirrorLow r` and `mirrorHigh`.
It has the ends of the crossing `Skein.HalfPlaneCrossing.crossingTangle`, with the same labels:
they lie over the boundary points `(0, -8)`, `(0, r)`, `(0, -10)`, `(0, 9)`, at the heights `8`,
`-r`, `-10`, `9`, and carry the labels `a₁`, `b₁`, `a₂`, `b₂`. -/
def mirrorTangle : StatedTangle (𝓡∂ 2) Z L :=
  pairTangle ![fun b => bif b then b₁ else a₁, fun b => bif b then b₂ else a₂]
    (isTangleParam_mirror h9 h10 hZ)

/-- The set of points of the mirrored crossing is the union of its two ribbons. -/
theorem mirrorTangle_fst :
    (mirrorTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 = mirrorLow r ∪ mirrorHigh := by
  refine pairTangle_fst _ _
    (Fin.forall_fin_two.2 ⟨fun w => (Real.exp_pos _).le, fun w => (Real.exp_pos _).le⟩) ?_
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by norm_num⟩

/-- The ends of the mirrored crossing are those of the crossing. -/
theorem mirrorTangle_snd :
    (mirrorTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.2 = tripleEnds r a₁ b₁ a₂ b₂ := by
  funext l
  ext x
  rw [mirrorTangle, mem_pairTangle_snd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cond_false, cond_true]
  rw [hill_of_one_le (x := -8) (by norm_num), hill_of_ge (w := r) (by linarith),
    hill_of_one_le (x := -10) (by norm_num), hill_of_one_le (x := 9) (by norm_num),
    neg_zero, zero_sub, zero_sub, neg_neg, zero_add, zero_add]
  rfl

/-- The mirrored crossing in the coordinates `(u, v)` of the half-plane, in which a point is
`(exp (u - v), u + v)`, the heights being counted from `v - u`: for `|u| ≤ 3`, `|v| ≤ 3` and
heights within `3` of `v - u`, it consists of the ribbon over the axis `v = 0` at the height
`-hill u` and of the ribbon over the axis `u = 0` at the height `hill v`.  In the crossing
`Skein.HalfPlaneCrossing.crossingTangle` the two heights are `hill u` and `-hill v`. -/
theorem mem_mirrorTangle_iff {x : EuclideanHalfSpace 2 × ℝ} {u v : ℝ} (hu : |u| ≤ 3)
    (hv : |v| ≤ 3) (hz : |x.2 - (v - u)| ≤ 3) (h0 : x.1.val 0 = Real.exp (u - v))
    (h1 : x.1.val 1 = u + v) :
    x ∈ (mirrorTangle h9 h10 hZ a₁ b₁ a₂ b₂).1.1 ↔
      (v = 0 ∧ |x.2 - (v - u) + hill u| ≤ 1 / 4) ∨
        (u = 0 ∧ |x.2 - (v - u) - hill v| ≤ 1 / 4) := by
  have hp := mk_mem_standardBall hu hv hz
  conv_lhs => rw [← tiltBall_eq_of h0 h1]
  rw [mirrorTangle_fst, mem_union, tiltBall_mem_mirrorLow h9 hp, tiltBall_mem_mirrorHigh hp]
  simp

/-- The turned coordinate ball in the coordinates of the half-plane. -/
theorem turnBall_apply (p : EuclideanSpace ℝ (Fin 3)) :
    turnBall p = (pt (Real.exp (-p 1 - p 0)) (-p 1 + p 0), p 2 + (p 0 - -p 1)) := by
  rw [turnBall, tiltBall_apply, turn_apply_zero, turn_apply_one, turn_apply_two]

/-- **The mirrored crossing and the two smoothings form a skein triple, in exchanged roles.**
The mirrored crossing of the two ribbons over the graphs `x₀ = exp x₁` and `x₀ = exp (-x₁)`, in
which the second ribbon passes over the first, is the crossing tangle of a skein triple whose
`0`-smoothing is the `∞`-smoothing of the crossing `Skein.HalfPlaneCrossing.crossingTangle`, and
whose `∞`-smoothing is its `0`-smoothing. -/
theorem isSkeinTriple_mirrorTangle :
    (mirrorTangle h9 h10 hZ a₁ b₁ a₂ b₂).IsSkeinTriple halfPlaneOrientation
      (inftyTangle h9 h10 hZ a₁ b₁ a₂ b₂) (zeroTangle h9 h10 hZ a₁ b₁ a₂ b₂) := by
  have hr8 : 0 < r + 8 := by linarith
  have hB : turnBall '' standardBall = tiltBall '' standardBall := image_turnBall_standardBall
  refine ⟨turnBall, isOrientedBall_turnBall,
    ⟨0, 2, _, _, isTangleParam_mirror h9 h10 hZ, rfl, Or.inr ?_, Or.inr ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, 10 / 19, 1 / 19, 1, by norm_num, by norm_num, fun t ht s hs =>
      ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩⟩
    have hpar : param (-10) 9 (10 / 19 + 1 / 19 * t) = t := by
      unfold param
      ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [ribbonBand_apply, curve, hpar, turnBall_apply,
      cut_eq_one (by linarith [ht.1]) (by linarith [ht.2]), mul_one]
    simp only [one_mul, overRibbon, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, neg_zero, zero_sub, zero_add, sub_zero, Prod.mk.injEq, true_and]
    ring
  · refine ⟨0, 8 / (r + 8), -(1 / (r + 8)), 1, neg_ne_zero.2 (one_div_ne_zero hr8.ne'),
      by norm_num, fun t ht s hs => ?_⟩
    have hpar : param (-8) r (8 / (r + 8) + -(1 / (r + 8)) * t) = -t := by
      unfold param
      field_simp
      ring
    have e1 : 8 / (r + 8) + -(1 / (r + 8)) * t = (8 - t) / (r + 8) := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      exact div_nonneg (by linarith [ht.2]) hr8.le
    · rw [e1, div_le_one hr8]
      linarith [ht.1]
    · simp only [Matrix.cons_val_zero]
      rw [ribbonBand_apply, curve, hpar, turnBall_apply,
        cut_eq_one (by linarith [ht.2]) (by linarith [ht.1]), mul_one, hill_neg]
      simp only [one_mul, underRibbon, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_sub, sub_zero, add_zero, Prod.mk.injEq, true_and]
      ring
  · rw [mirrorTangle_fst]
    refine inter_image_of_forall_mem_iff fun p hp => ?_
    have hq := turn_mem_standardBall hp
    rw [mem_union, turnBall, tiltBall_mem_mirrorLow h9 hq, tiltBall_mem_mirrorHigh hq,
      turn_apply_zero, turn_apply_one, turn_apply_two, hill_neg, neg_eq_zero]
    change _ ↔ (p 1 = 0 ∧ |p 2 - hill (p 0)| ≤ 1 / 4) ∨ (p 0 = 0 ∧ |p 2 + hill (p 1)| ≤ 1 / 4)
    tauto
  · rw [inftyTangle_fst]
    refine inter_image_of_forall_mem_iff fun p hp => ?_
    have hq := turn_mem_standardBall hp
    rw [mem_union, turnBall, tiltBall_mem_inftyRight h9 hq, tiltBall_mem_inftyLeft hq,
      turn_apply_zero, turn_apply_one, turn_apply_two]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)
    rw [abs_eq (smoothAbs_pos _).le, show p 0 - -p 1 = p 0 + p 1 by ring]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inr (by linarith)⟩
      · exact ⟨h1, Or.inl (by linarith)⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, by linarith⟩
      · exact Or.inl ⟨h1, by linarith⟩
  · rw [zeroTangle_fst]
    refine inter_image_of_forall_mem_iff fun p hp => ?_
    have hq := turn_mem_standardBall hp
    rw [mem_union, turnBall, tiltBall_mem_zeroLow hq, tiltBall_mem_zeroHigh h9 hq,
      turn_apply_zero, turn_apply_one, turn_apply_two]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
    rw [abs_eq (smoothAbs_pos _).le, show -p 1 + p 0 = -(p 1 - p 0) by ring, smoothAbs_neg]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inl (by linarith)⟩
      · exact ⟨h1, Or.inr (by linarith)⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1, by linarith⟩
      · exact Or.inr ⟨h1, by linarith⟩
  · rw [hB, mirrorTangle_fst, inftyTangle_fst]
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨((strandOver_subset h9
          ((mem_mirrorLow_iff_of_notMem h9 hxB).1 hx)).resolve_left hxB).2, hxB⟩
      · exact ⟨((strandUnder_subset h9
          ((mem_mirrorHigh_iff_of_notMem hxB).1 hx)).resolve_left hxB).2, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · rcases (inftyRight_subset h9 hx).resolve_left hxB with h | h
        · exact ⟨Or.inl ((mem_mirrorLow_iff_of_notMem h9 hxB).2 h), hxB⟩
        · exact ⟨Or.inr ((mem_mirrorHigh_iff_of_notMem hxB).2 h), hxB⟩
      · rcases (inftyLeft_subset h9 hx).resolve_left hxB with h | h
        · exact ⟨Or.inl ((mem_mirrorLow_iff_of_notMem h9 hxB).2 h), hxB⟩
        · exact ⟨Or.inr ((mem_mirrorHigh_iff_of_notMem hxB).2 h), hxB⟩
  · rw [hB, mirrorTangle_fst, zeroTangle_fst]
    ext x
    constructor
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨((strandOver_subset h9
          ((mem_mirrorLow_iff_of_notMem h9 hxB).1 hx)).resolve_left hxB).1, hxB⟩
      · exact ⟨((strandUnder_subset h9
          ((mem_mirrorHigh_iff_of_notMem hxB).1 hx)).resolve_left hxB).1, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · rcases (zeroLow_subset h9 hx).resolve_left hxB with h | h
        · exact ⟨Or.inl ((mem_mirrorLow_iff_of_notMem h9 hxB).2 h), hxB⟩
        · exact ⟨Or.inr ((mem_mirrorHigh_iff_of_notMem hxB).2 h), hxB⟩
      · rcases (zeroHigh_subset h9 hx).resolve_left hxB with h | h
        · exact ⟨Or.inl ((mem_mirrorLow_iff_of_notMem h9 hxB).2 h), hxB⟩
        · exact ⟨Or.inr ((mem_mirrorHigh_iff_of_notMem hxB).2 h), hxB⟩
  · rw [mirrorTangle_snd, inftyTangle_snd]
  · rw [mirrorTangle_snd, zeroTangle_snd]

end Triple

end Skein.HalfPlaneCrossing
