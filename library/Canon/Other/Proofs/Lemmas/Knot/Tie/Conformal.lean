import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tie.Inversion
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension

/-!
# Conformal maps that send the round circle to a line

The map `x ↦ (2 x₁, 1 - ‖x‖ ^ 2, 2 x₂) / ‖x + e₀‖ ^ 2` sends the unit circle of the horizontal
plane to the first axis and the half space `x₀ > 0` into the unit ball. It is a special conformal
map followed by an affine one, so it keeps the type of every knot that avoids the ray
`x₀ ≤ -1` of the axis; the same holds after the inversion, with the ray `x₀ ≥ 1`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Real

namespace Canon.Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The denominator of the special conformal map with parameter `u` along the first axis. -/
def conformalDen (u : ℝ) (x : E) : ℝ := 1 + 2 * u * x 0 + u ^ 2 * ‖x‖ ^ 2

/-- The special conformal map with parameter `u` along the first axis. -/
def specialConformal (u : ℝ) (x : E) : E :=
  (conformalDen u x)⁻¹ • (x + axis (u * ‖x‖ ^ 2))

/-- The squared norm in coordinates. -/
lemma norm_sq_coords (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- The denominator is positive where `1 + u x₀` is. -/
lemma conformalDen_pos {u : ℝ} {x : E} (h : 0 < 1 + u * x 0) : 0 < conformalDen u x := by
  rw [conformalDen, norm_sq_coords]
  nlinarith [sq_pos_of_pos h, mul_nonneg (sq_nonneg u) (sq_nonneg (x 1)),
    mul_nonneg (sq_nonneg u) (sq_nonneg (x 2))]

/-- The special conformal map with parameter zero is the identity. -/
lemma specialConformal_zero (x : E) : specialConformal 0 x = x := by
  simp [specialConformal, conformalDen]

/-- The opposite parameter undoes a special conformal map. -/
lemma specialConformal_neg {u : ℝ} {x : E} (h : conformalDen u x ≠ 0) :
    conformalDen (-u) (specialConformal u x) ≠ 0 ∧
      specialConformal (-u) (specialConformal u x) = x := by
  set D := conformalDen u x with hD
  have hD' : D = 1 + 2 * u * x 0 + u ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    rw [hD, conformalDen, norm_sq_coords]
  have h0 : specialConformal u x 0 = (x 0 + u * ‖x‖ ^ 2) / D := by
    simp [specialConformal, ← hD, axis, div_eq_inv_mul, mul_add]
  have hn : ‖specialConformal u x‖ ^ 2 = ‖x‖ ^ 2 / D := by
    rw [norm_sq_coords (specialConformal u x)]
    simp [specialConformal, ← hD, axis, norm_sq_coords x]
    field_simp
    rw [hD']
    ring
  have hden : conformalDen (-u) (specialConformal u x) = 1 / D := by
    rw [conformalDen, h0, hn]
    field_simp
    rw [hD', norm_sq_coords]
    ring
  refine ⟨by rw [hden]; simp [h], ?_⟩
  rw [specialConformal, hden, hn]
  ext j
  fin_cases j <;> simp [specialConformal, ← hD, axis] <;> field_simp
  ring

/-- The special conformal maps are smooth in parameter and point where defined. -/
lemma contDiffAt_specialConformal {p : ℝ × E} (h : conformalDen p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry specialConformal) p := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × E => q.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
  have hn : ContDiff ℝ ∞ fun q : ℝ × E => ‖q.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have hd : ContDiff ℝ ∞ fun q : ℝ × E => conformalDen q.1 q.2 :=
    (contDiff_const.add ((contDiff_const.mul contDiff_fst).mul h0)).add
      ((contDiff_fst.pow 2).mul hn)
  exact (hd.contDiffAt.inv h).smul
    (contDiff_snd.add (contDiff_axis.comp (contDiff_fst.mul hn))).contDiffAt

/-- A knot keeps its type under a special conformal map whose family up to it has no pole on
the knot. -/
theorem exists_specialConformal_of_ne_zero {K : Knot} {c : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, conformalDen (c * u) (K.curve t) ≠ 0) :
    ∃ M : Knot, (M.curve = fun t => specialConformal c (K.curve t)) ∧ K.type = M.type := by
  have hne : ∀ u t, conformalDen (c * smoothTransition u) (K.curve t) ≠ 0 := fun u =>
    h _ ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  set H : ℝ → ℝ → E := fun u t => specialConformal (c * smoothTransition u) (K.curve t) with hH
  have hpair : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c * smoothTransition p.1, K.curve p.2) :=
    (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).prodMk
      (K.contDiff_curve.comp contDiff_snd)
  have hHs : ContDiff ℝ ∞ (uncurry H) := contDiff_iff_contDiffAt.2 fun p => by
    have h1 := contDiffAt_specialConformal (p := (c * smoothTransition p.1, K.curve p.2))
      (hne p.1 p.2)
    exact ContDiffAt.comp (g := uncurry specialConformal) (f := fun p : ℝ × ℝ =>
      (c * smoothTransition p.1, K.curve p.2)) p h1 hpair.contDiffAt
  have hfam : ∀ u, ∃ M : Knot, M.curve = H u := fun u => by
    set v := c * smoothTransition u
    have hu : ContDiff ℝ ∞ (uncurry H ∘ fun t => (u, t)) :=
      hHs.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨Knot.ofCurve (H u) hu
      (fun t => congrArg (specialConformal v) (K.periodic_curve t)) (fun t => ?_)
      (fun s t e => ?_), rfl⟩
    · have hv : ContDiffAt ℝ ∞ (specialConformal v) (K.curve t) :=
        (contDiffAt_specialConformal (p := (v, K.curve t)) (hne u t)).comp (K.curve t)
          (f := fun x => (v, x)) (contDiff_const.prodMk contDiff_id).contDiffAt
      have hv' : ContDiffAt ℝ ∞ (specialConformal (-v)) (specialConformal v (K.curve t)) :=
        (contDiffAt_specialConformal (p := (-v, specialConformal v (K.curve t)))
          (specialConformal_neg (hne u t)).1).comp (specialConformal v (K.curve t))
          (f := fun x => (-v, x)) (contDiff_const.prodMk contDiff_id).contDiffAt
      exact deriv_comp_ne_zero (K.contDiff_curve.differentiable (by simp) t)
        (hv.differentiableAt (by simp)) (hv'.differentiableAt (by simp))
        (Eventually.of_forall fun s => (specialConformal_neg (hne u s)).2)
        (K.deriv_curve_ne_zero t)
    · refine K.coe_eq_of_curve_eq ?_
      rw [← (specialConformal_neg (hne u s)).2, ← (specialConformal_neg (hne u t)).2]
      exact congrArg _ e
  obtain ⟨M, hM⟩ := hfam 1
  refine ⟨M, by rw [hM]; simp [hH, smoothTransition.one],
    Knot.type_eq_of_family (a := 0) (b := 1) hHs (fun u _ => hfam u) ?_ hM⟩
  simp [hH, smoothTransition.zero, specialConformal_zero]

/-- A knot keeps its type under a special conformal map whose family up to it has its poles
beside the knot on the axis. -/
theorem exists_specialConformal {K : Knot} {c : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < 1 + c * u * K.curve t 0) :
    ∃ M : Knot, (M.curve = fun t => specialConformal c (K.curve t)) ∧ K.type = M.type :=
  exists_specialConformal_of_ne_zero fun u hu t => (conformalDen_pos (h u hu t)).ne'

/-- Affine maps of positive determinant keep the type of a knot. -/
theorem exists_affine {K : Knot} (A B : E →L[ℝ] E) (hBA : ∀ x, B (A x) = x)
    (hAB : ∀ x, A (B x) = x) (hdet : 0 < A.det) (b : E) :
    ∃ M : Knot, (M.curve = fun t => A (K.curve t) + b) ∧ K.type = M.type := by
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos (Φ := fun x => A x + b)
    (Ψ := fun y => B (y - b)) (A.contDiff.add contDiff_const)
    (B.contDiff.comp (contDiff_id.sub contDiff_const)) (fun x => by simp [hBA])
    (fun y => by simp [hAB]) (by simpa using hdet)
  refine ⟨K.move ψ, funext fun t => ?_, Knot.type_eq_iff.2 (Knot.isIsotopic_move _ _)⟩
  exact hψ (K.curve t)

/-- The map sending the unit circle of the horizontal plane to the first axis, with pole at
`(-1, 0, 0)`. -/
def circleToAxis (x : E) : E := (conformalDen 1 x)⁻¹ • !₂[2 * x 1, 1 - ‖x‖ ^ 2, 2 * x 2]

/-- The turn about the third axis by a right angle, doubled, with its sign. -/
def quarterTurn (σ : ℝ) : E →L[ℝ] E :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, 2 * σ, 0; -(2 * σ), 0, 0; 0, 0, 2]

/-- The turn in coordinates. -/
lemma quarterTurn_apply (σ : ℝ) (y : E) :
    quarterTurn σ y = !₂[2 * σ * y 1, -(2 * σ * y 0), 2 * y 2] := by
  ext j
  fin_cases j <;> simp [quarterTurn, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- A knot keeps its type under the doubled quarter turn followed by a translation. -/
theorem exists_quarterTurn (K : Knot) {σ : ℝ} (hσ : σ * σ = 1) :
    ∃ M : Knot, (M.curve = fun t => quarterTurn σ (K.curve t) + !₂[0, 1, 0]) ∧
      K.type = M.type := by
  set B : E →L[ℝ] E :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, -(σ / 2), 0; σ / 2, 0, 0; 0, 0, 1 / 2]
  have hB : ∀ y, B y = !₂[-(σ / 2 * y 1), σ / 2 * y 0, y 2 / 2] := fun y => by
    ext j
    fin_cases j <;> simp [B, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, div_eq_inv_mul]
  refine exists_affine _ B (fun x => ?_) (fun x => ?_) ?_ _
  · rw [quarterTurn_apply, hB]
    ext j
    fin_cases j <;> simp
    · linear_combination x 0 * hσ
    · linear_combination x 1 * hσ
  · rw [quarterTurn_apply, hB]
    ext j
    fin_cases j <;> simp
    · linear_combination x 0 * hσ
    · linear_combination x 1 * hσ
    · ring
  · rw [quarterTurn, ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
    simp [Matrix.det_fin_three]
    nlinarith

/-- Where it is defined, the map to the axis is a special conformal map and an affine one. -/
lemma circleToAxis_eq {x : E} (h : 0 < conformalDen 1 x) :
    circleToAxis x = quarterTurn 1 (specialConformal 1 x) + !₂[0, 1, 0] := by
  rw [quarterTurn_apply]
  have hD : conformalDen 1 x = 1 + 2 * x 0 + ‖x‖ ^ 2 := by simp [conformalDen]
  ext j
  fin_cases j <;> simp [circleToAxis, specialConformal, axis] <;> field_simp
  rw [hD]; ring

/-- The inverted map to the axis is a special conformal map and an affine one. -/
lemma inversion_circleToAxis_eq {x : E} (h : 0 < conformalDen 1 x)
    (h' : 0 < conformalDen (-1) x) :
    inversion (circleToAxis x) = quarterTurn (-1) (specialConformal (-1) x) + !₂[0, 1, 0] := by
  rw [quarterTurn_apply]
  have hD : conformalDen 1 x = 1 + 2 * x 0 + ‖x‖ ^ 2 := by simp [conformalDen]
  have hD' : conformalDen (-1) x = 1 - 2 * x 0 + ‖x‖ ^ 2 := by simp [conformalDen]; ring
  have hn : ‖circleToAxis x‖ ^ 2 = conformalDen (-1) x / conformalDen 1 x := by
    rw [norm_sq_coords (circleToAxis x)]
    simp [circleToAxis]
    field_simp
    rw [hD, hD', norm_sq_coords]
    ring
  rw [inversion, hn]
  ext j
  fin_cases j <;> simp [circleToAxis, specialConformal, axis] <;> field_simp
  rw [hD']; ring

/-- The map to the axis sends the half space `x₀ > 0` into the unit ball and the other open half
space out of it. -/
lemma norm_circleToAxis_sq {x : E} (h : 0 < conformalDen 1 x) :
    ‖circleToAxis x‖ ^ 2 = 1 - 4 * x 0 / conformalDen 1 x := by
  have hD : conformalDen 1 x = 1 + 2 * x 0 + ‖x‖ ^ 2 := by simp [conformalDen]
  rw [norm_sq_coords (circleToAxis x)]
  simp [circleToAxis]
  field_simp
  rw [hD, norm_sq_coords]
  ring

end Canon.Tie
