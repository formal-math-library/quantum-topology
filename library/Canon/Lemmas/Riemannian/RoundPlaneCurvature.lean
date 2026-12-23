/-
The curvature of the plane with the metric of the round sphere.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Lemmas.Riemannian.RoundPlane

/-!
# The round sphere without a point has curvature one

* `Riemannian.christoffel_roundForm`: the Christoffel symbols of the metric
  `4 (dx² + dy²) / (1 + x² + y²)²` of the plane.
* `Riemannian.curvature_roundForm`: its curvature tensor, `R(u, v) w = g(v, w) u - g(u, w) v`.
* `Riemannian.sectionalCurvature_roundForm`: its sectional curvature is one.
-/

open scoped RealInnerProductSpace

namespace Riemannian

/-- The derivative of the function `1 + x² + y²` at `y` is `v ↦ 2 ⟪y, v⟫`. -/
theorem hasFDerivAt_roundDenom (y : E2) : HasFDerivAt roundDenom ((2 : ℝ) • innerSL ℝ y) y := by
  have h (i : Fin 2) : HasFDerivAt (fun p : E2 => p i) (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
  refine ((((h 0).pow 2).const_add 1).add ((h 1).pow 2)).congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The derivative of the metric `roundForm`. -/
theorem fderiv_roundForm (y w u v : E2) :
    fderiv ℝ roundForm y w u v = -(16 * ⟪y, w⟫ / roundDenom y ^ 3) * ⟪u, v⟫ := by
  have hN := roundDenom_pos y
  have h : HasDerivAt (fun x : ℝ => (2 / x) ^ 2) (-(8 / roundDenom y ^ 3)) (roundDenom y) := by
    refine (((hasDerivAt_const (roundDenom y) (2 : ℝ)).div (hasDerivAt_id (roundDenom y))
      hN.ne').pow 2).congr_deriv ?_
    simp
    field_simp
    ring
  have hs {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : E2 → ℝ} {c' : E2 →L[ℝ] ℝ}
      (hc : HasFDerivAt c c' y) (B : G) : HasFDerivAt (fun z => c z • B) (c'.smulRight B) y :=
    hc.smul_const B
  have h1 : HasFDerivAt roundForm _ y :=
    hs (h.comp_hasFDerivAt y (hasFDerivAt_roundDenom y)) (innerSL ℝ : E2 →L[ℝ] E2 →L[ℝ] ℝ)
  rw [h1.fderiv]
  change (-(8 / roundDenom y ^ 3) * (2 * innerSL ℝ y w)) * innerSL ℝ u v = _
  rw [innerSL_apply_apply, innerSL_apply_apply]
  ring

/-- The Christoffel symbols of the metric `roundForm`. -/
theorem christoffel_roundForm (y u v : E2) : christoffel roundForm y u v =
    -(2 / roundDenom y) • (⟪y, u⟫ • v + ⟪y, v⟫ • u - ⟪u, v⟫ • y) := by
  have hN := roundDenom_pos y
  have hi : (roundForm y).IsInvertible := isInvertible_of_pos _ fun a ha => by
    rw [roundForm_self]
    have := norm_pos_iff.2 ha
    positivity
  rw [christoffel, hi.inverse_apply_eq]
  ext w
  rw [christoffelLower_eq, fderiv_roundForm, fderiv_roundForm, fderiv_roundForm, roundForm_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- The derivative of the Christoffel symbols of the metric `roundForm`. -/
theorem fderiv_christoffel_roundForm (y u v w : E2) :
    fderiv ℝ (fun z => christoffel roundForm z v w) y u =
      (4 * ⟪y, u⟫ / roundDenom y ^ 2) • (⟪y, v⟫ • w + ⟪y, w⟫ • v - ⟪v, w⟫ • y) -
        (2 / roundDenom y) • (⟪u, v⟫ • w + ⟪u, w⟫ • v - ⟪v, w⟫ • u) := by
  have hN := roundDenom_pos y
  have h : HasDerivAt (fun x : ℝ => -(2 / x)) (2 / roundDenom y ^ 2) (roundDenom y) := by
    refine ((hasDerivAt_const (roundDenom y) (2 : ℝ)).div (hasDerivAt_id (roundDenom y))
      hN.ne').neg.congr_deriv ?_
    simp
    ring
  have hd (a : E2) : HasFDerivAt (fun z => ⟪z, a⟫) (innerSL ℝ a) y :=
    (innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun z => real_inner_comm _ _)
  have h1 : HasFDerivAt (fun z => christoffel roundForm z v w) _ y :=
    ((h.comp_hasFDerivAt y (hasFDerivAt_roundDenom y)).smul ((((hd v).smul_const w).add
      ((hd w).smul_const v)).sub ((hasFDerivAt_id y).const_smul ⟪v, w⟫))).congr_of_eventuallyEq
      (.of_forall fun z => christoffel_roundForm z v w)
  rw [h1.fderiv]
  ext i
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The curvature tensor of the metric `roundForm`. -/
theorem curvature_roundForm (y u v w : E2) : curvature roundForm y u v w =
    roundForm y v w • u - roundForm y u w • v := by
  have hN := roundDenom_pos y
  rw [curvature, fderiv_christoffel_roundForm, fderiv_christoffel_roundForm, christoffel_roundForm,
    christoffel_roundForm, christoffel_roundForm, christoffel_roundForm, roundForm_apply,
    roundForm_apply]
  ext i
  fin_cases i
  all_goals
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    field_simp
    unfold roundDenom
    ring

/-- The round sphere has sectional curvature one. -/
theorem sectionalCurvature_roundForm (y : E2) {u v : E2} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature roundForm y u v = 1 := by
  have hN := roundDenom_pos y
  have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := fun h => by
    rw [LinearIndependent.pair_iff] at huv
    have h0 := huv (v 0) (-u 0) (by ext i; fin_cases i <;> simp <;> linarith)
    have h1 := huv (v 1) (-u 1) (by ext i; fin_cases i <;> simp <;> linarith)
    have hv : v = 0 := by ext i; fin_cases i; exacts [h0.1, h1.1]
    simpa using huv 0 1 (by simp [hv])
  have hG : roundForm y u u * roundForm y v v - roundForm y u v ^ 2 =
      (2 / roundDenom y) ^ 4 * (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    simp only [roundForm_apply]
    ring
  have hs : roundForm y v u = roundForm y u v := by
    simp only [roundForm_apply]
    ring
  rw [sectionalCurvature, div_eq_one_iff_eq (by rw [hG]; positivity), curvature_roundForm]
  simp [hs]
  ring

end Riemannian
