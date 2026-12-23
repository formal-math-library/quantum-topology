/-
Four-space with polar charts outside a ball.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.Supplements.Cobordisms.CoordinateBifold

/-!
# Four-space with a cylindrical end

The points of four-space other than the origin are the products `exp t • p` with points `p` of the
unit sphere.  With the charts of the sphere these make polar charts of four-space, and the metric
`|dx|² / |x|²` is the product of the line with the round sphere.

## Main definitions

* `Supplements.polarPoint`: polar coordinates.
* `Supplements.polarCharts`: the chart of four-space and two polar charts far out.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
  InstantonWeb.CylinderModel

noncomputable section

namespace Supplements

/-- Time and place as coordinates of four-space. -/
def splitDiffeomorph : Coord 4 ≃ₘ^∞⟮𝓘(ℝ, Coord 4), lineModel⟯ (ℝ × Coord 3) where
  toEquiv := splitTime.toEquiv
  contMDiff_toFun := ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
    (E := fun _ : Fin 4 => ℝ)).contMDiff).prodMk spaceProj.contDiff.contMDiff
  contMDiff_invFun := ContMDiff.comp (I' := 𝓘(ℝ, ℝ × Coord 3))
    (f := fun p : ℝ × Coord 3 => (p.1, p.2)) (g := fun p : ℝ × Coord 3 => joinTime p.1 p.2)
    contDiff_joinTime.contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)

/-- The point of four-space at the distance `exp t` from the origin in the direction of the point
`p` of the sphere. -/
def polarPoint (q : ℝ × Sphere3) : Coord 4 := Real.exp q.1 • (q.2 : Coord 4)

/-- The distance of a polar point from the origin. -/
theorem norm_polarPoint (q : ℝ × Sphere3) : ‖polarPoint q‖ = Real.exp q.1 := by
  rw [polarPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]

/-- Polar coordinates are injective. -/
theorem injective_polarPoint : Function.Injective polarPoint := fun q r h => by
  have h1 : q.1 = r.1 := by
    have := congrArg norm h
    rwa [norm_polarPoint, norm_polarPoint, Real.exp_eq_exp] at this
  refine Prod.ext h1 (Subtype.ext (smul_right_injective _ (Real.exp_pos q.1).ne' ?_))
  exact h.trans (by rw [polarPoint, h1])

/-- Every point but the origin has polar coordinates. -/
theorem exists_polarPoint {y : Coord 4} (hy : y ≠ 0) :
    ∃ p : Sphere3, polarPoint (Real.log ‖y‖, p) = y := by
  have h0 := norm_pos_iff.2 hy
  refine ⟨⟨‖y‖⁻¹ • y, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · rw [polarPoint, Real.exp_log h0, smul_inv_smul₀ h0.ne']

/-- The Gram matrix of a point of the sphere and its coordinate vectors. -/
theorem orientationMatrix_mul_transpose (b : Bool) (x : Coord 3) :
    orientationMatrix b x * (orientationMatrix b x)ᵀ = blockOne (roundGram x) := by
  have h0 (μ : Fin 3) : ∑ k, (signedPoint (standardSigns b) x : Four) k *
      (((standardSigns b k : ℤ) : ℝ) * slope x k μ) = 0 := by
    have e (k : Fin 4) : (signedPoint (standardSigns b) x : Four) k *
        (((standardSigns b k : ℤ) : ℝ) * slope x k μ) =
          ![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k / (‖x‖ ^ 2 + 1) * slope x k μ := by
      rw [signedPoint_apply]
      linear_combination ![2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] k / (‖x‖ ^ 2 + 1) *
        slope x k μ * SphereModel.sign_mul_self (standardSigns b) k
    simp only [e]
    have hx := norm_sq_space x
    have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 1 ≠ 0 := by positivity
    fin_cases μ <;> simp [Fin.sum_univ_four, SphereModel.slope, hx] <;> field_simp <;> ring
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orientationMatrix, Matrix.of_apply]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, blockOne, Matrix.of_apply, Fin.sum_univ_four]
      linarith [sum_sq (signedPoint (standardSigns b) x)]
    | succ μ =>
      simpa only [Fin.cons_zero, Fin.cons_succ, fderiv_signedPoint, blockOne, Matrix.of_apply,
        Pi.zero_apply] using h0 μ
  | succ μ =>
    cases j using Fin.cases with
    | zero =>
      simpa only [Fin.cons_zero, Fin.cons_succ, fderiv_signedPoint, blockOne, Matrix.of_apply,
        mul_comm] using h0 μ
    | succ ν =>
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, chartMatrix, Matrix.of_apply,
        Fin.cons_succ, fderiv_signedPoint, blockOne] using
          congrFun (congrFun (chartMatrix_gram b x) μ) ν

/-- A polar chart of four-space, over a chart of the sphere. -/
def polarChart (b : Bool) (z : Coord 4) : Coord 4 :=
  polarPoint (z 0, signedPoint (standardSigns b) (spaceProj z))

/-- A polar chart is smooth. -/
theorem contDiff_polarChart (b : Bool) : ContDiff ℝ ∞ (polarChart b) :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)).exp.smul
    ((contDiff_signedPoint _).comp spaceProj.contDiff)

/-- The Jacobian of a polar chart. -/
theorem jacobian_polarChart (b : Bool) (z : Coord 4) :
    jacobian (polarChart b) z = Real.exp (z 0) • (orientationMatrix b (spaceProj z))ᵀ := by
  set F : Coord 3 → Coord 4 := fun y => signedPoint (standardSigns b) y with hF
  have h1 : HasFDerivAt F (fderiv ℝ F (spaceProj z)) (spaceProj z) :=
    ((contDiff_signedPoint _).differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Coord 4 => Real.exp (q 0))
      (Real.exp (z 0) • (EuclideanSpace.proj (0 : Fin 4) : Coord 4 →L[ℝ] ℝ)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.exp
  have h3 : HasFDerivAt (polarChart b) _ z := h2.smul (h1.comp z spaceProj.hasFDerivAt)
  ext ν μ
  rw [jacobian, Matrix.of_apply, h3.fderiv]
  cases μ using Fin.cases with
  | zero =>
    have h4 : spaceProj (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
      coord_ext fun l => by simp [spaceProj_apply]
    simp [h4, orientationMatrix, hF]
  | succ m =>
    have h4 : spaceProj (EuclideanSpace.single m.succ (1 : ℝ)) = EuclideanSpace.single m 1 :=
      coord_ext fun l => by simp [spaceProj_apply, Fin.succ_inj]
    simp [h4, orientationMatrix, hF]

/-- The coordinate vectors of a polar chart: the round cylinder, scaled by the distance from the
origin. -/
theorem jacobian_polarChart_gram (b : Bool) (z : Coord 4) :
    (jacobian (polarChart b) z)ᵀ * jacobian (polarChart b) z =
      Real.exp (z 0) ^ 2 • blockOne (roundGram (spaceProj z)) := by
  rw [jacobian_polarChart, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_two, orientationMatrix_mul_transpose]

/-- The chart of four-space and the two polar charts. -/
def polarCharts : Option Bool → Coord 4 → Coord 4
  | none => id
  | some b => polarChart b

/-- Their domains: all of space, and the times after `1`. -/
def polarDomains : Option Bool → Set (Coord 4)
  | none => univ
  | some _ => {z | z 0 ∈ Ioi 1 ∧ spaceProj z ∈ univ}

/-- They are positive coordinates of four-space, and of each space in bijection with it. -/
theorem isCoordinateSystem_polar {W : Type*} {π : Coord 4 → W} (hπ : Function.Bijective π) :
    IsCoordinateSystem π univ polarDomains polarCharts where
  isOpen
    | none => isOpen_univ
    | some _ => (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)).inter isOpen_univ
  contDiffOn
    | none => contDiffOn_id
    | some b => (contDiff_polarChart b).contDiffOn
  mapsTo _ _ _ := mem_univ _
  injOn
    | none => hπ.1.injOn
    | some b => fun x _ y _ h => by
      have h1 := injective_polarPoint (hπ.1 h)
      have h2 : x 0 = y 0 := congrArg Prod.fst h1
      have h3 := congrArg (fun p : ℝ × Sphere3 => coords (standardSigns b) p.2) h1
      rw [coords_signedPoint, coords_signedPoint] at h3
      exact splitTime.injective (Prod.ext h2 h3)
  det_pos
    | none => fun x _ => by simp [polarCharts, GaugeAnalysis.jacobian_id]
    | some b => fun x _ => by
      rw [polarCharts, jacobian_polarChart, Matrix.det_smul, Matrix.det_transpose]
      exact mul_pos (pow_pos (Real.exp_pos _) _) (det_orientationMatrix_pos b _)
  exists_eq p := let ⟨x, hx⟩ := hπ.2 p; ⟨none, x, mem_univ _, hx⟩

end Supplements

end
