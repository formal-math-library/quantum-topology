/-
Potentials depending on the angle from a straight knot.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles in the angle from the knot

With `r² = (x¹)² + (x²)²` and `R² = r² + y²` the angle `σ = log (y + R) - log r` is harmonic with
`|dσ|² = r⁻²`, so `log r · v + q(σ)` has Laplacian `r⁻² q''(σ)`.

## Main definitions

* `KapustinWitten.knotAngle`: `σ`.
* `KapustinWitten.profilePotential`: `log r · v + q(σ)`.

## Main results

* `KapustinWitten.fderiv_profilePotential`: the first derivatives.
* `KapustinWitten.laplace_profilePotential`: the Laplacian.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace KapustinWitten

/-- The angle from the knot. -/
def knotAngle (z : Coord) : ℝ :=
  Real.log (z 3 + axisDist z) - Real.log (z 1 ^ 2 + z 2 ^ 2) / 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The potential `log r · v + q(σ)`. -/
def profilePotential (v : E) (q : ℝ → E) (z : Coord) : E :=
  (Real.log (z 1 ^ 2 + z 2 ^ 2) / 2) • v + q (knotAngle z)

/-- The derivatives of `log r`. -/
def logRadiusDeriv (z : Coord) : Fin 4 → ℝ :=
  ![0, z 1 / (z 1 ^ 2 + z 2 ^ 2), z 2 / (z 1 ^ 2 + z 2 ^ 2), 0]

/-- The derivatives of the angle. -/
def knotAngleDeriv (z : Coord) : Fin 4 → ℝ :=
  ![0, z 1 / (axisDist z * (z 3 + axisDist z)) - z 1 / (z 1 ^ 2 + z 2 ^ 2),
    z 2 / (axisDist z * (z 3 + axisDist z)) - z 2 / (z 1 ^ 2 + z 2 ^ 2), (axisDist z)⁻¹]

/-- Above the boundary the distance to the knot is positive. -/
theorem axisDist_pos {z : Coord} (hz : 0 < z 3) : 0 < axisDist z :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the distance to the knot. -/
theorem axisDist_sq (z : Coord) : axisDist z ^ 2 = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Off the knot's plane the angle is positive. -/
theorem knotAngle_pos {z : Coord} (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    0 < knotAngle z := by
  have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  have h : Real.sqrt (z 1 ^ 2 + z 2 ^ 2) < z 3 + axisDist z :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 3)])).trans_lt (lt_add_of_pos_left _ hz)
  rw [knotAngle, ← Real.log_sqrt hs.le, sub_pos]
  exact Real.log_lt_log (Real.sqrt_pos.2 hs) h

/-- The coordinates along a coordinate line. -/
theorem hasDerivAt_coordLine (z : Coord) (μ κ : Fin 4) :
    HasDerivAt (fun s : ℝ => (z + s • (Pi.single μ 1 : Coord)) κ)
      ((Pi.single μ 1 : Coord) κ) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single μ 1 : Coord) κ)).const_add (z κ)

/-- A function differentiable at a point has there the partial derivative along the line. -/
theorem hasDerivAt_comp_coordLine {f : Coord → E} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (μ : Fin 4) :
    HasDerivAt (fun s : ℝ => f (z + s • (Pi.single μ 1 : Coord)))
      (fderiv ℝ f z (Pi.single μ 1)) 0 := by
  have hl := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord) |>.const_add z
  have hz0 : z + (0 : ℝ) • (Pi.single μ 1 : Coord) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • (Pi.single μ 1 : Coord)) :=
    hz0.symm ▸ hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hl).congr_deriv (congrArg _ (one_smul ℝ _))

/-- In a coordinate direction the derivative is the derivative along the line. -/
theorem fderiv_eq_of_hasDerivAt_coordLine {f : Coord → E} {z : Coord} (hf : DifferentiableAt ℝ f z)
    {μ : Fin 4} {f' : E} (h : HasDerivAt (fun s : ℝ => f (z + s • (Pi.single μ 1 : Coord))) f' 0) :
    fderiv ℝ f z (Pi.single μ 1) = f' :=
  (hasDerivAt_comp_coordLine hf μ).unique h

variable {z : Coord}

/-- The derivatives along a coordinate line of `log r`, `R` and the angle. -/
theorem hasDerivAt_angle_line (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun s : ℝ => Real.log ((z + s • (Pi.single μ 1 : Coord)) 1 ^ 2 +
        (z + s • (Pi.single μ 1 : Coord)) 2 ^ 2) / 2) (logRadiusDeriv z μ) 0 ∧
      HasDerivAt (fun s : ℝ => axisDist (z + s • (Pi.single μ 1 : Coord)))
        ((![0, z 1, z 2, z 3] : Fin 4 → ℝ) μ / axisDist z) 0 ∧
      HasDerivAt (fun s : ℝ => knotAngle (z + s • (Pi.single μ 1 : Coord)))
        (knotAngleDeriv z μ) 0 := by
  have hR := axisDist_pos hz
  have hc := hasDerivAt_coordLine z μ
  have hl : HasDerivAt (fun s : ℝ => Real.log ((z + s • (Pi.single μ 1 : Coord)) 1 ^ 2 +
      (z + s • (Pi.single μ 1 : Coord)) 2 ^ 2) / 2) (logRadiusDeriv z μ) 0 := by
    refine (((((hc 1).fun_pow 2).add ((hc 2).fun_pow 2)).log (by simpa using hr)).div_const 2
      ).congr_deriv ?_
    fin_cases μ <;> simp [logRadiusDeriv] <;> field_simp
  have hd : HasDerivAt (fun s : ℝ => axisDist (z + s • (Pi.single μ 1 : Coord)))
      ((![0, z 1, z 2, z 3] : Fin 4 → ℝ) μ / axisDist z) 0 := by
    refine (((((hc 1).fun_pow 2).add ((hc 2).fun_pow 2)).add ((hc 3).fun_pow 2)).sqrt
      (by simp; positivity)).congr_deriv ?_
    fin_cases μ <;> simp [axisDist] <;> field_simp
  refine ⟨hl, hd, ?_⟩
  refine ((((hc 3).add hd).log (by simp; positivity)).sub hl).congr_deriv ?_
  fin_cases μ <;> simp [knotAngleDeriv, logRadiusDeriv] <;> field_simp <;> ring

/-- The potential is differentiable. -/
theorem differentiableAt_profilePotential {v : E} {q : ℝ → E}
    (hq : DifferentiableAt ℝ q (knotAngle z))
    (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (profilePotential v q) z := by
  have hR : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := by positivity
  have hl : DifferentiableAt ℝ (fun w : Coord => Real.log (w 1 ^ 2 + w 2 ^ 2) / 2) z := by
    fun_prop (disch := exact hr)
  have hd : DifferentiableAt ℝ (fun w : Coord => Real.log (w 3 + axisDist w)) z := by
    have h1 : DifferentiableAt ℝ axisDist z := by
      unfold axisDist
      exact DifferentiableAt.sqrt (by fun_prop) hR
    exact ((differentiableAt_apply 3 z).add h1).log (ne_of_gt (add_pos hz (axisDist_pos hz)))
  exact (hl.smul_const v).add (DifferentiableAt.comp (g := q) z hq (hd.sub hl))

/-- **The first derivatives of a profile.** -/
theorem fderiv_profilePotential {v : E} {q q' : ℝ → E} (hq : ∀ s, 0 < s → HasDerivAt q (q' s) s)
    (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) (μ : Fin 4) :
    fderiv ℝ (profilePotential v q) z (Pi.single μ 1) =
      logRadiusDeriv z μ • v + knotAngleDeriv z μ • q' (knotAngle z) := by
  obtain ⟨hl, -, hσ⟩ := hasDerivAt_angle_line hz hr μ
  refine fderiv_eq_of_hasDerivAt_coordLine
    (differentiableAt_profilePotential (hq _ (knotAngle_pos hz hr)).differentiableAt hz hr)
    ((hl.smul_const v).add ?_)
  have hz0 : z + (0 : ℝ) • (Pi.single μ 1 : Coord) = z := by simp
  exact HasDerivAt.scomp (0 : ℝ) (by rw [hz0]; exact hq _ (knotAngle_pos hz hr)) hσ

/-- The points above the boundary off the knot's plane form an open set. -/
theorem isOpen_offPlane : IsOpen {z : Coord | 0 < z 3 ∧ z 1 ^ 2 + z 2 ^ 2 ≠ 0} :=
  (isOpen_lt continuous_const (continuous_apply 3)).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

/-- **The Laplacian of a profile.** -/
theorem laplace_profilePotential {v : E} {q q' q'' : ℝ → E}
    (hq : ∀ s, 0 < s → HasDerivAt q (q' s) s) (hq' : ∀ s, 0 < s → HasDerivAt q' (q'' s) s)
    (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    fderiv ℝ (fun w => fderiv ℝ (profilePotential v q) w (Pi.single 1 1)) z (Pi.single 1 1) +
        fderiv ℝ (fun w => fderiv ℝ (profilePotential v q) w (Pi.single 2 1)) z (Pi.single 2 1) +
        fderiv ℝ (fun w => fderiv ℝ (profilePotential v q) w (Pi.single 3 1)) z (Pi.single 3 1) =
      (z 1 ^ 2 + z 2 ^ 2)⁻¹ • q'' (knotAngle z) := by
  have hR := axisDist_pos hz
  have hsq := axisDist_sq z
  have hnhds : {w : Coord | 0 < w 3 ∧ w 1 ^ 2 + w 2 ^ 2 ≠ 0} ∈ 𝓝 z :=
    isOpen_offPlane.mem_nhds ⟨hz, hr⟩
  have hev : ∀ ν, (fun w => fderiv ℝ (profilePotential v q) w (Pi.single ν 1)) =ᶠ[𝓝 z]
      fun w => logRadiusDeriv w ν • v + knotAngleDeriv w ν • q' (knotAngle w) := fun ν =>
    eventually_of_mem hnhds fun w hw => fderiv_profilePotential hq hw.1 hw.2 ν
  have hdiff : ∀ ν, DifferentiableAt ℝ
      (fun w => logRadiusDeriv w ν • v + knotAngleDeriv w ν • q' (knotAngle w)) z := fun ν => by
    have h1 : DifferentiableAt ℝ axisDist z := by
      unfold axisDist
      exact DifferentiableAt.sqrt (by fun_prop) (by positivity)
    have h2 : DifferentiableAt ℝ knotAngle z := by
      unfold knotAngle
      exact (((differentiableAt_apply 3 z).add h1).log (ne_of_gt (add_pos hz hR))).sub
        (by fun_prop (disch := exact hr))
    have h3 : DifferentiableAt ℝ (fun w => q' (knotAngle w)) z :=
      DifferentiableAt.comp (g := q') z (hq' _ (knotAngle_pos hz hr)).differentiableAt h2
    refine DifferentiableAt.add (DifferentiableAt.smul_const ?_ v) (DifferentiableAt.smul ?_ h3)
    · fin_cases ν <;> simp [logRadiusDeriv] <;>
        fun_prop (disch := first | assumption | positivity)
    · fin_cases ν <;> simp [knotAngleDeriv] <;>
        fun_prop (disch := first | assumption | positivity)
  have hz0 : ∀ ν, z + (0 : ℝ) • (Pi.single ν 1 : Coord) = z := fun ν => by simp
  have hσq : ∀ ν, HasDerivAt (fun s : ℝ => q' (knotAngle (z + s • (Pi.single ν 1 : Coord))))
      (knotAngleDeriv z ν • q'' (knotAngle z)) 0 := fun ν =>
    HasDerivAt.scomp (0 : ℝ) (by rw [hz0]; exact hq' _ (knotAngle_pos hz hr))
      (hasDerivAt_angle_line hz hr ν).2.2
  -- the pure second derivatives
  have key : ∀ ν dL dS, HasDerivAt (fun s : ℝ => logRadiusDeriv (z + s • Pi.single ν 1) ν) dL 0 →
      HasDerivAt (fun s : ℝ => knotAngleDeriv (z + s • Pi.single ν 1) ν) dS 0 →
      fderiv ℝ (fun w => fderiv ℝ (profilePotential v q) w (Pi.single ν 1)) z (Pi.single ν 1) =
        dL • v + (dS • q' (knotAngle z) + (knotAngleDeriv z ν ^ 2) • q'' (knotAngle z)) := by
    intro ν dL dS hL hS
    rw [(hev ν).fderiv_eq]
    refine fderiv_eq_of_hasDerivAt_coordLine (hdiff ν) ((hL.smul_const v).add
      ((hS.smul (hσq ν)).congr_deriv ?_))
    simp only [zero_smul, add_zero]
    rw [smul_smul, ← sq, add_comm]
  have hd := fun μ => (hasDerivAt_angle_line hz hr μ).2.1
  have hn : ∀ μ : Fin 4, (z + (0 : ℝ) • (Pi.single μ 1 : Coord)) 1 ^ 2 +
      (z + (0 : ℝ) • (Pi.single μ 1 : Coord)) 2 ^ 2 ≠ 0 := fun μ => by simpa using hr
  have hm : ∀ μ : Fin 4, axisDist (z + (0 : ℝ) • (Pi.single μ 1 : Coord)) *
      ((z + (0 : ℝ) • (Pi.single μ 1 : Coord)) 3 +
        axisDist (z + (0 : ℝ) • (Pi.single μ 1 : Coord))) ≠ 0 := fun μ => by
    rw [hz0]; positivity
  have hc := hasDerivAt_coordLine z
  have hS : ∀ μ κ, HasDerivAt (fun s : ℝ =>
      (z + s • (Pi.single μ 1 : Coord)) κ / (axisDist (z + s • (Pi.single μ 1 : Coord)) *
          ((z + s • (Pi.single μ 1 : Coord)) 3 + axisDist (z + s • (Pi.single μ 1 : Coord)))) -
        (z + s • (Pi.single μ 1 : Coord)) κ / ((z + s • (Pi.single μ 1 : Coord)) 1 ^ 2 +
          (z + s • (Pi.single μ 1 : Coord)) 2 ^ 2)) _ 0 := fun μ κ =>
    ((hc μ κ).div ((hd μ).mul ((hc μ 3).add (hd μ))) (hm μ)).sub
      ((hc μ κ).div (((hc μ 1).fun_pow 2).add ((hc μ 2).fun_pow 2)) (hn μ))
  have hL : ∀ μ κ, HasDerivAt (fun s : ℝ => (z + s • (Pi.single μ 1 : Coord)) κ /
      ((z + s • (Pi.single μ 1 : Coord)) 1 ^ 2 + (z + s • (Pi.single μ 1 : Coord)) 2 ^ 2)) _ 0 :=
    fun μ κ => (hc μ κ).div (((hc μ 1).fun_pow 2).add ((hc μ 2).fun_pow 2)) (hn μ)
  rw [key 1 _ _ (by simpa [logRadiusDeriv] using hL 1 1) (by simpa [knotAngleDeriv] using hS 1 1),
    key 2 _ _ (by simpa [logRadiusDeriv] using hL 2 2) (by simpa [knotAngleDeriv] using hS 2 2),
    key 3 _ _ (by simpa [logRadiusDeriv] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
      (by simpa [knotAngleDeriv] using (hd 3).fun_inv (by rw [hz0]; exact hR.ne'))]
  match_scalars
  · simp
    field_simp
    ring
  · simp
    field_simp
    grind
  · simp [knotAngleDeriv]
    field_simp
    grind

end KapustinWitten

end
