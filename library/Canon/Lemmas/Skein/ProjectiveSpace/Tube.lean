/-
The tube around the circle `w = 0` of real projective three-space: a cover of the open solid
torus by `ℝ³`.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Point
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Knot.StandardCurves

/-!
# The tube around the circle `w = 0`

Write a point of `ℝ⁴` as `(z, w)`.  The open solid torus `|w| < |z|` of real projective
three-space is covered by `ℝ³`:

`tube (x, y, z) = [(1 + a) e^{iπx}, (y + i z) e^{iπx}]`, with `a = √(1 + y² + z²)`.

The first axis covers the circle `w = 0`, the fibres are the cosets of the integer multiples of
the first basis vector, and the map preserves orientation.  So framed links of the open solid
torus can be given by bands of `ℝ³` modulo this lattice (`Skein.IsLatticeCover`), and moved
there.  The radial coordinate is chosen so that the level `-e^{-τ}` of the torus chart is the
cylinder of radius `e^τ` about the first axis.

## Main definitions and results

* `Skein.RP3.preservesAt_point_comp`: a map `p ↦ [g p]` of `ℝ³` into projective space preserves
  orientation where `g` followed by its three partial derivatives has positive determinant.
* `Skein.RP3.tube`, `Skein.RP3.isLatticeCover_tube`, `Skein.RP3.preserves_tube`: the tube.
* `Skein.RP3.openSolidA`: the open solid torus `|w| < |z|`; `Skein.RP3.point_mem_openSolidA`.
* `Skein.RP3.tubeA`, `Skein.RP3.isLatticeCover_tubeA`, `Skein.RP3.preserves_tubeA`: the tube as
  a cover of the open solid torus with the restricted orientation.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3


/-! ### Orientation of maps into projective space -/

/-- The determinant of a vector `ρ v` followed by three vectors `aⱼ v + ρ wⱼ` is `ρ⁴` times the
determinant of `v` followed by the `wⱼ`. -/
theorem det_cons_smul_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Module.Basis (Fin 4) ℝ V) (ρ : ℝ) (a : Fin 3 → ℝ) (v : V) (w : Fin 3 → V) :
    e.det (Fin.cons (ρ • v) fun j => a j • v + ρ • w j) = ρ ^ 4 * e.det (Fin.cons v w) := by
  set P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l =>
    Fin.cases (Fin.cases ρ (fun _ => 0) k)
      (fun j => Fin.cases (a j) (fun k' => if k' = j then ρ else 0) k) l
    with hP
  have hmul : e.toMatrix (Fin.cons (ρ • v) fun j => a j • v + ρ • w j) =
      e.toMatrix (Fin.cons v w) * P := by
    ext i l
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) l
    · simp [hP, Module.Basis.toMatrix_apply, mul_comm]
    · simp [hP, Module.Basis.toMatrix_apply, mul_comm]
  have hdet : P.det = ρ ^ 4 := by
    have htri : P.IsUpperTriangular := by
      intro k l hlk
      revert hlk
      refine Fin.cases ?_ (fun k' => ?_) k
      · intro h
        exact absurd h (by simp)
      · refine Fin.cases ?_ (fun j => ?_) l
        · intro _
          simp [hP]
        · intro h
          have hne : k' ≠ j := by
            rintro rfl
            exact lt_irrefl _ h
          simp [hP, hne]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
    simp [hP]
    ring
  rw [Module.Basis.det_apply, Module.Basis.det_apply, hmul, Matrix.det_mul, hdet, mul_comm]

/-- A smooth map `g` of `ℝ³` into the nonzero vectors of `ℝ⁴` gives the map `p ↦ [g p]` into
projective space, which preserves orientation at the points where the vector `g p` followed by
the three partial derivatives of `g` has positive determinant. -/
theorem preservesAt_point_comp {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    (hg : ContDiff ℝ ∞ g) (h0 : ∀ p, g p ≠ 0) (p : EuclideanSpace ℝ (Fin 3))
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (g p) fun j : Fin 3 => fderiv ℝ g p (EuclideanSpace.single j (1 : ℝ)))) :
    (Manifold.Orientation.euclidean 3).PreservesAt Manifold3.projectiveOrientation
      (fun q => point (g q)) p := by
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ fun q => unitize (g q) :=
    contMDiff_unitize_comp hg.contMDiff h0
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) (fun q => unitize (g q)) p :=
    (hf p).mdifferentiableAt (by simp)
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (fun q => unitize (g q)) p := by
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hfd]
    have hfun : (fun y => ((unitize (g y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) = fun y => ‖g y‖⁻¹ • g y :=
      funext fun y => coe_unitize (h0 y)
    have hgd : DifferentiableAt ℝ g p := hg.differentiable (by simp) p
    have hρ : DifferentiableAt ℝ (fun y => ‖g y‖⁻¹) p :=
      (hgd.norm ℝ (h0 p)).inv (norm_ne_zero_iff.2 (h0 p))
    have hder : ∀ v, fderiv ℝ (fun y => ‖g y‖⁻¹ • g y) p v =
        fderiv ℝ (fun y => ‖g y‖⁻¹) p v • g p + ‖g p‖⁻¹ • fderiv ℝ g p v := by
      intro v
      rw [fderiv_fun_smul hρ hgd]
      simp [add_comm]
    rw [hfun, coe_unitize (h0 p)]
    simp only [hder]
    rw [det_cons_smul_add]
    exact mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 (h0 p))) 4) hdet
  exact (Manifold3.preserves_projectiveCover _).comp h1
    ((Manifold3.contMDiff_projectiveCover _).mdifferentiableAt (by simp)) hfd


/-! ### The tube -/

/-- The distance `√(1 + y² + z²)` of the tube coordinates. -/
def tubeRad (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(1 + p 1 ^ 2 + p 2 ^ 2)

/-- The distance is positive. -/
theorem tubeRad_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < tubeRad p :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the distance. -/
theorem tubeRad_sq (p : EuclideanSpace ℝ (Fin 3)) : tubeRad p ^ 2 = 1 + p 1 ^ 2 + p 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The distance is smooth. -/
theorem contDiff_tubeRad : ContDiff ℝ ∞ tubeRad := by
  unfold tubeRad
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 1 + p 1 ^ 2 + p 2 ^ 2 := by fun_prop
  exact h.sqrt fun p => by positivity

/-- The vector `((1 + a) e^{iπx}, (y + i z) e^{iπx})` of `ℝ⁴ = ℂ²`, with `a = √(1 + y² + z²)`. -/
def tubeVec (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(1 + tubeRad p) * Real.cos (Real.pi * p 0), (1 + tubeRad p) * Real.sin (Real.pi * p 0),
    p 1 * Real.cos (Real.pi * p 0) - p 2 * Real.sin (Real.pi * p 0),
    p 1 * Real.sin (Real.pi * p 0) + p 2 * Real.cos (Real.pi * p 0)]

/-- The vector of the tube is smooth. -/
theorem contDiff_tubeVec : ContDiff ℝ ∞ tubeVec := by
  rw [contDiff_euclidean]
  intro i
  have h := contDiff_tubeRad
  fin_cases i <;> simp [tubeVec] <;> fun_prop

/-- The vector of the tube does not vanish. -/
theorem tubeVec_ne_zero (p : EuclideanSpace ℝ (Fin 3)) : tubeVec p ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  simp [tubeVec] at h0 h1
  have hp : 1 + tubeRad p ≠ 0 := by linarith [tubeRad_pos p]
  have := Real.cos_sq_add_sin_sq (Real.pi * p 0)
  rcases h0 with h0 | h0
  · exact hp h0
  rcases h1 with h1 | h1
  · exact hp h1
  · rw [h0, h1] at this
    norm_num at this

/-- The derivative of `s ↦ cos (π (x + s))` at `0`. -/
theorem hasDerivAt_cos_pi_add (x : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (Real.pi * (x + s)))
      (-(Real.pi * Real.sin (Real.pi * x))) 0 := by
  have hin : HasDerivAt (fun s : ℝ => Real.pi * (x + s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).const_mul Real.pi
  have h := hin.cos
  simp only [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The derivative of `s ↦ sin (π (x + s))` at `0`. -/
theorem hasDerivAt_sin_pi_add (x : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (Real.pi * (x + s)))
      (Real.pi * Real.cos (Real.pi * x)) 0 := by
  have hin : HasDerivAt (fun s : ℝ => Real.pi * (x + s)) Real.pi 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add x).const_mul Real.pi
  have h := hin.sin
  simp only [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The derivative of `s ↦ √(1 + (y + s)² + z²)` at `0`. -/
theorem hasDerivAt_sqrt_add_sq_left (y z : ℝ) :
    HasDerivAt (fun s : ℝ => √(1 + (y + s) ^ 2 + z ^ 2)) (y / √(1 + y ^ 2 + z ^ 2)) 0 := by
  have hin : HasDerivAt (fun s : ℝ => 1 + (y + s) ^ 2 + z ^ 2) (2 * y) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add 1).add_const (z ^ 2)
    simp only [id_eq, add_zero] at h
    exact h.congr_deriv (by ring)
  have h := hin.sqrt (by positivity)
  simp only [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The derivative of `s ↦ √(1 + y² + (z + s)²)` at `0`. -/
theorem hasDerivAt_sqrt_add_sq_right (y z : ℝ) :
    HasDerivAt (fun s : ℝ => √(1 + y ^ 2 + (z + s) ^ 2)) (z / √(1 + y ^ 2 + z ^ 2)) 0 := by
  have hin : HasDerivAt (fun s : ℝ => 1 + y ^ 2 + (z + s) ^ 2) (2 * z) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add z).pow 2).const_add (1 + y ^ 2)
    simp only [id_eq, add_zero] at h
    exact h.congr_deriv (by ring)
  have h := hin.sqrt (by positivity)
  simp only [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The derivative of the vector of the tube along the first axis. -/
theorem hasDerivAt_tubeVec_zero (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => tubeVec (p + t • EuclideanSpace.single 0 1))
      !₂[-(Real.pi * ((1 + tubeRad p) * Real.sin (Real.pi * p 0))),
        Real.pi * ((1 + tubeRad p) * Real.cos (Real.pi * p 0)),
        -(Real.pi * (p 1 * Real.sin (Real.pi * p 0) + p 2 * Real.cos (Real.pi * p 0))),
        Real.pi * (p 1 * Real.cos (Real.pi * p 0) - p 2 * Real.sin (Real.pi * p 0))] 0 := by
  have hC := hasDerivAt_cos_pi_add (p 0)
  have hS := hasDerivAt_sin_pi_add (p 0)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i <;> simp [tubeVec, tubeRad]
  · exact (hC.const_mul _).congr_deriv (by ring)
  · exact (hS.const_mul _).congr_deriv (by ring)
  · exact ((hC.const_mul _).sub (hS.const_mul _)).congr_deriv (by ring)
  · exact ((hS.const_mul _).add (hC.const_mul _)).congr_deriv (by ring)

/-- The derivative of the vector of the tube along the second axis. -/
theorem hasDerivAt_tubeVec_one (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => tubeVec (p + t • EuclideanSpace.single 1 1))
      !₂[p 1 / tubeRad p * Real.cos (Real.pi * p 0), p 1 / tubeRad p * Real.sin (Real.pi * p 0),
        Real.cos (Real.pi * p 0), Real.sin (Real.pi * p 0)] 0 := by
  have hA := hasDerivAt_sqrt_add_sq_left (p 1) (p 2)
  have hid : HasDerivAt (fun s : ℝ => p 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i <;> simp [tubeVec, tubeRad]
  · exact (hA.const_add 1).mul_const _
  · exact (hA.const_add 1).mul_const _
  · exact (hid.mul_const _).congr_deriv (by ring)
  · exact (hid.mul_const _).congr_deriv (by ring)

/-- The derivative of the vector of the tube along the third axis. -/
theorem hasDerivAt_tubeVec_two (p : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t : ℝ => tubeVec (p + t • EuclideanSpace.single 2 1))
      !₂[p 2 / tubeRad p * Real.cos (Real.pi * p 0), p 2 / tubeRad p * Real.sin (Real.pi * p 0),
        -Real.sin (Real.pi * p 0), Real.cos (Real.pi * p 0)] 0 := by
  have hA := hasDerivAt_sqrt_add_sq_right (p 1) (p 2)
  have hid : HasDerivAt (fun s : ℝ => p 2 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 2)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i <;> simp [tubeVec, tubeRad]
  · exact (hA.const_add 1).mul_const _
  · exact (hA.const_add 1).mul_const _
  · exact ((hid.mul_const _).const_sub _).congr_deriv (by ring)
  · exact (hid.mul_const _).congr_deriv (by ring)

/-- The derivative of a differentiable map along a vector is the derivative along the line. -/
theorem fderiv_eq_of_hasDerivAt_line {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    {p v : EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 4)} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun t : ℝ => f (p + t • v)) d 0) : fderiv ℝ f p v = d := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h2.unique h

/-- The determinant of the vector of the tube followed by its three partial derivatives, as a
polynomial identity. -/
theorem det_tubeMatrix (a b₁ b₂ c s y z ϖ : ℝ) :
    Matrix.det !![a * c, -(ϖ * (a * s)), b₁ * c, b₂ * c;
      a * s, ϖ * (a * c), b₁ * s, b₂ * s;
      y * c - z * s, -(ϖ * (y * s + z * c)), c, -s;
      y * s + z * c, ϖ * (y * c - z * s), s, c] =
      ϖ * a * (a - y * b₁ - z * b₂) * (c ^ 2 + s ^ 2) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The vector of the tube followed by its three partial derivatives has positive
determinant. -/
theorem det_tubeVec_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (tubeVec p) fun j : Fin 3 =>
        fderiv ℝ tubeVec p (EuclideanSpace.single j (1 : ℝ))) := by
  have hd := contDiff_tubeVec.differentiable (by simp) p
  have h0 := fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_tubeVec_zero p)
  have h1 := fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_tubeVec_one p)
  have h2 := fderiv_eq_of_hasDerivAt_line hd (hasDerivAt_tubeVec_two p)
  have hM : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      (Fin.cons (tubeVec p) fun j : Fin 3 => fderiv ℝ tubeVec p (EuclideanSpace.single j (1 : ℝ))) =
      !![(1 + tubeRad p) * Real.cos (Real.pi * p 0),
          -(Real.pi * ((1 + tubeRad p) * Real.sin (Real.pi * p 0))),
          p 1 / tubeRad p * Real.cos (Real.pi * p 0), p 2 / tubeRad p * Real.cos (Real.pi * p 0);
        (1 + tubeRad p) * Real.sin (Real.pi * p 0),
          Real.pi * ((1 + tubeRad p) * Real.cos (Real.pi * p 0)),
          p 1 / tubeRad p * Real.sin (Real.pi * p 0), p 2 / tubeRad p * Real.sin (Real.pi * p 0);
        p 1 * Real.cos (Real.pi * p 0) - p 2 * Real.sin (Real.pi * p 0),
          -(Real.pi * (p 1 * Real.sin (Real.pi * p 0) + p 2 * Real.cos (Real.pi * p 0))),
          Real.cos (Real.pi * p 0), -Real.sin (Real.pi * p 0);
        p 1 * Real.sin (Real.pi * p 0) + p 2 * Real.cos (Real.pi * p 0),
          Real.pi * (p 1 * Real.cos (Real.pi * p 0) - p 2 * Real.sin (Real.pi * p 0)),
          Real.sin (Real.pi * p 0), Real.cos (Real.pi * p 0)] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Fin.cons_zero]
      fin_cases i <;> simp [tubeVec]
    · rw [Fin.cons_succ]
      fin_cases j' <;> fin_cases i <;> simp [h0, h1, h2]
  rw [Module.Basis.det_apply, hM, det_tubeMatrix]
  have ha := tubeRad_pos p
  have hsq := tubeRad_sq p
  have h1 : 1 + tubeRad p - p 1 * (p 1 / tubeRad p) - p 2 * (p 2 / tubeRad p) =
      (1 + tubeRad p) / tubeRad p := by
    field_simp
    linarith
  rw [h1, Real.cos_sq_add_sin_sq]
  have := Real.pi_pos
  positivity

/-- The tube around the circle `w = 0`:
`(x, y, z) ↦ [(1 + a) e^{iπx}, (y + i z) e^{iπx}]`, with `a = √(1 + y² + z²)`. -/
def tube (p : EuclideanSpace ℝ (Fin 3)) : Space :=
  point (tubeVec p)

/-- The tube is smooth. -/
theorem contMDiff_tube : ContMDiff (𝓡 3) (𝓡 3) ∞ tube :=
  contMDiff_point_comp contDiff_tubeVec.contMDiff tubeVec_ne_zero

/-- The tube preserves orientation. -/
theorem preserves_tube : (Manifold.Orientation.euclidean 3).Preserves modelOrientation tube :=
  fun p => preservesAt_point_comp contDiff_tubeVec tubeVec_ne_zero p (det_tubeVec_pos p)

/-- The lattice of the tube: the integer multiples of the first basis vector. -/
abbrev tubeLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))

/-- A translation by `k` along the first axis multiplies the vector of the tube by
`(-1)^k`. -/
theorem tubeVec_add_zsmul (q : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    tubeVec (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
      ((-1 : ℝ) ^ k) • tubeVec q := by
  have h0 : (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 = q 0 + k := by
    simp
  have h1 : (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 1 = q 1 := by
    simp
  have h2 : (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 2 = q 2 := by
    simp
  have hr : tubeRad (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
      tubeRad q := by
    unfold tubeRad
    rw [h1, h2]
  have hc : Real.cos (Real.pi * (q 0 + k)) = (-1) ^ k * Real.cos (Real.pi * q 0) := by
    rw [mul_add, mul_comm Real.pi (k : ℝ)]
    exact Real.cos_add_int_mul_pi _ _
  have hs : Real.sin (Real.pi * (q 0 + k)) = (-1) ^ k * Real.sin (Real.pi * q 0) := by
    rw [mul_add, mul_comm Real.pi (k : ℝ)]
    exact Real.sin_add_int_mul_pi _ _
  ext i
  fin_cases i <;> simp [tubeVec, hr, h0, h1, h2, hc, hs] <;> ring

/-- Two points have the same image under the tube exactly if they differ by an integer multiple
of the first basis vector. -/
theorem tube_eq_tube_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    tube p = tube q ↔ p - q ∈ tubeLattice := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro h
    obtain ⟨c, hc, hcv⟩ := (point_eq_point_iff (tubeVec_ne_zero p) (tubeVec_ne_zero q)).1 h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hcv
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hcv
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hcv
    have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hcv
    simp only [tubeVec, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2 e3
    simp at e0 e1 e2 e3
    have hq := Real.cos_sq_add_sin_sq (Real.pi * q 0)
    have hp := Real.cos_sq_add_sin_sq (Real.pi * p 0)
    have ha := tubeRad_pos p
    have ha' := tubeRad_pos q
    have hsq := tubeRad_sq p
    have hsq' := tubeRad_sq q
    -- the factor is a sign
    have k1 : (1 + tubeRad q) ^ 2 = c ^ 2 * (1 + tubeRad p) ^ 2 := by
      calc (1 + tubeRad q) ^ 2 = ((1 + tubeRad q) * Real.cos (Real.pi * q 0)) ^ 2 +
            ((1 + tubeRad q) * Real.sin (Real.pi * q 0)) ^ 2 := by
            rw [mul_pow, mul_pow, ← mul_add, hq, mul_one]
        _ = (c * ((1 + tubeRad p) * Real.cos (Real.pi * p 0))) ^ 2 +
            (c * ((1 + tubeRad p) * Real.sin (Real.pi * p 0))) ^ 2 := by rw [e0, e1]
        _ = c ^ 2 * (1 + tubeRad p) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, hp, mul_one]
    have k2 : q 1 ^ 2 + q 2 ^ 2 = c ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by
      calc q 1 ^ 2 + q 2 ^ 2 =
            (q 1 * Real.cos (Real.pi * q 0) - q 2 * Real.sin (Real.pi * q 0)) ^ 2 +
            (q 1 * Real.sin (Real.pi * q 0) + q 2 * Real.cos (Real.pi * q 0)) ^ 2 := by
            linear_combination (-(q 1 ^ 2 + q 2 ^ 2)) * hq
        _ = (c * (p 1 * Real.cos (Real.pi * p 0) - p 2 * Real.sin (Real.pi * p 0))) ^ 2 +
            (c * (p 1 * Real.sin (Real.pi * p 0) + p 2 * Real.cos (Real.pi * p 0))) ^ 2 := by
            rw [e2, e3]
        _ = c ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by
            linear_combination (c ^ 2 * (p 1 ^ 2 + p 2 ^ 2)) * hp
    have k3 : (tubeRad q - 1) * (tubeRad q + 1) = c ^ 2 * ((tubeRad p - 1) * (tubeRad p + 1)) := by
      linear_combination hsq' + k2 - c ^ 2 * hsq
    have hc0 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have haa : tubeRad q = tubeRad p := by
      have h : c ^ 2 * ((tubeRad q - 1) * (tubeRad p + 1) * ((tubeRad q + 1) * (tubeRad p + 1))) =
          c ^ 2 * ((tubeRad p - 1) * (tubeRad q + 1) * ((tubeRad q + 1) * (tubeRad p + 1))) := by
        linear_combination (c ^ 2 * (tubeRad p + 1) ^ 2) * k3 -
          (c ^ 2 * ((tubeRad p - 1) * (tubeRad p + 1))) * k1
      have h' := mul_right_cancel₀ (mul_pos (by linarith) (by linarith) :
        0 < (tubeRad q + 1) * (tubeRad p + 1)).ne' (mul_left_cancel₀ hc0 h)
      linarith
    have hcos : Real.cos (Real.pi * q 0) = c * Real.cos (Real.pi * p 0) := by
      rw [haa] at e0
      exact mul_left_cancel₀ (by linarith : (1 + tubeRad p) ≠ 0) (e0.trans (by ring))
    have hsin : Real.sin (Real.pi * q 0) = c * Real.sin (Real.pi * p 0) := by
      rw [haa] at e1
      exact mul_left_cancel₀ (by linarith : (1 + tubeRad p) ≠ 0) (e1.trans (by ring))
    -- the first coordinates differ by an integer
    have hsin0 : Real.sin (Real.pi * q 0 - Real.pi * p 0) = 0 := by
      rw [Real.sin_sub, hcos, hsin]
      ring
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin0
    have hn' : q 0 - p 0 = n := by
      have hpi := Real.pi_pos.ne'
      have : Real.pi * (q 0 - p 0) = Real.pi * n := by linarith
      exact mul_left_cancel₀ hpi this
    -- the other coordinates agree
    rw [hcos, hsin] at e2 e3
    have f2 : (q 1 - p 1) * Real.cos (Real.pi * p 0) -
        (q 2 - p 2) * Real.sin (Real.pi * p 0) = 0 := by
      have : c * ((q 1 - p 1) * Real.cos (Real.pi * p 0) -
          (q 2 - p 2) * Real.sin (Real.pi * p 0)) = 0 := by
        linear_combination e2
      exact (mul_eq_zero.1 this).resolve_left hc
    have f3 : (q 1 - p 1) * Real.sin (Real.pi * p 0) +
        (q 2 - p 2) * Real.cos (Real.pi * p 0) = 0 := by
      have : c * ((q 1 - p 1) * Real.sin (Real.pi * p 0) +
          (q 2 - p 2) * Real.cos (Real.pi * p 0)) = 0 := by
        linear_combination e3
      exact (mul_eq_zero.1 this).resolve_left hc
    have g1 : q 1 = p 1 := by
      have : q 1 - p 1 = 0 := by
        linear_combination Real.cos (Real.pi * p 0) * f2 + Real.sin (Real.pi * p 0) * f3 -
          (q 1 - p 1) * hp
      linarith
    have g2 : q 2 = p 2 := by
      have : q 2 - p 2 = 0 := by
        linear_combination Real.cos (Real.pi * p 0) * f3 - Real.sin (Real.pi * p 0) * f2 -
          (q 2 - p 2) * hp
      linarith
    refine ⟨-n, ?_⟩
    ext i
    fin_cases i
    · simp
      linarith
    · simp [g1]
    · simp [g2]
  · rintro ⟨k, hk⟩
    have hp : p = q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      rw [hk]
      abel
    unfold tube
    rw [hp, tubeVec_add_zsmul]
    exact point_smul (zpow_ne_zero _ (by norm_num)) _

/-- The tube is a cover of its image with fibres the cosets of the lattice. -/
theorem isLatticeCover_tube : IsLatticeCover (𝓡 3) tube tubeLattice := by
  refine ⟨contMDiff_tube, fun p => ?_, fun p => ?_, fun p q => tube_eq_tube_iff⟩
  · obtain ⟨B, hB, -⟩ := preserves_tube p
    intro v w hvw
    exact B.injective (by rw [hB, hB, hvw])
  · exact BoundarylessManifold.isInteriorPoint

/-! ### The open solid torus -/

/-- The open solid torus `|w| < |z|` of projective space, around the circle `w = 0`. -/
def openSolidA : TopologicalSpace.Opens Space :=
  ⟨Manifold3.projectiveCover '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 <
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2},
    Manifold3.isOpenMap_projectiveCover _ (isOpen_lt (by fun_prop) (by fun_prop))⟩

/-- The point of a nonzero vector `(z, w)` lies in the open solid torus exactly if
`|w| < |z|`. -/
theorem point_mem_openSolidA {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0) :
    point v ∈ openSolidA ↔ v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 + v 1 ^ 2 := by
  have hn : 0 < ‖v‖⁻¹ ^ 2 := pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2
  have hu : ∀ i, (unitize v : EuclideanSpace ℝ (Fin 4)) i = ‖v‖⁻¹ * v i := fun i => by
    rw [coe_unitize hv]
    simp
  have key : ((unitize v : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (unitize v : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 <
      (unitize v : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (unitize v : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) ↔
      v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 + v 1 ^ 2 := by
    rw [hu, hu, hu, hu, mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add,
      mul_lt_mul_iff_right₀ hn]
  constructor
  · rintro ⟨x, hx, hxv⟩
    rcases Manifold3.projectiveCover_eq_iff.1 hxv with h | h
    · rw [h] at key
      exact key.1 hx
    · have hx' : x = -unitize v := by rw [h, neg_neg]
      rw [hx'] at hx
      simp only [mem_ofPred_eq, coe_neg_sphere, PiLp.neg_apply, neg_sq] at hx
      exact key.1 hx
  · intro h
    exact ⟨unitize v, key.2 h, rfl⟩

/-- The tube takes its values in the open solid torus. -/
theorem tube_mem_openSolidA (p : EuclideanSpace ℝ (Fin 3)) : tube p ∈ openSolidA := by
  unfold tube
  rw [point_mem_openSolidA (tubeVec_ne_zero p)]
  have ha := tubeRad_pos p
  have hsq := tubeRad_sq p
  have hp := Real.cos_sq_add_sin_sq (Real.pi * p 0)
  simp only [tubeVec]
  simp
  nlinarith [sq_nonneg (tubeRad p)]

/-- The tube, as a map into the open solid torus. -/
def tubeA (p : EuclideanSpace ℝ (Fin 3)) : openSolidA :=
  ⟨tube p, tube_mem_openSolidA p⟩

/-- The tube is a cover of the open solid torus with fibres the cosets of the lattice. -/
theorem isLatticeCover_tubeA : IsLatticeCover (𝓡 3) tubeA tubeLattice :=
  CoreTube.isLatticeCover_codRestrict isLatticeCover_tube openSolidA tube_mem_openSolidA

/-- The tube preserves orientation as a map into the open solid torus. -/
theorem preserves_tubeA :
    (Manifold.Orientation.euclidean 3).Preserves (modelOrientation.restrictOpens openSolidA)
      tubeA :=
  CoreTube.preserves_codRestrict contMDiff_tube preserves_tube openSolidA tube_mem_openSolidA

end Skein.RP3
