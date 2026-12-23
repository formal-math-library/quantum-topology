/-
Monopole Floer theory on the flat three-torus: the gradient in coordinates and a perturbation
that separates the two constant spinors.
-/
import Canon.MonopoleFloer.Configuration
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.SpinRotation
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# The flat three-torus in monopole Floer theory

On the flat three-torus with its coordinate frame take the spin-c structure of the first
coordinate field, whose base connection is flat.  Spinors are functions with values in the
quaternions and the complex structure is right multiplication by `-i`.

The perturbation `torusPerturbation μ` is the gradient of a gauge invariant function: its spinor
part is the complex linear symmetric map `ψ ↦ μ i ψ i`, with eigenvalue `-μ` on the line of `1`
and `μ` on the line of `j`, and its connection part is the sine of half the mean of the one-form.

* `MonopoleFloer.starCurvature_torus`, `MonopoleFloer.diracOperator_torus`: the gradient in
  coordinates.
* `MonopoleFloer.torusPerturbation`, `MonopoleFloer.constantPoint`: the perturbation and the
  constant points of the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The first imaginary unit `i`. -/
def unitI : ℍ[ℝ] := imQ (Pi.single 0 1)

/-- The second imaginary unit `j`. -/
def unitJ : ℍ[ℝ] := imQ (Pi.single 1 1)

/-- The square of the first imaginary unit. -/
theorem unitI_mul_unitI : unitI * unitI = -1 := by
  ext <;> simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The first two imaginary units anticommute around the second. -/
theorem unitI_mul_unitJ_mul_unitI : unitI * unitJ * unitI = unitJ := by
  ext <;> simp [unitI, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The second unit is a unit. -/
theorem norm_unitJ : ‖unitJ‖ = 1 := by
  have h : ‖unitJ‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [unitJ, imQ]
  nlinarith [norm_nonneg unitJ, h]

/-- The flat three-torus has its coordinate frame. -/
theorem isLocalFrameOn_torus :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ :=
  isLocalFrameOn_torusFrame

/-- The direction of the first coordinate field. -/
theorem direction_torus (x : FlatTorus 3) :
    direction isLocalFrameOn_torus (torusFrame 0) x = Pi.single 0 1 := by
  have hc : ∀ i, isLocalFrameOn_torus.coeff i x (torusFrame 0 x) = if 0 = i then 1 else 0 :=
    fun i => isLocalFrameOn_torus.coeff_self (mem_univ x) i 0
  funext i
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  fin_cases i <;> simp

/-- The direction is constant. -/
theorem direction_torus_eq :
    direction isLocalFrameOn_torus (torusFrame 0) = fun _ => Pi.single 0 1 :=
  funext direction_torus

/-- The spin connection of the coordinate frame vanishes. -/
theorem spinCoeff_torus (i : Fin 3) (x : FlatTorus 3) :
    spinCoeff isLocalFrameOn_torus i x = 0 := by
  have h : ∀ a b c, frameLeviCivitaCoeff isLocalFrameOn_torus a b c x = 0 := fun a b c => by
    simp [frameLeviCivitaCoeff, structureFunction_torusFrame]
  simp only [spinCoeff, h]
  rfl

/-- Multiplication of spinors by `i` for the spin-c structure of the first coordinate field. -/
theorem spinorSMul_I_torus (x : FlatTorus 3) (ψ : ℍ[ℝ]) :
    spinorSMul (direction isLocalFrameOn_torus (torusFrame 0) x) Complex.I ψ = -(ψ * unitI) := by
  simp [spinorSMul, direction_torus, unitI]

/-- The curvature divided by `i`, in coordinates: the curl of the one-form. -/
theorem starCurvature_torus (a : FlatTorus 3 → Fin 3 → ℝ) (x : FlatTorus 3) (k : Fin 3) :
    starCurvature isLocalFrameOn_torus (torusFrame 0) a x k =
      frameDeriv torusFrame (k + 1) (fun y => a y (k + 2)) x -
        frameDeriv torusFrame (k + 2) (fun y => a y (k + 1)) x := by
  simp [starCurvature, curvature, structureFunction_torusFrame,
    direction_torus_eq, frameDeriv_fun_const]

/-- The Dirac operator in coordinates. -/
theorem diracOperator_torus (a : FlatTorus 3 → Fin 3 → ℝ) (ψ : FlatTorus 3 → ℍ[ℝ])
    (x : FlatTorus 3) :
    diracOperator isLocalFrameOn_torus (torusFrame 0) a ψ x =
      -(∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i ψ x) +
        (1 / 2 : ℝ) • (imQ (a x) * ψ x * unitI) := by
  have h : imQ (a x) = ∑ i, a x i • imQ (Pi.single i 1) := by
    ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp only [diracOperator, SeibergWitten.dirac, clifford, spinorDeriv, spinCoeff_torus,
    direction_torus_eq, frameDeriv_fun_const, h, Finset.sum_mul]
  simp only [Fin.sum_univ_three, unitI]
  simp only [zero_mul, smul_zero, add_zero, mul_zero, sub_zero, mul_sub, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_smul, ← mul_assoc]
  module

/-- The perturbation by the gradient of a gauge invariant function: the spinor part is
`ψ ↦ μ i ψ i` and the connection part the sine of half the mean of the one-form. -/
def torusPerturbation (μ : ℝ) : Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
  (fun _ k => Real.sin ((∫ y, x.1 y k ∂frameVolume (torusFrame (d := 3))) / 2),
    fun y => μ • (unitI * x.2 y * unitI))

/-- The reducible point of the blow-up with zero one-form and constant spinor `p`. -/
def constantPoint (p : ℍ[ℝ]) : BlownUp (FlatTorus 3) :=
  ⟨0, 0, fun _ => p⟩

/-- A constant unit spinor gives a configuration. -/
theorem isConfiguration_constantPoint {p : ℍ[ℝ]} (hp : ‖p‖ = 1) :
    IsConfiguration (torusFrame (d := 3)) (constantPoint p) := by
  refine ⟨⟨contMDiff_const, contMDiff_const⟩, le_refl _, ?_⟩
  simp [constantPoint, hp, frameVolume_torusFrame_eq_haar]

/-- The integral of a constant over the torus. -/
theorem integral_const_torus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (v : V) :
    ∫ _ : FlatTorus 3, v ∂frameVolume (torusFrame (d := 3)) = v := by
  simp [frameVolume_torusFrame_eq_haar]

/-- On a spinor the perturbation is linear, so on the blow-up it is `φ ↦ μ i φ i`. -/
theorem blownPerturbation_torus (μ : ℝ) (c : BlownUp (FlatTorus 3)) (y : FlatTorus 3) :
    blownPerturbation (torusPerturbation μ) c y = μ • (unitI * c.spinor y * unitI) := by
  unfold blownPerturbation
  split_ifs with h
  · simp [torusPerturbation, BlownUp.blowDown, smul_smul, mul_comm μ, h]
  · have e : (fun s : ℝ => (torusPerturbation μ (c.form, s • c.spinor)).2 y) =
        fun s => s • μ • (unitI * c.spinor y * unitI) := by
      funext s
      simp [torusPerturbation, smul_comm μ s]
    rw [e]
    exact ((hasDerivAt_id (0 : ℝ)).smul_const (μ • (unitI * c.spinor y * unitI))).deriv.trans
      (one_smul _ _)

/-- The perturbed Dirac operator on a constant spinor over the trivial connection. -/
theorem spinorGradient_constantPoint (μ : ℝ) (p : ℍ[ℝ]) (y : FlatTorus 3) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint p) y =
      μ • (unitI * p * unitI) := by
  simp only [spinorGradient, blownPerturbation_torus, diracOperator_torus, constantPoint,
    BlownUp.form_mk, BlownUp.spinor_mk, frameDeriv_fun_const]
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by ext <;> simp [imQ]
  simp [h0]

/-- At a constant eigenspinor of `ψ ↦ i ψ i` the number `Λ` is the eigenvalue times `μ`. -/
theorem rate_constantPoint (μ s : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) :
    rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint p) = μ * s := by
  simp only [rate, spinorGradient_constantPoint, hs, smul_smul]
  simp [constantPoint, frameVolume_torusFrame_eq_haar, inner_smul_right, hp]

/-- The vector field vanishes at the constant point of a unit eigenspinor. -/
theorem blownGradient_constantPoint (μ s : ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hs : unitI * p * unitI = s • p) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint p) =
      0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp [blownGradient, gradient, starCurvature_torus, constantPoint, BlownUp.blowDown,
      quadratic, spinorInner, clifford, torusPerturbation, frameDeriv_fun_const]
  · simp [blownGradient, constantPoint]
  · funext y
    show spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ)
        (constantPoint p) y -
      rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation μ) (constantPoint p) • p = 0
    rw [spinorGradient_constantPoint, rate_constantPoint μ s hp hs, hs, smul_smul, sub_self]

/-- The irreducible point `(0, 1, 1)`. -/
def irreduciblePoint : BlownUp (FlatTorus 3) :=
  ⟨0, 1, fun _ => 1⟩

/-- The perturbation by a constant one-form along the first field. -/
def constantPerturbation : Field (FlatTorus 3) → Field (FlatTorus 3) :=
  fun _ => (fun _ k => if k = 0 then 1 else 0, 0)

/-- That point is a configuration. -/
theorem isConfiguration_irreduciblePoint :
    IsConfiguration (torusFrame (d := 3)) irreduciblePoint := by
  refine ⟨⟨contMDiff_const, contMDiff_const⟩, zero_le_one, ?_⟩
  simp [irreduciblePoint, frameVolume_torusFrame_eq_haar]

/-- The vector field of the constant perturbation vanishes at that point. -/
theorem blownGradient_irreduciblePoint :
    blownGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation irreduciblePoint =
      0 := by
  have hD : ∀ y, spinorGradient isLocalFrameOn_torus (torusFrame 0) constantPerturbation
      irreduciblePoint y = 0 := fun y => by
    have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by ext <;> simp [imQ]
    simp [spinorGradient, blownPerturbation, diracOperator_torus, irreduciblePoint,
      constantPerturbation, frameDeriv_fun_const, h0]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    fin_cases k <;>
    simp [blownGradient, gradient, starCurvature_torus, irreduciblePoint, BlownUp.blowDown,
      quadratic, spinorInner, clifford, spinorSMul, constantPerturbation, frameDeriv_fun_const,
      direction_torus, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · simp [blownGradient, rate, hD]
  · funext y
    simp [blownGradient, rate, hD]

end MonopoleFloer
