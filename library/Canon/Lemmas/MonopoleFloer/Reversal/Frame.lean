/-
The opposite frame and the opposite field of a three-manifold.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.MonopoleFloer.Configuration

/-!
# Reversal of the orientation

The opposite `-e` of a frame `e` of a three-manifold is a frame of the opposite orientation for the
same metric.  With it and the opposite `-u` of the field `u`, the spinors and the gauge action stay
the same, and the Dirac operator and the derivatives along the frame change their signs.  So the
gradient of the Chern-Simons-Dirac functional changes its sign.

## Main definitions

* `MonopoleFloer.mirror`: the opposite one-form, in pairs and variations.
* `MonopoleFloer.BlownUp.mirror`: the opposite one-form, in points of the blow-up.
* `MonopoleFloer.reverse q`: the gradient of the opposite of the functional with the gradient `q`.

## Main results

* `MonopoleFloer.gradient_mirror`: the gradient changes its sign.
* `MonopoleFloer.gaugeField_mirror`: the gauge action stays the same.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The opposites of the fields of a frame are a frame. -/
theorem IsLocalFrameOn.neg (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (-e) univ where
  linearIndependent hx := (he.linearIndependent hx).neg
  generating {x} hx := by
    have h1 : range ((-e) · x) = -range (e · x) := by
      ext v
      simp [neg_eq_iff_eq_neg]
    rw [h1, Submodule.span_neg]
    exact he.generating hx
  contMDiffOn i := (he.contMDiffOn i).neg_section

namespace MonopoleFloer

/-- The opposite one-form, with the same spinor and the same number. -/
def mirror {Y V : Type*} (x : (Y → Fin 3 → ℝ) × V) : (Y → Fin 3 → ℝ) × V :=
  (-x.1, x.2)

@[simp]
theorem mirror_mirror {Y V : Type*} (x : (Y → Fin 3 → ℝ) × V) : mirror (mirror x) = x :=
  Prod.ext (neg_neg x.1) rfl

/-- The point of the blow-up with the opposite one-form. -/
def BlownUp.mirror {Y : Type*} (c : BlownUp Y) : BlownUp Y :=
  ⟨-c.form, c.2⟩

@[simp]
theorem BlownUp.mirror_mirror {Y : Type*} (c : BlownUp Y) : c.mirror.mirror = c :=
  BlownUp.ext (neg_neg c.form) rfl rfl

/-- The gradient, on the reversed manifold, of the opposite of the functional with the gradient
`q`. -/
def reverse {Y : Type*} (q : Field Y → Field Y) (x : Field Y) : Field Y :=
  -mirror (q (mirror x))

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The coefficients in the opposite frame. -/
theorem coeff_neg (i : Fin 3) (x : Y) : he.neg.coeff i x = -he.coeff i x := by
  refine (he.toBasisAt (mem_univ x)).ext fun j => neg_injective ?_
  have h1 := he.neg.coeff_self (mem_univ x) i j
  rw [Pi.neg_apply, Pi.neg_apply, map_neg] at h1
  rw [he.toBasisAt_coe, h1, LinearMap.neg_apply, neg_neg, he.coeff_self (mem_univ x)]

/-- The direction of the opposite field in the opposite frame. -/
theorem direction_neg :
    SeibergWitten.direction he.neg (-u) = SeibergWitten.direction he u := by
  funext x
  simp only [SeibergWitten.direction, coeff_neg he, Pi.neg_apply, LinearMap.neg_apply, map_neg,
    neg_neg]

omit [IsManifold (𝓡 3) ∞ Y] in
variable (e) in
/-- Derivatives along the opposite frame. -/
theorem frameDeriv_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 3)
    (f : Y → V) : frameDeriv (-e) i f = -frameDeriv e i f :=
  funext fun x => map_neg (mfderiv (𝓡 3) 𝓘(ℝ, V) f x) (e i x)

include he in
/-- The volume of the opposite frame. -/
theorem frameVolume_neg [MeasurableSpace Y] [BorelSpace Y] :
    frameVolume (-e) = frameVolume e := by
  have h1 := frameVolume_matrix_smul_of_abs_det_eq_one he (A := fun _ => -1) fun x => by
    simp [Matrix.det_neg]
  rw [← h1]
  congr 1
  funext i x
  simp [Matrix.one_apply]

/-- The structure functions of the opposite frame. -/
theorem structureFunction_neg (i j k : Fin 3) (x : Y) :
    structureFunction he.neg i j k x = -structureFunction he i j k x := by
  have h1 (l : Fin 3) := ((he.contMDiffOn l).contMDiffAt (x := x) Filter.univ_mem).mdifferentiableAt
    (by simp)
  have h2 : VectorField.mlieBracket (𝓡 3) ((-e) i) ((-e) j) x =
      VectorField.mlieBracket (𝓡 3) (e i) (e j) x := by
    have h3 (l : Fin 3) : (-e) l = (-1 : ℝ) • e l := by simp
    rw [h3, h3, VectorField.mlieBracket_const_smul_left (h1 i),
      VectorField.mlieBracket_const_smul_right (h1 j)]
    simp
  rw [structureFunction, h2, coeff_neg he]
  rfl

/-- The curvature of the opposite form in the opposite frame. -/
theorem starCurvature_neg (a : Y → Fin 3 → ℝ) :
    starCurvature he.neg (-u) (-a) = starCurvature he u a := by
  have h1 (i j : Fin 3) (x : Y) : frameDeriv e i (fun y => -a y j) x =
      -frameDeriv e i (fun y => a y j) x :=
    congrArg (· (e i x)) (mfderiv_neg (I := 𝓡 3) (f := fun y => a y j) (x := x))
  funext x k
  simp [starCurvature, SeibergWitten.curvature, direction_neg he, frameDeriv_neg,
    structureFunction_neg he, h1]

/-- The spin connection of the opposite frame. -/
theorem spinCoeff_neg (i : Fin 3) (x : Y) :
    SeibergWitten.spinCoeff he.neg i x = -SeibergWitten.spinCoeff he i x := by
  have h1 (i j k : Fin 3) : frameLeviCivitaCoeff he.neg i j k x =
      -frameLeviCivitaCoeff he i j k x := by
    simp only [frameLeviCivitaCoeff, structureFunction_neg he]
    ring
  simp only [SeibergWitten.spinCoeff, h1]
  ext
  · exact neg_zero.symm
  all_goals rfl

/-- The covariant derivative along the opposite frame. -/
theorem spinorDeriv_neg (a : Fin 3 → ℝ) (ψ : Y → ℍ[ℝ]) (x : Y) (i : Fin 3) :
    SeibergWitten.spinorDeriv he.neg (-u) x (-a) (ψ x) (fun i => frameDeriv (-e) i ψ x) i =
      -SeibergWitten.spinorDeriv he u x a (ψ x) (fun i => frameDeriv e i ψ x) i := by
  simp only [SeibergWitten.spinorDeriv, frameDeriv_neg, spinCoeff_neg he, direction_neg he,
    Pi.neg_apply, neg_mul, mul_neg, smul_neg, neg_div, neg_smul]
  abel

/-- The Dirac operator of the opposite frame. -/
theorem diracOperator_neg (a : Y → Fin 3 → ℝ) (ψ : Y → ℍ[ℝ]) :
    diracOperator he.neg (-u) (-a) ψ = -diracOperator he u a ψ := by
  funext x
  simp only [diracOperator, SeibergWitten.dirac, SeibergWitten.clifford, Pi.neg_apply,
    spinorDeriv_neg he, mul_neg, Finset.sum_neg_distrib]

/-- **The gradient on the reversed manifold.** -/
theorem gradient_mirror (x : Field Y) :
    gradient he.neg (-u) (reverse q) (mirror x) = -mirror (gradient he u q x) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp [gradient, reverse, mirror, starCurvature_neg he, direction_neg he]
  · simp [gradient, reverse, mirror, diracOperator_neg he, add_comm]

/-- **The gauge action on the reversed manifold.** -/
theorem gaugeField_mirror (g : Y → ℂ) (x : Field Y) :
    gaugeField he.neg (-u) g (mirror x) = mirror (gaugeField he u g x) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [gaugeField, mirror, frameDeriv_neg, Pi.neg_apply, mul_neg, Complex.neg_im]
    ring
  · simp [gaugeField, mirror, direction_neg he]

end MonopoleFloer
