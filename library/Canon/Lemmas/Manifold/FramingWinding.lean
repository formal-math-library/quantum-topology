/-
A winding obstruction: two framings of the flat torus which are not joined by a path of frame
fields.
-/
import Canon.Manifold.Framing
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# A winding obstruction for frame fields on the flat torus

On the torus `ℝ² / ℤ²` the frame field which is turned at the point `(x, y)` by the angle `2πx`
cannot be deformed into the coordinate frame field: along the circle `y = 0` its first vector
winds once around the origin, and a loop in the punctured plane which winds once around the
origin is not freely homotopic to a constant loop.

## Main definitions

* `Manifold.circleTurn a`: the rotation of the plane `ℝ²` by a unit complex number `a`.
* `Manifold.FlatTorus.rotationFrame`: the coordinate frame of the torus `ℝ² / ℤ²`, turned at the
  point `(x, y)` by the angle `2πx`.

## Main results

* `Complex.not_exists_loop_homotopy_one_exp`: the loop `s ↦ exp (2πis)` is not freely homotopic
  to the constant loop `1` in `ℂ ∖ {0}`.
* `Manifold.FlatTorus.isFraming_iff`: the framings of the flat torus for its standard
  orientation are the continuous maps to the linear automorphisms of `ℝᵈ` of positive
  determinant.
* `Manifold.FlatTorus.not_exists_framePath_rotationFrame`: no continuous path of frame fields
  joins the coordinate frame to the turning one.
-/

open scoped Manifold
open Module

namespace Complex

/-- A continuous function on the unit interval whose exponential is constantly `1` is
constant: its values lie in the discrete group `2πiℤ`. -/
theorem eq_of_forall_exp_eq_one {g : unitInterval → ℂ} (hg : Continuous g)
    (h : ∀ t, Complex.exp (g t) = 1) (s t : unitInterval) : g s = g t := by
  have hmem : ∀ t, g t ∈ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) := fun t => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h t)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn]; simp⟩
  have : DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) :=
    NormedSpace.discreteTopology_zmultiples _
  have hc : Continuous fun t =>
      (⟨g t, hmem t⟩ : AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) :=
    hg.subtype_mk _
  exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hc (x := s) (y := t))

/-- The loop `s ↦ exp (2πis)`, which winds once around the origin, cannot be deformed into the
constant loop `1` through loops in the punctured plane: there is no continuous map `H` from the
square to `ℂ ∖ {0}` with `H (t, 0) = H (t, 1)` for all `t`, `H (0, s) = 1` and
`H (1, s) = exp (2πis)` for all `s`. -/
theorem not_exists_loop_homotopy_one_exp (H : unitInterval × unitInterval → ℂ)
    (hH : Continuous H) (hne : ∀ x, H x ≠ 0) (hloop : ∀ t, H (t, 0) = H (t, 1))
    (h0 : ∀ s, H (0, s) = 1)
    (h1 : ∀ s : unitInterval, H (1, s) = Complex.exp (2 * Real.pi * Complex.I * s)) : False := by
  have cov := Complex.isCoveringMap_exp
  let H' : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨H x, hne x⟩, hH.subtype_mk _⟩
  have H_0 : ∀ a, H' (0, a) = (⟨_, (0 : ℂ).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := fun a =>
    Subtype.ext (by simp [H', h0 a])
  let L := cov.liftHomotopy H' (ContinuousMap.const _ 0) H_0
  have hL : ∀ x, Complex.exp (L x) = H x := fun x =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H' (ContinuousMap.const _ 0) H_0) x)
  have hL0 : ∀ a, L (0, a) = 0 := fun a =>
    cov.liftHomotopy_zero H' (ContinuousMap.const _ 0) H_0 a
  -- the difference of the lift at the two ends of the loop does not depend on `t`
  have hd : L (1, 1) - L (1, 0) = L (0, 1) - L (0, 0) := by
    refine eq_of_forall_exp_eq_one (g := fun t => L (t, 1) - L (t, 0)) ?_ (fun t => ?_) 1 0
    · exact (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (L.continuous.comp (continuous_id.prodMk continuous_const))
    · rw [Complex.exp_sub, hL, hL, hloop t, div_self (hne _)]
  -- the lift of the last loop is `s ↦ 2πis` up to a constant
  have he : L (1, 1) - 2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ) =
      L (1, 0) - 2 * Real.pi * Complex.I * ((0 : unitInterval) : ℝ) := by
    refine eq_of_forall_exp_eq_one
      (g := fun s : unitInterval => L (1, s) - 2 * Real.pi * Complex.I * (s : ℝ)) ?_
      (fun s => ?_) 1 0
    · exact (L.continuous.comp (continuous_const.prodMk continuous_id)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))
    · rw [Complex.exp_sub, hL, h1 s, div_self (Complex.exp_ne_zero _)]
  rw [hL0, hL0, sub_zero] at hd
  have h2 : L (1, 1) = L (1, 0) := sub_eq_zero.1 hd
  rw [h2] at he
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, sub_zero] at he
  exact Complex.two_pi_I_ne_zero (by linear_combination -he)

end Complex

namespace Manifold

/-- The rotation of the plane `ℝ²` by a unit complex number `a`: in the complex coordinate
`x + iy` of the plane it is the multiplication by `a`. -/
noncomputable def circleTurn (a : Circle) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.trans (rotation a).toLinearEquiv).trans
    Complex.orthonormalBasisOneI.repr.toLinearEquiv

/-- The rotation of the plane in the complex coordinate. -/
theorem circleTurn_apply (a : Circle) (v : EuclideanSpace ℝ (Fin 2)) :
    circleTurn a v = Complex.orthonormalBasisOneI.repr
      ((a : ℂ) * Complex.orthonormalBasisOneI.repr.symm v) :=
  rfl

/-- The rotation of the plane by the unit complex number `1` is the identity. -/
theorem circleTurn_one : circleTurn 1 = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearEquiv.ext fun v => by
    rw [circleTurn_apply, Circle.coe_one, one_mul, LinearIsometryEquiv.apply_symm_apply]
    rfl

/-- The rotation of the plane by the angle `θ` in coordinates. -/
theorem circleTurn_exp (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    circleTurn (Circle.exp θ) v =
      !₂[Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1] := by
  rw [circleTurn_apply, Circle.coe_exp, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  generalize Real.cos θ = c
  generalize Real.sin θ = s
  ext i
  fin_cases i
  · simp [Complex.orthonormalBasisOneI_repr_apply]
  · simp [Complex.orthonormalBasisOneI_repr_apply]
    ring

/-- The rotation of the plane depends continuously on the unit complex number and the vector. -/
theorem continuous_circleTurn :
    Continuous fun q : Circle × EuclideanSpace ℝ (Fin 2) => circleTurn q.1 q.2 :=
  Complex.orthonormalBasisOneI.repr.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).mul
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_snd))

/-- A rotation of the plane has determinant `1`. -/
theorem det_circleTurn (a : Circle) :
    LinearMap.det
      (circleTurn a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
  have h := LinearMap.det_conj ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
    Complex.orthonormalBasisOneI.repr.toLinearEquiv
  rw [det_rotation] at h
  exact h

namespace FlatTorus

variable {d : ℕ}

/-- A map to the tangent bundle of the torus is continuous as soon as its base point and its
vector, read as a vector of `ℝᵈ`, depend continuously on the argument. -/
theorem continuous_tangentBundle_mk {X : Type*} [TopologicalSpace X] {b : X → FlatTorus d}
    {v : X → EuclideanSpace ℝ (Fin d)} (hb : Continuous b) (hv : Continuous v) :
    Continuous fun x => (⟨b x, v x⟩ : TangentBundle (𝓡 d) (FlatTorus d)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hb.continuousAt, hv.continuousAt.congr ?_⟩
  filter_upwards [(hb.continuousAt (x := x₀)).preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 d) (b x₀))] with x hx
  have h := tangentCoordChange_eq_id (x := b x) (y := b x₀) (z := b x)
    (mem_extChartAt_source (b x)) hx
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
    L (v x)) h).symm

/-- The framings of the flat torus for its standard orientation are the continuous maps from the
torus to the linear automorphisms of `ℝᵈ` of positive determinant. -/
theorem isFraming_iff
    {A : FlatTorus d → EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)} :
    IsFraming (orientation d) (fun q => A q) ↔
      (Continuous fun q : FlatTorus d × EuclideanSpace ℝ (Fin d) => A q.1 q.2) ∧
      ∀ q, 0 < LinearMap.det
        (A q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  have key : ∀ (q : FlatTorus d) (x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin d))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))))),
      _root_.Orientation.map _ (A q) x = x ↔
        0 < LinearMap.det (A q : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun q x => _root_.Orientation.map_eq_iff_det_pos x (A q) (Fintype.card_fin _)
  constructor
  · rintro ⟨hc, ho⟩
    exact ⟨continuous_tangentBundle_snd.comp hc, fun q => (key q _).1 (ho q)⟩
  · rintro ⟨hc, hdet⟩
    exact ⟨continuous_tangentBundle_mk continuous_fst hc, fun q => (key q _).2 (hdet q)⟩

/-- The coordinate frame is a framing of the flat torus for its standard orientation. -/
theorem isFraming_refl :
    IsFraming (orientation d)
      (fun _ : FlatTorus d => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) :=
  isFraming_iff.2 ⟨continuous_snd, fun _ => by
    rw [show ((LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = LinearMap.id from rfl,
      LinearMap.det_id]
    exact one_pos⟩

/-- The coordinate frame of the torus `ℝ² / ℤ²`, turned at the point `(x, y)` by the angle
`2πx`: in the complex coordinate of the plane it is the multiplication by `exp (2πix)`. It is
given as a family of linear automorphisms of `ℝ²`, the tangent spaces of the torus. -/
noncomputable def rotationFrame (q : FlatTorus 2) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  circleTurn (AddCircle.toCircle (q 0))

/-- The unit complex number by which the turning frame multiplies at the image of a point `x`
of the plane. -/
theorem toCircle_proj (x : EuclideanSpace ℝ (Fin 2)) :
    AddCircle.toCircle (proj x 0) = Circle.exp (2 * Real.pi * x 0) := by
  have h := AddCircle.toCircle_apply_mk (T := (1 : ℝ)) (x 0)
  rw [div_one] at h
  rw [← h]
  rfl

/-- The turning frame at the image of the point `x` of the plane is the rotation by the angle
`2πx₀`. -/
theorem rotationFrame_proj (x v : EuclideanSpace ℝ (Fin 2)) :
    rotationFrame (proj x) v =
      !₂[Real.cos (2 * Real.pi * x 0) * v 0 - Real.sin (2 * Real.pi * x 0) * v 1,
        Real.sin (2 * Real.pi * x 0) * v 0 + Real.cos (2 * Real.pi * x 0) * v 1] := by
  rw [rotationFrame, toCircle_proj, circleTurn_exp]

/-- The turning frame depends continuously on the point. -/
theorem continuous_rotationFrame :
    Continuous fun q : FlatTorus 2 × EuclideanSpace ℝ (Fin 2) => rotationFrame q.1 q.2 := by
  have h0 : Continuous fun q : FlatTorus 2 × EuclideanSpace ℝ (Fin 2) =>
      (q.1 0 : AddCircle (1 : ℝ)) :=
    (continuous_apply (0 : Fin 2)).comp continuous_fst
  have h1 : Continuous fun q : FlatTorus 2 × EuclideanSpace ℝ (Fin 2) =>
      ((AddCircle.toCircle (q.1 0), q.2) : Circle × EuclideanSpace ℝ (Fin 2)) :=
    (AddCircle.continuous_toCircle.comp h0).prodMk continuous_snd
  exact Continuous.comp (g := fun q : Circle × EuclideanSpace ℝ (Fin 2) => circleTurn q.1 q.2)
    (f := fun q : FlatTorus 2 × EuclideanSpace ℝ (Fin 2) =>
      ((AddCircle.toCircle (q.1 0), q.2) : Circle × EuclideanSpace ℝ (Fin 2)))
    continuous_circleTurn h1

/-- The turning frame is a framing of the torus `ℝ² / ℤ²` for its standard orientation. -/
theorem isFraming_rotationFrame : IsFraming (orientation 2) (fun q => rotationFrame q) :=
  isFraming_iff.2 ⟨continuous_rotationFrame, fun q => by
    rw [rotationFrame, det_circleTurn]; exact one_pos⟩

/-- No continuous path of frame fields of the torus `ℝ² / ℤ²` joins the coordinate frame to the
turning frame: along the circle `y = 0` the first vector of such a path would deform the loop
`s ↦ exp (2πis)` into a constant loop inside the punctured plane. -/
theorem not_exists_framePath_rotationFrame :
    ¬ ∃ G : unitInterval → (q : FlatTorus 2) →
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) q,
      (Continuous fun q : (unitInterval × FlatTorus 2) × EuclideanSpace ℝ (Fin 2) =>
        (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 2) (FlatTorus 2))) ∧
      G 0 = (fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      G 1 = fun q => rotationFrame q := by
  rintro ⟨G, hc, hG0, hG1⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [e₀] at this
  have he₀' : Complex.orthonormalBasisOneI.repr.symm e₀ = 1 := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply]
    simp [e₀]
  let c : unitInterval → FlatTorus 2 := fun s => proj ((s : ℝ) • e₀)
  have hcc : Continuous c :=
    continuous_proj.comp (continuous_subtype_val.smul continuous_const)
  let H : unitInterval × unitInterval → ℂ := fun x =>
    Complex.orthonormalBasisOneI.repr.symm (G x.1 (c x.2) e₀ : EuclideanSpace ℝ (Fin 2))
  have hH : Continuous H := by
    have h1 : Continuous fun x : unitInterval × unitInterval =>
        (((x.1, c x.2), e₀) : (unitInterval × FlatTorus 2) × EuclideanSpace ℝ (Fin 2)) :=
      (continuous_fst.prodMk (hcc.comp continuous_snd)).prodMk continuous_const
    exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      (continuous_tangentBundle_snd.comp (hc.comp h1))
  refine Complex.not_exists_loop_homotopy_one_exp H hH (fun x => ?_) (fun t => ?_) (fun s => ?_)
    (fun s => ?_)
  · intro h
    have h' : (G x.1 (c x.2) e₀ : EuclideanSpace ℝ (Fin 2)) = 0 :=
      Complex.orthonormalBasisOneI.repr.symm.map_eq_zero_iff.1 h
    exact he₀ ((G x.1 (c x.2)).map_eq_zero_iff.1 h')
  · have h01 : c 0 = c 1 := by
      have h := proj_add_single_one (0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)
      rw [zero_add] at h
      simp only [c, e₀, Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, one_smul]
      exact h.symm
    have key : ∀ q q' : FlatTorus 2, q = q' →
        Complex.orthonormalBasisOneI.repr.symm (G t q e₀ : EuclideanSpace ℝ (Fin 2)) =
          Complex.orthonormalBasisOneI.repr.symm (G t q' e₀ : EuclideanSpace ℝ (Fin 2)) := by
      rintro q _ rfl
      rfl
    exact key _ _ h01
  · change Complex.orthonormalBasisOneI.repr.symm (G 0 (c s) e₀ : EuclideanSpace ℝ (Fin 2)) = 1
    rw [hG0]
    exact he₀'
  · change Complex.orthonormalBasisOneI.repr.symm (G 1 (c s) e₀ : EuclideanSpace ℝ (Fin 2)) = _
    rw [hG1]
    change Complex.orthonormalBasisOneI.repr.symm (rotationFrame (proj ((s : ℝ) • e₀)) e₀) = _
    rw [rotationFrame, circleTurn_apply, LinearIsometryEquiv.symm_apply_apply, he₀', mul_one,
      toCircle_proj, Circle.coe_exp]
    congr 1
    simp [e₀]
    ring

end FlatTorus

end Manifold
