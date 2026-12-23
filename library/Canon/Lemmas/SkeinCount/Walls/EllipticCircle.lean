/-
Lemmas only: the small circle created at an elliptic crossing.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.TrivialKnot
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The circle of an elliptic crossing

Let `η` parametrise part of the three-manifold by the coordinates `(x₁, x₂, x₃)` of an adapted
chart.  The coordinate ball `p ↦ η (c p₀, -c p₁, -c p₂)` is oriented, and its trivial circle is,
for `c = 4r/3`, the circle of radius `2r` of the plane `x₃ = 0` run clockwise, framed outwards.
A band along it framed by the third axis is turned into that one without becoming tangent.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The coordinates `(c p₀, -c p₁, -c p₂)` of a point of the standard ball. -/
def ballCoords (c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k => (![c, -c, -c] k) • EuclideanSpace.proj k

theorem ballCoords_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ballCoords c p = ![c * p 0, -c * p 1, -c * p 2] := by
  funext k
  fin_cases k <;> simp [ballCoords]

/-- The scaling and half turn of space. -/
def ballTurn {c : ℝ} (hc : c ≠ 0) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![c * p 0, -c * p 1, -c * p 2]
      invFun := fun p => WithLp.toLp 2 ![c⁻¹ * p 0, -c⁻¹ * p 1, -c⁻¹ * p 2]
      map_add' := fun p q => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a p => by ext k; fin_cases k <;> simp <;> ring
      left_inv := fun p => by ext k; fin_cases k <;> simp [hc]
      right_inv := fun p => by ext k; fin_cases k <;> simp [hc] }

theorem det_ballTurn_pos {c : ℝ} (hc : 0 < c) :
    0 < LinearMap.det ((ballTurn hc.ne').toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have e : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ((ballTurn hc.ne').toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.diagonal ![c, -c, -c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, ballTurn]
  rw [e, Matrix.det_diagonal, Fin.prod_univ_three]
  simp
  positivity

/-- The coordinates of Euclidean space carry the standard orientation to that of the frame. -/
theorem euclidean_preserves_coords :
    (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ) := by
  intro x
  refine ⟨(PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  · have hb : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (Manifold.Orientation.euclidean 3).toFun x := by
      refine (Manifold.orientation_eq_euclidean_iff _ x).2 ?_
      have e : (Matrix.of fun a i : Fin 3 =>
          (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
            (finCongr finrank_euclideanSpace_fin.symm))
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm i)) a) = 1 := by
        ext a i
        simp [Matrix.one_apply, PiLp.single_apply]
      exact e.symm ▸ (Matrix.det_one (R := ℝ) (n := Fin 3)).symm ▸ one_pos
    have key : ∀ h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (Fin 3 → ℝ),
        _root_.Orientation.reindex ℝ (Fin 3 → ℝ) (finCongr h) (_root_.Orientation.map _
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).toLinearEquiv
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation) = (realFrame 3).orientation := by
      intro h
      rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex]
      congr 1
      ext i a
      simp [realFrame, Pi.single_apply]
    rw [← hb]
    exact key _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {o : Manifold.Orientation IM M} {η : (Fin 3 → ℝ) → M}

/-- Coordinates give an oriented ball at every scale. -/
theorem isOrientedBall_comp_ballCoords {c : ℝ} (hc : 0 < c)
    (hη : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) IM ∞ η)
    (hor : (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation).Preserves o η)
    (hinj : Function.Injective η) :
    IsOrientedBall o (η ∘ ballCoords c) := by
  have e : ⇑(ballCoords c) =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ) ∘ ballTurn hc.ne' := by
    funext p
    rw [ballCoords_apply]
    funext k
    fin_cases k <;> simp [ballTurn]
  refine ⟨hη.comp (ballCoords c).contMDiff, fun x => ?_, fun p _ q _ h => ?_⟩
  · rw [e]
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation)
        ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ) ∘ ballTurn hc.ne') x :=
      (euclidean_preserves_coords _).comp
        ((Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff _).2 (det_ballTurn_pos hc) x)
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).differentiableAt.mdifferentiableAt
        (ballTurn hc.ne').differentiableAt.mdifferentiableAt
    exact (hor _).comp h1 (hη.mdifferentiableAt (by simp))
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).differentiableAt.comp x
        (ballTurn hc.ne').differentiableAt).mdifferentiableAt
  · rw [Function.comp_apply, Function.comp_apply] at h
    have h' := hinj h
    rw [e] at h'
    exact (ballTurn hc.ne').injective
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).injective h')

omit [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] in
/-- The trivial circle of a ball is its flat ring. -/
theorem circleBand_eq_tiltedBand (φ : EuclideanSpace ℝ (Fin 3) → M) :
    Homfly.circleBand φ = fun _ : Fin 1 => fun p => φ (tiltedBand 0 p) := by
  funext i p
  simp [Homfly.circleBand, tiltedBand, flatRing]

/-- The trivial circle of an oriented ball is a band family. -/
theorem isBandFamily_circleBand {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    IsBandFamily IM (Homfly.circleBand φ) := by
  rw [circleBand_eq_tiltedBand]
  exact SkeinModule.isBandFamily_comp_tiltedBand hφ 0

/-- Bands missing an oriented ball together with its trivial circle are a band family. -/
theorem isBandFamily_append_circleBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily IM b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (hd : Disjoint (φ '' standardBall) (bandSet b)) :
    IsBandFamily IM (Fin.append b (Homfly.circleBand φ)) :=
  hb.append (isBandFamily_circleBand hφ)
    (hd.symm.mono_right (Homfly.bandSet_circleBand_subset φ))

omit [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] in
/-- The core of the trivial circle of the ball at the scale `4r/3`: the circle of radius `2r`, run
clockwise. -/
theorem circleBand_ballCoords_core (r s : ℝ) :
    Homfly.circleBand (η ∘ ballCoords (4 * r / 3)) 0 (s, 0) =
      η ![2 * r * Real.cos (2 * Real.pi * s), -(2 * r * Real.sin (2 * Real.pi * s)), 0] := by
  simp only [Homfly.circleBand, Function.comp_apply, ballCoords_apply, flatRing]
  congr 1
  funext k
  fin_cases k <;> simp <;> ring

/-- The velocity of that circle, in the coordinates: clockwise. -/
theorem hasDerivAt_ballCircle (r s : ℝ) :
    HasDerivAt (fun u => ![2 * r * Real.cos (2 * Real.pi * u),
        -(2 * r * Real.sin (2 * Real.pi * u)), 0])
      ((2 * Real.pi) • ![-(2 * r * Real.sin (2 * Real.pi * s)),
        -(2 * r * Real.cos (2 * Real.pi * s)), 0]) s := by
  have h := (hasDerivAt_id s).const_mul (2 * Real.pi)
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · simpa [mul_comm, mul_left_comm, mul_assoc] using h.cos.const_mul (2 * r)
  · simpa [mul_comm, mul_left_comm, mul_assoc] using (h.sin.const_mul (2 * r)).fun_neg
  · simpa using hasDerivAt_const s (0 : ℝ)

/-- A point on the radius of the circle of the ball moves outwards across it. -/
theorem ballCoords_flatRing (r θ t : ℝ) :
    ballCoords (4 * r / 3) (flatRing (θ, t)) =
      (1 + t / 3) • ![2 * r * Real.cos θ, -(2 * r * Real.sin θ), 0] := by
  rw [ballCoords_apply]
  funext k
  fin_cases k <;> simp [flatRing] <;> ring

/-- The transverse derivative of the trivial circle: outwards. -/
theorem hasDerivAt_ballRing (r θ t : ℝ) :
    HasDerivAt (fun u => ballCoords (4 * r / 3) (flatRing (θ, u)))
      ((1 / 3 : ℝ) • ![2 * r * Real.cos θ, -(2 * r * Real.sin θ), 0]) t := by
  simp only [ballCoords_flatRing]
  exact (((hasDerivAt_id t).div_const 3).const_add 1).smul_const _

/-- A field along the clockwise circle which is the third axis up to the tangent turns into the
outward one without becoming tangent. -/
theorem eq_zero_of_circle_combination {a : Fin 3 → ℝ} (ha : a 0 ≠ 0 ∨ a 1 ≠ 0) (ha2 : a 2 = 0)
    {ρ k u x y q : ℝ} (hρ : ρ ≠ 0) (hk : k ≠ 0)
    (h : x • ![a 1, -a 0, 0] + y • ((1 - u) • (Pi.single 2 ρ + q • ![a 1, -a 0, 0]) +
      u • (k • a)) = (0 : Fin 3 → ℝ)) :
    y = 0 := by
  have h2 := congrFun h 2
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply,
    Matrix.cons_val, ha2] at h0 h1 h2
  simp at h0 h1 h2
  by_contra hy
  have hu : 1 - u = 0 := by
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 hy
    · exact h2
    · exact absurd h2 hρ
  have hu1 : u = 1 := by linarith
  subst hu1
  have hs : (a 0) ^ 2 + (a 1) ^ 2 ≠ 0 := by
    rcases ha with ha | ha
    · positivity
    · positivity
  have : y * k * ((a 0) ^ 2 + (a 1) ^ 2) = 0 := by linear_combination a 0 * h0 + a 1 * h1
  exact hy ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hs)).resolve_right hk)

end SkeinsOnBranes
