/-
Framings turned about their first vector by a circle-valued map.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.FrameCoefficient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Turning a framing about its first vector

A map to the unit circle turns a framing of a three-manifold in the plane of its last two vectors.

## Main definitions and results

* `Manifold3.KKT.axisTurn`: multiplication of the plane of `ℝ × ℂ` by a complex number.
* `Manifold3.KKT.turnFraming`: the turned framing.
* `Manifold3.KKT.isLocalFrameOn_turnFraming`, `Manifold3.KKT.orientation_turnFraming`.
* `Manifold3.KKT.frameCoefficient_turnFraming`: its coefficient.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ


/-- Multiplication of the plane of `ℝ × ℂ` by a complex number. -/
def axisTurn (z : ℂ) : V₃ →L[ℝ] V₃ :=
  (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (z • ContinuousLinearMap.snd ℝ ℝ ℂ)

@[simp] theorem axisTurn_apply (z : ℂ) (v : V₃) : axisTurn z v = (v.1, z * v.2) := rfl

/-- Turns compose by multiplication. -/
theorem axisTurn_mul (z w : ℂ) : axisTurn (z * w) = (axisTurn z).comp (axisTurn w) :=
  ContinuousLinearMap.ext fun v => Prod.ext rfl (mul_assoc z w v.2)

/-- The turn by one is the identity. -/
theorem axisTurn_one : axisTurn 1 = ContinuousLinearMap.id ℝ V₃ :=
  ContinuousLinearMap.ext fun v => Prod.ext rfl (one_mul v.2)

/-- The turn is smooth in the number. -/
theorem contDiff_axisTurn {n : ℕ∞ω} : ContDiff ℝ n axisTurn :=
  contDiff_clm_apply_iff.2 fun _ =>
    contDiff_const.prodMk (contDiff_id.mul contDiff_const)

/-- The turn has the square of the norm as determinant. -/
theorem det_axisTurn (z : ℂ) : (axisTurn z).det = ‖z‖ ^ 2 := by
  show LinearMap.det (axisTurn z : V₃ →ₗ[ℝ] V₃) = _
  rw [det_eq_det_matrix, Matrix.det_fin_three, Complex.sq_norm, Complex.normSq_apply]
  simp [realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
    realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two]

open Classical in
/-- The turn by a nonzero number as an equivalence, the identity for zero. -/
def turnEquiv (z : ℂ) : E₃ ≃ₗ[ℝ] E₃ :=
  if h : z ≠ 0 then
    (Gauge.tubeCoord.toLinearEquiv.trans
      ((LinearEquiv.refl ℝ ℝ).prodCongr
        (((LinearEquiv.smulOfUnit (Units.mk0 z h)).restrictScalars ℝ : ℂ ≃ₗ[ℝ] ℂ)))).trans
      Gauge.tubeCoord.symm.toLinearEquiv
  else LinearEquiv.refl ℝ E₃

/-- The turn in coordinates. -/
theorem tubeCoord_turnEquiv {z : ℂ} (h : z ≠ 0) (v : E₃) :
    Gauge.tubeCoord (turnEquiv z v) = axisTurn z (Gauge.tubeCoord v) := by
  rw [turnEquiv, dif_pos h]
  show Gauge.tubeCoord (Gauge.tubeCoord.symm _) = _
  rw [Gauge.tubeCoord.apply_symm_apply]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The framing turned about its first vector by the values of `Φ`. -/
def turnFraming (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (Φ : M → ℂ) (p : M) :
    E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (turnEquiv (Φ p)).trans (τ p)

/-- Where the map is one the framing is not turned. -/
theorem turnFraming_of_eq_one {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {Φ : M → ℂ} {p : M}
    (h : Φ p = 1) : turnFraming τ Φ p = τ p := by
  refine LinearEquiv.ext fun v => congrArg (τ p) (Gauge.tubeCoord.injective ?_)
  rw [h]
  refine (tubeCoord_turnEquiv one_ne_zero v).trans ?_
  rw [axisTurn_one]
  rfl

/-- The coefficient of a turned framing. -/
theorem frameCoefficient_turnFraming {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {Φ : M → ℂ}
    {κ : V₃ → M} {x : V₃} (h : Φ (κ x) ≠ 0) :
    frameCoefficient κ (turnFraming τ Φ) x =
      (frameCoefficient κ τ x).comp (axisTurn (Φ (κ x))) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have := tubeCoord_turnEquiv h (Gauge.tubeCoord.symm v)
  rw [Gauge.tubeCoord.apply_symm_apply] at this
  simp only [frameCoefficient, turnFraming, ContinuousLinearMap.comp_apply]
  show (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x).inverse
    (τ (κ x) (turnEquiv (Φ (κ x)) (Gauge.tubeCoord.symm v))) = _
  rw [← this]
  show _ = (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x).inverse
    (τ (κ x) (Gauge.tubeCoord.symm (Gauge.tubeCoord (turnEquiv (Φ (κ x))
      (Gauge.tubeCoord.symm v)))))
  rw [Gauge.tubeCoord.symm_apply_apply]

variable [IsManifold (𝓡 3) ∞ M]

/-- A turned positive framing is positive. -/
theorem orientation_turnFraming {o : Manifold.Orientation (𝓡 3) M}
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {Φ : M → ℂ} {p : M} (h : Φ p ≠ 0)
    (hτ : _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ p)
      ((Orientation.euclidean 3).toFun 0) = o.toFun p) :
    _root_.Orientation.map (Fin (finrank ℝ E₃)) (turnFraming τ Φ p)
      ((Orientation.euclidean 3).toFun 0) = o.toFun p := by
  rw [turnFraming, ← hτ]
  refine (Orientation.map_trans_apply _ _ _).trans (congrArg _ ?_)
  refine (_root_.Orientation.map_eq_iff_det_pos _ (turnEquiv (Φ p)) (by simp)).2 ?_
  have e : (turnEquiv (Φ p) : E₃ →ₗ[ℝ] E₃) =
      Gauge.tubeCoord.symm.toLinearEquiv.toLinearMap ∘ₗ (axisTurn (Φ p) : V₃ →ₗ[ℝ] V₃) ∘ₗ
        Gauge.tubeCoord.toLinearEquiv.toLinearMap := LinearMap.ext fun v =>
    Gauge.tubeCoord.injective ((tubeCoord_turnEquiv h v).trans
      (Gauge.tubeCoord.apply_symm_apply _).symm)
  rw [e]
  have := LinearMap.det_conj (axisTurn (Φ p) : V₃ →ₗ[ℝ] V₃) Gauge.tubeCoord.symm.toLinearEquiv
  refine lt_of_lt_of_eq ?_ this.symm
  show 0 < (axisTurn (Φ p)).det
  rw [det_axisTurn]
  positivity

/-- A turned smooth framing is smooth. -/
theorem isLocalFrameOn_turnFraming {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {Φ : M → ℂ}
    {U : Set M} (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (hΦ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ U) (h0 : ∀ p ∈ U, Φ p ≠ 0) :
    IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => turnFraming τ Φ p (EuclideanSpace.single i 1)) U := by
  have hb : ∀ p, (fun i => turnFraming τ Φ p (EuclideanSpace.single i 1)) =
      ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (turnFraming τ Φ p)) := fun p => by
    funext i
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i => ?_⟩
  · show LinearIndependent ℝ fun i => turnFraming τ Φ p (EuclideanSpace.single i 1)
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (turnFraming τ Φ p)).linearIndependent
  · show ⊤ ≤ Submodule.span ℝ
      (Set.range fun i => turnFraming τ Φ p (EuclideanSpace.single i 1))
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (turnFraming τ Φ p)).span_eq.ge
  · let c : ℂ → Fin 3 → ℝ := fun z j =>
      (Gauge.tubeCoord.symm (axisTurn z (Gauge.tubeCoord (EuclideanSpace.single i 1)))) j
    have hc : ∀ j, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p => c (Φ p) j) U := fun j => by
      have h1 : ContDiff ℝ ∞ fun z => c z j :=
        contDiff_euclidean.1 (Gauge.tubeCoord.symm.contDiff.comp
          ((contDiff_clm_apply_iff.1 contDiff_axisTurn) _)) j
      exact h1.contMDiff.comp_contMDiffOn hΦ
    have hs : ∀ p ∈ U, turnFraming τ Φ p (EuclideanSpace.single i 1) =
        ∑ j : Fin 3, c (Φ p) j • τ p (EuclideanSpace.single j 1) := fun p hp => by
      have hv : turnEquiv (Φ p) (EuclideanSpace.single i 1) =
          ∑ j : Fin 3, c (Φ p) j • (EuclideanSpace.single j (1 : ℝ) : E₃) := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr
          (turnEquiv (Φ p) (EuclideanSpace.single i 1))]
        have h1 : turnEquiv (Φ p) (EuclideanSpace.single i 1) =
            Gauge.tubeCoord.symm (axisTurn (Φ p) (Gauge.tubeCoord (EuclideanSpace.single i 1))) :=
          Gauge.tubeCoord.injective ((tubeCoord_turnEquiv (h0 p hp) _).trans
            (Gauge.tubeCoord.apply_symm_apply _).symm)
        simp [c, h1, EuclideanSpace.basisFun_apply]
      refine (congrArg (τ p) hv).trans ?_
      rw [map_sum]
      simp [map_smul]
    refine (ContMDiffOn.sum_section (s := (Finset.univ : Finset (Fin 3)))
      (t := fun j p => c (Φ p) j • τ p (EuclideanSpace.single j 1))
      fun j _ => (hc j).smul_section (hτ.contMDiffOn j)).congr ?_
    intro p hp
    simp [hs p hp]

end Manifold3.KKT

end
