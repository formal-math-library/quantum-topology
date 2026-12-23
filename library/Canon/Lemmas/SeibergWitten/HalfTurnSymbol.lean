/-
The pointwise linearised Seiberg-Witten operator on the half-turn manifold.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.HalfTurnVolume
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.TorusLinearization

/-!
# The linearised operator on the half-turn manifold

The half-turn manifold `Manifold.HalfTurn` is the quotient of the flat three-torus by the half
turn `(x₀, x₁, x₂) ↦ (x₀ + 1/2, -x₁, -x₂)`, a closed flat manifold with first Betti number one;
its twisted frame `Manifold.HalfTurn.frame` turns about its first field and is not parallel.
This file computes the pointwise linearised Seiberg-Witten operator for the spin-c structure of
the second field of the twisted frame at the constant configurations with spinor `t / 4` and
gauge field `A₀ + 8 i θ¹`.

* `Manifold.HalfTurn.halfTurnConstJet p`: the constant function `p` as an element of `L²_1`.
* `SeibergWitten.spinCoeff_halfTurnFrame`: the spin connection of the twisted frame.
* `SeibergWitten.halfTurnModel t`: the part of order zero of the operator, a symmetric matrix
  with constant coefficients made of four blocks of size two.
* `SeibergWitten.linearizationSymbol_halfTurnFrame`: the pointwise operator is the part of order
  zero on the value plus the principal part of flat space on the derivatives.
* `SeibergWitten.halfTurnModelCLM`, `SeibergWitten.halfTurnSymbolCLM`: the part of order zero
  and the pointwise operator as continuous linear maps.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace Manifold

namespace HalfTurn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The half-turn manifold has finite volume for its twisted frame. -/
theorem isFiniteMeasure_frameVolume_frame : IsFiniteMeasure (frameVolume frame) := by
  rw [frameVolume_frame]
  exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 two_ne_zero)

/-- The volume of the twisted frame of the half-turn manifold is not zero. -/
theorem frameVolume_frame_ne_zero : frameVolume frame ≠ 0 := by
  intro h
  have h1 := map_mk_haar
  rw [h, smul_zero] at h1
  have h2 : FlatTorus.haar 3 = 0 :=
    (Measure.map_eq_zero_iff continuous_mk.measurable.aemeasurable).1 h1
  exact IsProbabilityMeasure.ne_zero (FlatTorus.haar 3) h2

/-- A constant function has the weak derivative zero along each field of the twisted frame. -/
theorem isWeakFrameDeriv_frame_const (p : V) (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_frame i (fun _ : HalfTurn => p) (fun _ => 0) := by
  have h := isWeakFrameDeriv_frameDeriv isLocalFrameOn_frame i
    (f := fun _ : HalfTurn => p) contMDiff_const
  have h0 : frameDeriv frame i (fun _ : HalfTurn => p) = fun _ => 0 := by
    funext Q
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  rwa [h0] at h

/-- The constant function `p`, as an element of the Sobolev space `L²_1` of the half-turn
manifold with its twisted frame. -/
def halfTurnConstJet (p : V) : ↥(frameSobolevJets V isLocalFrameOn_frame) :=
  haveI := isFiniteMeasure_frameVolume_frame
  sobolevJetOf isLocalFrameOn_frame (fun _ => (p, 0)) (memLp_const _)
    fun i => isWeakFrameDeriv_frame_const p i

/-- The constant element of `L²_1` of the half-turn manifold takes its value almost
everywhere. -/
theorem halfTurnConstJet_ae (p : V) :
    ∀ᵐ Q ∂frameVolume frame, (halfTurnConstJet p).1 Q = (p, 0) :=
  sobolevJetOf_ae _ _ _ _

end HalfTurn

end Manifold

namespace SeibergWitten

open Manifold.HalfTurn

/-- The direction of the second field of the twisted frame of the half-turn manifold. -/
theorem direction_halfTurnFrame_one :
    direction isLocalFrameOn_frame (frame 1) = fun _ => Pi.single 1 1 :=
  direction_frame_eq isLocalFrameOn_frame 1

/-- The spin connection of the twisted frame of the half-turn manifold: the frame turns about
its first field, at the rate `2 π` along that field. -/
theorem spinCoeff_halfTurnFrame (i : Fin 3) (Q : HalfTurn) :
    spinCoeff isLocalFrameOn_frame i Q =
      if i = 0 then (2 * Real.pi) • imQ (Pi.single 0 1) else 0 := by
  fin_cases i <;> ext <;>
    simp [spinCoeff, frameLeviCivitaCoeff, structureFunction_frame, structureConst, twistDeriv,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The part of order zero. -/
def halfTurnModel (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (⟨(4 - Real.pi) * v.1.re + t / 8 * v.2.1 1, (-4 - Real.pi) * v.1.imI + t / 8 * v.2.1 2,
      (4 - Real.pi) * v.1.imJ + t / 4 * v.2.2, (-4 - Real.pi) * v.1.imK - t / 8 * v.2.1 0⟩,
    ![-(t / 8) * v.1.imK, t / 8 * v.1.re + 2 * Real.pi * v.2.1 1,
      t / 8 * v.1.imI + 2 * Real.pi * v.2.1 2],
    t / 4 * v.1.imJ)

/-- The real part of the spinor of the part of order zero. -/
theorem halfTurnModel_re (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnModel t v).1.re = (4 - Real.pi) * v.1.re + t / 8 * v.2.1 1 :=
  rfl

/-- The first imaginary part of the spinor of the part of order zero. -/
theorem halfTurnModel_imI (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnModel t v).1.imI = (-4 - Real.pi) * v.1.imI + t / 8 * v.2.1 2 :=
  rfl

/-- The second imaginary part of the spinor of the part of order zero. -/
theorem halfTurnModel_imJ (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnModel t v).1.imJ = (4 - Real.pi) * v.1.imJ + t / 4 * v.2.2 :=
  rfl

/-- The third imaginary part of the spinor of the part of order zero. -/
theorem halfTurnModel_imK (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnModel t v).1.imK = (-4 - Real.pi) * v.1.imK - t / 8 * v.2.1 0 :=
  rfl

/-- The one-form of the part of order zero. -/
theorem halfTurnModel_form (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnModel t v).2.1 = ![-(t / 8) * v.1.imK, t / 8 * v.1.re + 2 * Real.pi * v.2.1 1,
      t / 8 * v.1.imI + 2 * Real.pi * v.2.1 2] :=
  rfl

/-- The function of the part of order zero. -/
theorem halfTurnModel_fn (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (halfTurnModel t v).2.2 = t / 4 * v.1.imJ :=
  rfl

/-- The pointwise operator. -/
theorem linearizationSymbol_halfTurnFrame (Q : HalfTurn) (t : ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol isLocalFrameOn_frame (frame 1) Q ((t / 4) • (1 : ℍ[ℝ])) ![0, 8, 0] J =
      halfTurnModel t J.1 + ∑ i, torusPrincipal (Pi.single i 1) (J.2 i) := by
  have hd := direction_halfTurnFrame_one
  have hfd : ∀ i, frameDeriv frame i
      (fun _ : HalfTurn => imQ (Pi.single 1 1 : Fin 3 → ℝ)) Q = 0 := by
    intro i
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hd, hfd,
      spinCoeff_halfTurnFrame, clifford, spinorSMul, Fin.sum_univ_three, torusPrincipal,
      Prod.fst_add]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, halfTurnModel_re, halfTurnModel_imI,
      halfTurnModel_imJ, halfTurnModel_imK] <;> ring
  · funext k
    simp only [linearizationSymbol, linearizationForm, hd, halfTurnModel_form, torusPrincipal,
      Prod.snd_add, Prod.fst_add, Pi.add_apply, Fin.sum_univ_three]
    fin_cases k <;>
    simp [structureFunction_frame, structureConst, twistDeriv, quadraticPolar_eq,
      spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · simp [linearizationSymbol, linearizationFunction, hd, frameDivergence_frame,
      halfTurnModel_fn, torusPrincipal, Fin.sum_univ_three, spinorInner, spinorSMul, imQ_re,
      imQ_imI, imQ_imJ, imQ_imK]
    ring

/-- The part of order zero as a linear map. -/
def halfTurnModelLM (t : ℝ) :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ where
  toFun := halfTurnModel t
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext <;> simp only [Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
        Quaternion.imJ_add, Quaternion.imK_add, halfTurnModel_re, halfTurnModel_imI,
        halfTurnModel_imJ, halfTurnModel_imK, Pi.add_apply] <;> ring
    · funext k
      fin_cases k <;> simp [halfTurnModel_form] <;> ring
    · simp only [Prod.fst_add, Prod.snd_add, Quaternion.imJ_add, halfTurnModel_fn]
      ring
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul, Quaternion.imI_smul,
        Quaternion.imJ_smul, Quaternion.imK_smul, halfTurnModel_re, halfTurnModel_imI,
        halfTurnModel_imJ, halfTurnModel_imK, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        <;> ring
    · funext k
      fin_cases k <;> simp [halfTurnModel_form] <;> ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Quaternion.imJ_smul, halfTurnModel_fn,
        smul_eq_mul, RingHom.id_apply]
      ring

/-- The part of order zero as a continuous linear map. -/
def halfTurnModelCLM (t : ℝ) :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap (halfTurnModelLM t)

/-- The pointwise operator of the half-turn manifold at the constant configuration with spinor
`t / 4` and gauge field `A₀ + 8 i θ¹`, as a continuous linear map on jets; it does not depend
on the point. -/
def halfTurnSymbolCLM (t : ℝ) :
    ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →L[ℝ]
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := linearizationSymbol isLocalFrameOn_frame (frame 1) (mk 0)
        ((t / 4) • (1 : ℍ[ℝ])) ![0, 8, 0]
      map_add' := linearizationSymbol_add _ _ _ _ _
      map_smul' := linearizationSymbol_smul _ _ _ _ _ }

/-- The continuous linear map `SeibergWitten.halfTurnSymbolCLM` is the part of order zero on
the value plus the principal part on the derivatives. -/
theorem halfTurnSymbolCLM_apply (t : ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    halfTurnSymbolCLM t J =
      halfTurnModel t J.1 + ∑ i, torusPrincipal (Pi.single i 1) (J.2 i) :=
  linearizationSymbol_halfTurnFrame (mk 0) t J

end SeibergWitten
