/-
The pointwise linearised Seiberg-Witten operator and Sobolev jets on the flat cube.
-/
import Canon.Lemmas.Manifold.CubeFrame
import Canon.Lemmas.SeibergWitten.CubeConfiguration
import Canon.Lemmas.SeibergWitten.CubeLinearization.Basic
import Canon.Lemmas.SeibergWitten.LinearizationSymbol

/-!
# The linearised operator on the flat cube

Pointwise computations for the linearised Seiberg-Witten operator on the flat cube
`Manifold.cubeFrame`, and explicit elements of the Sobolev space `L²_1` of the flat cube.

* `Manifold.sobolevJetOf`: the element of `L²_1` of a square integrable function with square
  integrable weak derivatives; `Manifold.frameSobolevJets_eq_zero_of_fst_ae_eq_zero`: an element of
  `L²_1` is determined by its function.
* `Manifold.cubeConstJet p`: the constant function `p` on the flat cube.
* `Manifold.cubePhaseJet k L`: the function `L ∘ γ` for the phase `γ = exp (i k θ)`,
  `θ = arctan (x 0)`; with `L = Manifold.phaseMap p q` this is the wave
  `cos (k θ) • p + sin (k θ) • q`.
* `SeibergWitten.linearizationSymbol_cubeFrame`: the pointwise operator on the flat cube is the
  one of flat space, and three families of waves on which it acts as a scalar.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The constant element of the Sobolev space `L²_1` of the flat cube with value `p`: the class
of the constant function `p`, with vanishing derivatives. -/
def cubeConstJet (p : V) : ↥(frameSobolevJets V isLocalFrameOn_cubeFrame) :=
  sobolevJetOf isLocalFrameOn_cubeFrame (fun _ => (p, 0)) (memLp_const _)
    fun i => isWeakFrameDeriv_cubeFrame_const p i

/-- The constant element of `L²_1` of the flat cube takes its value almost everywhere. -/
theorem cubeConstJet_ae (p : V) :
    ∀ᵐ x ∂frameVolume cubeFrame, (cubeConstJet p).1 x = (p, 0) :=
  sobolevJetOf_ae _ _ _ _

/-- The real linear map taking a complex number `z` to the jet `(L z, (L (i k z), 0, 0))`: the
value and the derivatives along the frame of the flat cube of `L ∘ γ` at a point where the phase
`γ = exp (i k θ)` has the value `z`. -/
def phaseJetMap (k : ℝ) (L : ℂ →L[ℝ] V) : ℂ →L[ℝ] V × (Fin 3 → V) :=
  L.prod ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => V) 0).comp
    (L.comp (ContinuousLinearMap.mul ℝ ℂ (k * Complex.I))))

/-- The phase `exp (i k θ)` of the flat cube is square integrable. -/
theorem memLp_cubePhase (k : ℝ) : MemLp (cubePhase k) 2 (frameVolume cubeFrame) :=
  MemLp.of_bound (contDiff_cubePhase k).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_cubePhase k x).le)

/-- The element of the Sobolev space `L²_1` of the flat cube given by the function `L ∘ γ`, for
the phase `γ = exp (i k θ)`, `θ = arctan (x 0)`, and a real linear map `L`, with its
derivatives `L (i k γ), 0, 0` along the frame. -/
def cubePhaseJet (k : ℝ) (L : ℂ →L[ℝ] V) : ↥(frameSobolevJets V isLocalFrameOn_cubeFrame) :=
  sobolevJetOf isLocalFrameOn_cubeFrame (fun x => phaseJetMap k L (cubePhase k x))
    ((phaseJetMap k L).comp_memLp' (memLp_cubePhase k)) fun i => by
      have h := (isWeakFrameDeriv_cubeFrame
        ((contDiff_cubePhase k).of_le (by simp) : ContDiff ℝ 1 (cubePhase k)) i).clm_comp L
      refine h.congr (ae_of_all _ fun x => rfl) (ae_of_all _ fun x => ?_)
      beta_reduce
      by_cases hi : i = 0
      · subst hi
        rw [frameDeriv_cubePhase_zero]
        simp [phaseJetMap]
      · rw [frameDeriv_cubePhase_of_ne_zero k hi]
        simp [phaseJetMap, hi]

/-- The element `Manifold.cubePhaseJet k L` of `L²_1` is the class of the function
`x ↦ (L (γ x), (L (i k γ x), 0, 0))`, for the phase `γ = exp (i k θ)`. -/
theorem cubePhaseJet_ae (k : ℝ) (L : ℂ →L[ℝ] V) :
    ∀ᵐ x ∂frameVolume cubeFrame, (cubePhaseJet k L).1 x =
      (L (cubePhase k x), Pi.single 0 (L (k * Complex.I * cubePhase k x))) :=
  sobolevJetOf_ae _ _ _ _

/-- The real linear map `z ↦ Re z • p + Im z • q` from the complex numbers to `V`.  Composed with
the phase `exp (i k θ)` it gives the wave `cos (k θ) • p + sin (k θ) • q`. -/
def phaseMap (p q : V) : ℂ →L[ℝ] V :=
  Complex.reCLM.smulRight p + Complex.imCLM.smulRight q

omit [CompleteSpace V] in
/-- The value of `Manifold.phaseMap p q`. -/
theorem phaseMap_apply (p q : V) (z : ℂ) : phaseMap p q z = z.re • p + z.im • q := rfl

omit [CompleteSpace V] in
/-- The value of `Manifold.phaseMap p q` on `i k z`. -/
theorem phaseMap_mul_I (p q : V) (k : ℝ) (z : ℂ) :
    phaseMap p q (k * Complex.I * z) = (-(k * z.im)) • p + (k * z.re) • q := by
  simp [phaseMap_apply]

end Manifold

namespace SeibergWitten

/-- The direction of the third field of the flat cube is constant. -/
theorem direction_cubeFrame_two :
    direction isLocalFrameOn_cubeFrame (cubeFrame 2) = fun _ => Pi.single 2 1 := by
  have hc : ∀ (i : Fin 3) (y : Fin 3 → ℝ),
      isLocalFrameOn_cubeFrame.coeff i y (cubeFrame 2 y) = if 2 = i then 1 else 0 :=
    fun i y => isLocalFrameOn_cubeFrame.coeff_self (mem_univ y) i 2
  funext y i
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : (2 : Fin 3) = i
  · subst h
    simp
  · have h' : i ≠ 2 := fun h' => h h'.symm
    simp [h, h']

/-- The spin connection of the flat cube vanishes. -/
theorem spinCoeff_cubeFrame (i : Fin 3) (x : Fin 3 → ℝ) :
    spinCoeff isLocalFrameOn_cubeFrame i x = 0 := by
  ext <;> simp [spinCoeff, frameLeviCivitaCoeff, structureFunction_cubeFrame]

/-- On the flat cube, with the spin-c structure of the third field of the frame, the linearised
operator of the configuration with values `ψ` and `A₀ + i a` at `x` is given on the jet of
`(φ, b, f)` by the formula of flat space: the triple of `D_A φ + (1/2) c(i b) ψ - (i f) ψ`, of
`q(ψ, φ) / i - curl b + 2 grad f` and of `-2 div b - Im ⟨φ, ψ⟩`. -/
theorem linearizationSymbol_cubeFrame (x : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol isLocalFrameOn_cubeFrame (cubeFrame 2) x ψ a J =
      (∑ i, imQ (Pi.single i 1) * ((J.2 i).1 - (a i / 2) • (J.1.1 * imQ (Pi.single 2 1)))
          - (1 / 2 : ℝ) • (imQ J.1.2.1 * ψ * imQ (Pi.single 2 1))
          + J.1.2.2 • (ψ * imQ (Pi.single 2 1)),
        fun k => (quadraticPolar (Pi.single 2 1) ψ J.1.1 (Pi.single k 1)).im
          - ((J.2 (k + 1)).2.1 (k + 2) - (J.2 (k + 2)).2.1 (k + 1)) + 2 * (J.2 k).2.2,
        -2 * ∑ i, (J.2 i).2.1 i - (spinorInner (Pi.single 2 1) J.1.1 ψ).im) := by
  have hd := direction_cubeFrame_two
  have hfd : ∀ i, frameDeriv cubeFrame i
      (fun _ : Fin 3 → ℝ => imQ (Pi.single 2 1 : Fin 3 → ℝ)) x = 0 := by
    intro i
    rw [frameDeriv_cubeFrame]
    simp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hd, hfd,
      spinCoeff_cubeFrame, clifford, spinorSMul, Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp [linearizationSymbol, linearizationForm, hd, structureFunction_cubeFrame]
  · simp [linearizationSymbol, linearizationFunction, hd, frameDivergence_cubeFrame]

/-- On the flat cube, for a configuration with vanishing spinor, the operator takes the jet with
value `Re z • (0, e⁰, 0) + Im z • (0, 0, 1)` and derivative along the first field the same
expression in `i k z` to `2 k` times the value: the pointwise form of the fact that
`(0, cos (k θ) e⁰, sin (k θ))` is an eigenvector for `2 k`, by `2 d(sin (k θ)) = 2 k cos (k θ) e⁰`
and `2 d^*(cos (k θ) e⁰) = 2 k sin (k θ)`. -/
theorem linearizationSymbol_cubeFrame_gradWave (x : Fin 3 → ℝ) (a : Fin 3 → ℝ) (k : ℝ) (z : ℂ) :
    linearizationSymbol isLocalFrameOn_cubeFrame (cubeFrame 2) x 0 a
      (phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1) z,
        Pi.single 0 (phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1)
          (k * Complex.I * z))) =
      (2 * k) • phaseMap ((0, Pi.single 0 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, 0, 1) z := by
  rw [linearizationSymbol_cubeFrame, phaseMap_mul_I, phaseMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Fin.sum_univ_three, Pi.single_apply]
  · funext j
    fin_cases j <;> simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford]
    ring
  · simp [Fin.sum_univ_three, Pi.single_apply, spinorInner, spinorSMul]
    ring

/-- On the flat cube, for a configuration with vanishing spinor, the operator takes the jet with
value `Re z • (0, e¹, 0) + Im z • (0, e², 0)` and derivative along the first field the same
expression in `i k z` to `k` times the value: the pointwise form of the fact that the one-form
`cos (k θ) e¹ + sin (k θ) e²` is an eigenvector of `-∗d` for `k` and is coclosed. -/
theorem linearizationSymbol_cubeFrame_curlWave (x : Fin 3 → ℝ) (a : Fin 3 → ℝ) (k : ℝ) (z : ℂ) :
    linearizationSymbol isLocalFrameOn_cubeFrame (cubeFrame 2) x 0 a
      (phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, Pi.single 2 1, 0) z,
        Pi.single 0 (phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
          (0, Pi.single 2 1, 0) (k * Complex.I * z))) =
      k • phaseMap ((0, Pi.single 1 1, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (0, Pi.single 2 1, 0) z := by
  rw [linearizationSymbol_cubeFrame, phaseMap_mul_I, phaseMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Fin.sum_univ_three, Pi.single_apply]
  · funext j
    fin_cases j <;> simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford]
  · simp [Fin.sum_univ_three, Pi.single_apply, spinorInner, spinorSMul]

/-- On the flat cube, for the configuration with vanishing spinor and the base gauge field, the
operator takes the jet with value `Re z • (1, 0, 0) - Im z • (i, 0, 0)` and derivative along the
first field the same expression in `i k z` to `k` times the value: the pointwise form of the
fact that the spinor `cos (k θ) - sin (k θ) i` is an eigenvector of the Dirac operator for
`k`. -/
theorem linearizationSymbol_cubeFrame_spinorWave (x : Fin 3 → ℝ) (k : ℝ) (z : ℂ) :
    linearizationSymbol isLocalFrameOn_cubeFrame (cubeFrame 2) x 0 0
      (phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0) z,
        Pi.single 0 (phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0)
          (k * Complex.I * z))) =
      k • phaseMap ((1, 0, 0) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (-imQ (Pi.single 0 1), 0, 0) z := by
  rw [linearizationSymbol_cubeFrame, phaseMap_mul_I, phaseMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · funext j
    fin_cases j <;> simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford]
  · simp [Fin.sum_univ_three, Pi.single_apply, spinorInner, spinorSMul]

end SeibergWitten
