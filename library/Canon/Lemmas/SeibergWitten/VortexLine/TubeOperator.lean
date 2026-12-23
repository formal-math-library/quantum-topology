/-
The extended Hessian of the functional of Chern, Simons and Dirac in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Along
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable

/-!
# The linearised equations in a linear tube

We write the linearised Seiberg-Witten equations in a linear tube in terms of the pairs `(x, y)` of
`VortexLine.Basic`.

## Main definitions

* `SeibergWitten.VortexLine.pairEquiv`: pairs `(x, y)` are pairs of quaternions.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.tripleValue_linearizationSymbol`: the equations at
  zero.
* `SeibergWitten.VortexLine.tripleValue_linearizationCross`: the terms of order zero that depend on
  the connection and the spinor.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- The components of the quaternions of a pair `(x, y)`. -/
theorem pairValue_components (x y : EuclideanSpace ℂ (Fin 2)) :
    ((pairValue x y).fst.re = (y 0).re ∧ (pairValue x y).fst.imI = -(y 0).im ∧
      (pairValue x y).fst.imJ = -(x 0).re ∧ (pairValue x y).fst.imK = -(x 0).im) ∧
    (pairValue x y).snd.re = (y 1).re ∧ (pairValue x y).snd.imI = (y 1).im ∧
      (pairValue x y).snd.imJ = (x 1).re ∧ (pairValue x y).snd.imK = -(x 1).im :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem pair_ext {V W : SpinorPair} (h : V.fst = W.fst) (h' : V.snd = W.snd) : V = W :=
  (WithLp.ofLp_injective 2) (Prod.ext h h')

/-- Pairs of quaternions as pairs `(x, y)`. -/
def pairEquiv : (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃L[ℝ] SpinorPair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => pairValue v.1 v.2
      invFun := fun V => (firstPart V, !₂[⟨V.fst.re, -V.fst.imI⟩, ⟨V.snd.re, V.snd.imI⟩])
      map_add' := fun v w => pair_ext
        (by ext <;> simp [pairValue_components] <;> ring)
        (by ext <;> simp [pairValue_components]; ring)
      map_smul' := fun c v => pair_ext
        (by ext <;> simp [pairValue_components]) (by ext <;> simp [pairValue_components])
      left_inv := fun v => Prod.ext
        (by ext i; fin_cases i <;> apply Complex.ext <;> simp [firstPart, pairValue_components])
        (by ext i; fin_cases i <;> apply Complex.ext <;> simp [pairValue_components])
      right_inv := fun V => pair_ext
        (by ext <;> simp [firstPart, pairValue_components])
        (by ext <;> simp [firstPart, pairValue_components]) }

theorem pairEquiv_apply (v : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :
    pairEquiv v = pairValue v.1 v.2 := rfl

/-- Derivatives of functions in lengths `ρ⁻¹`. -/
theorem fderiv_scaled {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → ℂ → V}
    {ρ : ℝ} {p : ℝ × ℂ} (hρ : ρ ≠ 0)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℂ => f p.1 (ρ * p.2)) p) :
    DifferentiableAt ℝ (f p.1) (ρ * p.2) ∧ ∀ (s : ℝ) (z : ℂ),
      fderiv ℝ (fun p : ℝ × ℂ => f p.1 (ρ * p.2)) p (s, z) =
        s • deriv (fun t => f t (ρ * p.2)) p.1 + ρ • fderiv ℝ (f p.1) (ρ * p.2) z := by
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have h1 : HasDerivAt (fun t => f t (ρ * p.2)) _ p.1 := hf.hasFDerivAt.comp_hasDerivAt p.1
    (f := fun t => (t, p.2)) ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => f p.1 (ρ * p.2))
      (fderiv ℝ (fun p : ℝ × ℂ => f p.1 (ρ * p.2)) p) (p.1, (ρ : ℂ)⁻¹ * (ρ * p.2)) := by
    rw [inv_mul_cancel_left₀ hρ']
    exact hf.hasFDerivAt
  have h3 := (h2.comp (ρ * p.2 : ℂ) (f := fun w : ℂ => (p.1, (ρ : ℂ)⁻¹ * w))
    ((hasFDerivAt_const p.1 _).prodMk ((hasFDerivAt_id (𝕜 := ℝ) (ρ * p.2 : ℂ)).const_mul
      (ρ : ℂ)⁻¹))).congr_of_eventuallyEq (f₁ := f p.1)
        (Filter.Eventually.of_forall fun w => by simp [hρ'])
  refine ⟨h3.differentiableAt, fun s z => ?_⟩
  rw [h1.deriv, h3.fderiv, ← map_smul, ← map_smul]
  simp [← map_add, hρ']

theorem flow_ofReal_mul (ν ρ : ℝ) (μ z : ℂ) : flow ν μ (ρ * z) = ρ • flow ν μ z := by
  simp [flow]
  ring

theorem fderiv_coordinate {f : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (i : Fin 2) (v : ℂ) : fderiv ℝ (fun w => f w i) z v = fderiv ℝ f z v i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h.fderiv

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {p : ℝ × ℂ}

/-- **The linearised equations at zero** in terms of pairs `(x, y)`. -/
theorem LinearTube.IsAdapted.tripleValue_linearizationSymbol (hT : T.IsAdapted he u v b)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius)
    (x y : EuclideanSpace ℂ (Fin 2)) (x' y' : Fin 3 → EuclideanSpace ℂ (Fin 2)) :
    tripleValue (linearizationSymbol he u (T p) 0 0
        (valueTriple (pairValue x y), fun k => valueTriple (pairValue (x' k) (y' k)))) =
      pairValue !₂[I * (x' 0 0 - I * T.rotation p.1 * x 0 + T.shear p.1 * conj (x 0)) -
            (y' 1 0 + I * y' 2 0),
          I * x' 0 1 - (y' 1 1 - I * y' 2 1) - T.rotation p.1 / 2 * x 1]
        !₂[x' 1 0 - I * x' 2 0 - I * y' 0 0,
          x' 1 1 + I * x' 2 1 - I * y' 0 1 - T.rotation p.1 / 2 * y 1] := by
  have h1 := LinearTube.frameDeriv_eq_zero (f := fun y => imQ (direction he u y))
    ((imQCLM.contMDiff.comp hn).mdifferentiableAt (by simp))
    (fun p hp => congrArg imQ (hT.direction_eq p hp)) hp
  have h2 (k : Fin 3) : (spinCoeff he k (T p)).re = 0 ∧
      (spinCoeff he k (T p)).imI = frameLeviCivitaCoeff he k 1 2 (T p) ∧
      (spinCoeff he k (T p)).imJ = frameLeviCivitaCoeff he k 2 0 (T p) ∧
      (spinCoeff he k (T p)).imK = frameLeviCivitaCoeff he k 0 1 (T p) := ⟨rfl, rfl, rfl, rfl⟩
  refine pair_ext ?_ ?_
  · ext <;> simp [linearizationSymbol, linearizationForm, linearizationFunction,
      tripleValue_apply, valueTriple_apply, pairValue_components,
      LinearTube.structureFunction_apply hp, imQ_re, imQ_imI, imQ_imJ, imQ_imK, frameDivergence,
      Fin.sum_univ_three, flow, quadraticPolar_im, spinorInner, spinorSMul, clifford]
    all_goals ring
  · ext <;> simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, h2,
      frameLeviCivitaCoeff, h1, pairValue_components, tripleValue_apply, valueTriple_apply,
      LinearTube.structureFunction_apply hp, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Fin.sum_univ_three,
      flow, spinorSMul, clifford]
    all_goals ring

/-- **The terms of order zero** of the linearised equations at a pair `(x, y)` without
multiplier. -/
theorem tripleValue_linearizationCross (x y x' y' : EuclideanSpace ℂ (Fin 2)) (hy : (y 0).re = 0) :
    tripleValue (linearizationCross ![-1, 0, 0] (tripleToPair (valueTriple (pairValue x y)))
        (valueTriple (pairValue x' y'))) =
      pairValue !₂[I * (conj (x 1) * y' 1 + conj (x' 1) * y 1),
          I * (conj (x 0) * y' 1 + conj (x' 0) * y 1 - y' 0 * x 1 - y 0 * x' 1)]
        !₂[I * (conj (x 1) * x' 1 - y 1 * conj (y' 1)),
          -(I * (x 0 * x' 1 + x' 0 * x 1 + conj (y 0) * y' 1 + conj (y' 0) * y 1))] := by
  rw [linearizationCross_apply]
  refine pair_ext ?_ ?_
  · ext <;> simp [linearizationCrossFun, tripleValue_apply, valueTriple_apply, pairValue_components,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK, quadraticPolar_im, spinorInner, spinorSMul, clifford]
    all_goals ring
  · ext <;> simp [linearizationCrossFun, tripleValue_apply, valueTriple_apply, pairValue_components,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, clifford, hy]
    all_goals ring

end SeibergWitten.VortexLine
