/-
The pointwise linearised Seiberg-Witten operator and Sobolev jets on the flat three-torus.
-/
import Canon.Lemmas.Manifold.TorusCoefficients
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The linearised operator on the flat torus

Explicit elements of the Sobolev space `L²_1` of the flat torus `ℝᵈ / ℤᵈ` with its coordinate
frame `Manifold.FlatTorus.torusFrame`, a closed manifold, and pointwise computations for the
linearised Seiberg-Witten operator on the flat three-torus.

* `Manifold.FlatTorus.torusJet F hF`: the element of `L²_1` of a continuously differentiable
  function with its derivatives; `Manifold.FlatTorus.torusConstJet p`: the constant function `p`.
* `Manifold.FlatTorus.torusPhaseJet n L`: the function `L ∘ γ` for the character `γ` of the
  torus with frequency `n`, `Manifold.FlatTorus.torusPhase n`.
* `SeibergWitten.linearizationSymbol_torusFrame`: the pointwise operator on the flat three-torus
  is the one of flat space.
* `SeibergWitten.torusPotential`, `SeibergWitten.torusPrincipal`: the part of order zero of the
  operator and its principal part on a Fourier mode;
  `SeibergWitten.eq_zero_of_torusPotential_add_torusPrincipal`: at a constant real spinor `t`,
  `|t| ≤ 1`, the modes of non-zero frequency carry no eigenvalue in `[-2, 2]`.
* `SeibergWitten.tripleBasis`, `SeibergWitten.torusPotentialEnd_tripleBasis`: the part of order
  zero at the constant spinor `t` is diagonal with eigenvalues `± t / 2` (three times each) and
  `± t`.
* `SeibergWitten.exists_eq_torusConstJet_of_linearizationSymbol_eq_smul`: the elements of `L²_1`
  on which the operator at the constant spinor `t`, `|t| ≤ 1`, acts as a number `μ`, `|μ| ≤ 2`,
  are constant.
* `SeibergWitten.tripleDot`, `SeibergWitten.tripleDotCLM`: the Euclidean scalar product of
  triples, for which the principal part is antisymmetric.
* `SpectralFlow.isSpectralFlow_of_eigenspace_eq_map`: the spectral flow of a family of partially
  defined operators whose eigenvectors for small eigenvalues come from a finite diagonal family.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The element of the Sobolev space `L²_1` of the flat torus given by a function whose pull-back
to `ℝᵈ` is continuously differentiable, with its derivatives along the coordinate fields. -/
def torusJet (F : FlatTorus d → V) (hF : ContDiff ℝ 1 (F ∘ proj)) :
    ↥(frameSobolevJets V (isLocalFrameOn_torusFrame (d := d))) :=
  sobolevJetOf isLocalFrameOn_torusFrame (fun q => (F q, fun i => frameDeriv torusFrame i F q))
    (by
      rw [frameVolume_torusFrame_eq_haar]
      exact memLp_haar_of_continuous ((isQuotientMap_proj.continuous_iff.2 hF.continuous).prodMk
        (continuous_pi fun i => continuous_frameDeriv_torusFrame hF i)) 2)
    fun i => isWeakFrameDeriv_torusFrame hF i

/-- The element of `L²_1` of a continuously differentiable function takes the values of the
function and of its derivatives almost everywhere. -/
theorem torusJet_ae (F : FlatTorus d → V) (hF : ContDiff ℝ 1 (F ∘ proj)) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := d)),
      (torusJet F hF).1 q = (F q, fun i => frameDeriv torusFrame i F q) :=
  sobolevJetOf_ae _ _ _ _

/-- The constant function `p`, as an element of the Sobolev space `L²_1` of the flat torus. -/
def torusConstJet (p : V) : ↥(frameSobolevJets V (isLocalFrameOn_torusFrame (d := d))) :=
  torusJet (fun _ => p) contDiff_const

/-- The constant element of `L²_1` of the flat torus takes its value almost everywhere. -/
theorem torusConstJet_ae (p : V) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := d)), (torusConstJet (d := d) p).1 q = (p, 0) := by
  filter_upwards [torusJet_ae (fun _ : FlatTorus d => p) contDiff_const] with q hq
  rw [torusConstJet, hq]
  refine Prod.ext rfl (funext fun i => ?_)
  exact frameDeriv_torusFrame_const i p q

/-- The element of the Sobolev space `L²_1` of the flat torus given by the function `L ∘ γ`, for
the character `γ` with frequency `n` and a real linear map `L`, with its derivatives. -/
def torusPhaseJet (n : Fin d → ℤ) (L : ℂ →L[ℝ] V) :
    ↥(frameSobolevJets V (isLocalFrameOn_torusFrame (d := d))) :=
  torusJet (fun q => L (torusPhase n q)) (L.contDiff.comp ((contDiff_torusPhase n).of_le (by simp)))

/-- The element `Manifold.FlatTorus.torusPhaseJet n L` takes almost everywhere the values
`L (γ q)`, with derivative `L (2 π i (n i) γ q)` along the `i`-th coordinate field. -/
theorem torusPhaseJet_ae (n : Fin d → ℤ) (L : ℂ →L[ℝ] V) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := d)), (torusPhaseJet n L).1 q =
      (L (torusPhase n q),
        fun i => L ((2 * Real.pi * (n i) * Complex.I) * torusPhase n q)) := by
  filter_upwards [torusJet_ae (fun q => L (torusPhase n q))
    (L.contDiff.comp ((contDiff_torusPhase n).of_le (by simp)))] with q hq
  rw [torusPhaseJet, hq]
  refine Prod.ext rfl (funext fun i => ?_)
  change frameDeriv torusFrame i (fun q => L (torusPhase n q)) q = _
  rw [frameDeriv_torusFrame_clm_comp L ((contDiff_torusPhase n).of_le (by simp)),
    frameDeriv_torusPhase]

/-- For a frequency along one coordinate, `n = m` times the `j`-th basis vector, the element
`Manifold.FlatTorus.torusPhaseJet n L` has derivative `L (i k γ)`, `k = 2 π m`, along the `j`-th
coordinate field and vanishing derivatives along the others. -/
theorem torusPhaseJet_single_ae (j : Fin d) (m : ℤ) (L : ℂ →L[ℝ] V) :
    ∀ᵐ q ∂frameVolume (torusFrame (d := d)), (torusPhaseJet (Pi.single j m) L).1 q =
      (L (torusPhase (Pi.single j m) q),
        Pi.single j (L (((2 * Real.pi * m : ℝ) : ℂ) * Complex.I *
          torusPhase (Pi.single j m) q))) := by
  filter_upwards [torusPhaseJet_ae (Pi.single j m) L] with q hq
  rw [hq]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i = j
  · subst hi
    simp only [Pi.single_eq_same]
    congr 1
    push_cast
    ring
  · simp [Pi.single_eq_of_ne hi]

end FlatTorus

end Manifold

namespace SeibergWitten

open Manifold.FlatTorus

/-- The direction of the third coordinate field of the flat three-torus is constant. -/
theorem direction_torusFrame_two :
    direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) = fun _ => Pi.single 2 1 := by
  have hc : ∀ (i : Fin 3) (y : FlatTorus 3),
      (isLocalFrameOn_torusFrame (d := 3)).coeff i y (torusFrame 2 y) = if 2 = i then 1 else 0 :=
    fun i y => (isLocalFrameOn_torusFrame (d := 3)).coeff_self (mem_univ y) i 2
  funext y i
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : (2 : Fin 3) = i
  · subst h
    simp
  · have h' : i ≠ 2 := fun h' => h h'.symm
    simp [h, h']

/-- The spin connection of the flat three-torus vanishes. -/
theorem spinCoeff_torusFrame (i : Fin 3) (q : FlatTorus 3) :
    spinCoeff (isLocalFrameOn_torusFrame (d := 3)) i q = 0 := by
  ext <;> simp [spinCoeff, frameLeviCivitaCoeff, structureFunction_torusFrame]

/-- On the flat three-torus, with the spin-c structure of the third coordinate field, the
linearised operator of the configuration with values `ψ` and `A₀ + i a` at `q` is given on the
jet of `(φ, b, f)` by the formula of flat space: the triple of
`D_A φ + (1/2) c(i b) ψ - (i f) ψ`, of `q(ψ, φ) / i - curl b + 2 grad f` and of
`-2 div b - Im ⟨φ, ψ⟩`. -/
theorem linearizationSymbol_torusFrame (q : FlatTorus 3) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q ψ a J =
      (∑ i, imQ (Pi.single i 1) * ((J.2 i).1 - (a i / 2) • (J.1.1 * imQ (Pi.single 2 1)))
          - (1 / 2 : ℝ) • (imQ J.1.2.1 * ψ * imQ (Pi.single 2 1))
          + J.1.2.2 • (ψ * imQ (Pi.single 2 1)),
        fun k => (quadraticPolar (Pi.single 2 1) ψ J.1.1 (Pi.single k 1)).im
          - ((J.2 (k + 1)).2.1 (k + 2) - (J.2 (k + 2)).2.1 (k + 1)) + 2 * (J.2 k).2.2,
        -2 * ∑ i, (J.2 i).2.1 i - (spinorInner (Pi.single 2 1) J.1.1 ψ).im) := by
  have hd := direction_torusFrame_two
  have hfd : ∀ i, frameDeriv (torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => imQ (Pi.single 2 1 : Fin 3 → ℝ)) q = 0 :=
    fun i => frameDeriv_torusFrame_const i _ q
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, hd, hfd,
      spinCoeff_torusFrame, clifford, spinorSMul, Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp [linearizationSymbol, linearizationForm, hd, structureFunction_torusFrame]
  · simp [linearizationSymbol, linearizationFunction, hd, frameDivergence_torusFrame]

/-- The pointwise linearised operators of the flat three-torus and of the flat cube are given by
the same formula, the one of flat space. -/
theorem linearizationSymbol_torusFrame_eq_cubeFrame (q : FlatTorus 3) (x : Fin 3 → ℝ) (ψ : ℍ[ℝ])
    (a : Fin 3 → ℝ) (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q ψ a J =
      linearizationSymbol isLocalFrameOn_cubeFrame (cubeFrame 2) x ψ a J := by
  rw [linearizationSymbol_torusFrame, linearizationSymbol_cubeFrame]

/-- The principal part of the linearised operator on the flat three-torus, with the derivatives
replaced by multiplication with the numbers `c i`: the triple `(φ, b, f)` goes to
`(c · φ, -c × b + 2 f c, -2 c · b)`, for Clifford multiplication, the vector product and the
scalar product with the vector `c`. -/
def torusPrincipal (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (imQ c * v.1,
    fun k => -(c (k + 1) * v.2.1 (k + 2) - c (k + 2) * v.2.1 (k + 1)) + 2 * (c k * v.2.2),
    -2 * ∑ i, c i * v.2.1 i)

/-- The part of order zero of the linearised operator on the flat three-torus at a configuration
with spinor `ψ` and the base gauge field: the triple `(φ, b, f)` goes to
`((1/2) c(i b) ψ - (i f) ψ, q(ψ, φ) / i, -Im ⟨φ, ψ⟩)`. -/
def torusPotential (ψ : ℍ[ℝ]) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (-((1 / 2 : ℝ) • (imQ v.2.1 * ψ * imQ (Pi.single 2 1))) + v.2.2 • (ψ * imQ (Pi.single 2 1)),
    fun k => (quadraticPolar (Pi.single 2 1) ψ v.1 (Pi.single k 1)).im,
    -(spinorInner (Pi.single 2 1) v.1 ψ).im)

/-- On the flat three-torus the pointwise operator of a configuration with spinor `ψ` and the
base gauge field takes a jet with value `p` and derivatives `c i • v` to the sum of the part of
order zero on `p` and of the principal part on `v`. -/
theorem linearizationSymbol_torusFrame_smul (q : FlatTorus 3) (ψ : ℍ[ℝ]) (c : Fin 3 → ℝ)
    (p v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q ψ 0
        (p, fun i => c i • v) = torusPotential ψ p + torusPrincipal c v := by
  rw [linearizationSymbol_torusFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [torusPotential, torusPrincipal, Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp only [torusPotential, torusPrincipal]
    simp
    ring
  · simp only [torusPotential, torusPrincipal]
    simp
    ring

/-- The Euclidean square norm of a triple `(φ, b, f)`. -/
def tripleNormSq (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℝ :=
  v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2 + v.2.1 0 ^ 2 + v.2.1 1 ^ 2 +
    v.2.1 2 ^ 2 + v.2.2 ^ 2

/-- The principal part with the vector `c` increases the Euclidean square norm by at least the
factor `|c|²`. -/
theorem tripleNormSq_torusPrincipal (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (torusPrincipal c v) =
      (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * tripleNormSq v +
        3 * (c 0 * v.2.1 0 + c 1 * v.2.1 1 + c 2 * v.2.1 2) ^ 2 +
        3 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * v.2.2 ^ 2 := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [tripleNormSq, torusPrincipal, Fin.sum_univ_three, h01, h02, h11, h12, h21, h22,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, imQ_re,
    imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The part of order zero at the constant spinor `t`, a real multiple of the quaternion `1`, in
coordinates: it exchanges the spinor with the pair of the one-form and the function. -/
theorem torusPotential_smul_one (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusPotential (t • (1 : ℍ[ℝ])) v =
      (⟨t * v.2.1 2 / 2, -(t * v.2.1 1 / 2), t * v.2.1 0 / 2, t * v.2.2⟩,
        ![t * v.1.imJ / 2, -(t * v.1.imI / 2), t * v.1.re / 2], t * v.1.imK) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [torusPotential]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · funext k
    simp only [torusPotential]
    fin_cases k <;>
      simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ,
        imQ_imK] <;> ring
  · simp only [torusPotential]
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The part of order zero at the constant spinor `t` does not increase the Euclidean square
norm by more than the factor `t²`. -/
theorem tripleNormSq_torusPotential_le (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (torusPotential (t • (1 : ℍ[ℝ])) v) ≤ t ^ 2 * tripleNormSq v := by
  rw [torusPotential_smul_one]
  simp only [tripleNormSq, Matrix.cons_val]
  have p1 := sq_nonneg (t * v.2.1 2)
  have p2 := sq_nonneg (t * v.2.1 1)
  have p3 := sq_nonneg (t * v.2.1 0)
  have p4 := sq_nonneg (t * v.1.imJ)
  have p5 := sq_nonneg (t * v.1.imI)
  have p6 := sq_nonneg (t * v.1.re)
  nlinarith

/-- The Euclidean square norm is non-negative. -/
theorem tripleNormSq_nonneg (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : 0 ≤ tripleNormSq v := by
  unfold tripleNormSq
  positivity

/-- A triple with vanishing Euclidean square norm is zero. -/
theorem eq_zero_of_tripleNormSq_eq_zero {v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (h : tripleNormSq v = 0) : v = 0 := by
  unfold tripleNormSq at h
  have p1 := sq_nonneg v.1.re
  have p2 := sq_nonneg v.1.imI
  have p3 := sq_nonneg v.1.imJ
  have p4 := sq_nonneg v.1.imK
  have p5 := sq_nonneg (v.2.1 0)
  have p6 := sq_nonneg (v.2.1 1)
  have p7 := sq_nonneg (v.2.1 2)
  have p8 := sq_nonneg v.2.2
  have hsq : ∀ a : ℝ, a ^ 2 ≤ 0 → a = 0 := fun a ha =>
    pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm ha (sq_nonneg a))
  have h1 : v.1.re = 0 := hsq _ (by linarith)
  have h2 : v.1.imI = 0 := hsq _ (by linarith)
  have h3 : v.1.imJ = 0 := hsq _ (by linarith)
  have h4 : v.1.imK = 0 := hsq _ (by linarith)
  have h5 : v.2.1 0 = 0 := hsq _ (by linarith)
  have h6 : v.2.1 1 = 0 := hsq _ (by linarith)
  have h7 : v.2.1 2 = 0 := hsq _ (by linarith)
  have h8 : v.2.2 = 0 := hsq _ (by linarith)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext <;> simp [h1, h2, h3, h4]
  · funext k
    fin_cases k <;> simp [h5, h6, h7]
  · exact h8

/-- The Euclidean square norm of a difference of a multiple: `|μ x - y|² ≤ 2 μ² |x|² + 2 |y|²`. -/
theorem tripleNormSq_smul_sub_le (μ : ℝ) (x y : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (μ • x - y) ≤ 2 * μ ^ 2 * tripleNormSq x + 2 * tripleNormSq y := by
  simp only [tripleNormSq, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [sq_nonneg (μ * x.1.re + y.1.re), sq_nonneg (μ * x.1.imI + y.1.imI),
    sq_nonneg (μ * x.1.imJ + y.1.imJ), sq_nonneg (μ * x.1.imK + y.1.imK),
    sq_nonneg (μ * x.2.1 0 + y.2.1 0), sq_nonneg (μ * x.2.1 1 + y.2.1 1),
    sq_nonneg (μ * x.2.1 2 + y.2.1 2), sq_nonneg (μ * x.2.2 + y.2.2)]

/-- The Euclidean square norm is even. -/
theorem tripleNormSq_neg (x : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : tripleNormSq (-x) = tripleNormSq x := by
  simp [tripleNormSq]

/-- The principal part is odd in the triple. -/
theorem torusPrincipal_neg (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusPrincipal c (-v) = -torusPrincipal c v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [torusPrincipal]
  · funext k
    simp [torusPrincipal]
    ring
  · simp [torusPrincipal, Finset.mul_sum]

/-- The principal part for the vector `0` vanishes. -/
theorem torusPrincipal_zero (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusPrincipal (0 : Fin 3 → ℝ) v = 0 := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [torusPrincipal, h0]
  · funext k
    simp [torusPrincipal]
  · simp [torusPrincipal]

/-- **No small eigenvalues at non-zero frequencies.**  If the vector `c` has square length at
least `39` (for instance `c = 2 π n` with `n` a non-zero integer vector), `|t| ≤ 1` and
`|μ| ≤ 2`, then the system `P x + N y = μ x`, `P y - N x = μ y` for the part of order zero `P`
at the spinor `t` and the principal part `N` with the vector `c` has only the zero solution. -/
theorem eq_zero_of_torusPotential_add_torusPrincipal {t μ : ℝ} (ht : |t| ≤ 1) (hμ : |μ| ≤ 2)
    {c : Fin 3 → ℝ} (hc : 39 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) {x y : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (h1 : torusPotential (t • (1 : ℍ[ℝ])) x + torusPrincipal c y = μ • x)
    (h2 : torusPotential (t • (1 : ℍ[ℝ])) y - torusPrincipal c x = μ • y) : x = 0 ∧ y = 0 := by
  have e1 : torusPrincipal c y = μ • x - torusPotential (t • (1 : ℍ[ℝ])) x :=
    eq_sub_of_add_eq' h1
  have e2 : torusPrincipal c x = -(μ • y - torusPotential (t • (1 : ℍ[ℝ])) y) := by
    rw [neg_sub, ← h2]
    abel
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.mp ht
    nlinarith
  have hμ2 : μ ^ 2 ≤ 4 := by
    have := abs_le.mp hμ
    nlinarith
  have qx := tripleNormSq_nonneg x
  have qy := tripleNormSq_nonneg y
  have a1 : 39 * tripleNormSq y ≤ tripleNormSq (torusPrincipal c y) := by
    rw [tripleNormSq_torusPrincipal]
    have p1 := sq_nonneg (c 0 * y.2.1 0 + c 1 * y.2.1 1 + c 2 * y.2.1 2)
    have p2 := sq_nonneg y.2.2
    nlinarith
  have a2 : 39 * tripleNormSq x ≤ tripleNormSq (torusPrincipal c x) := by
    rw [tripleNormSq_torusPrincipal]
    have p1 := sq_nonneg (c 0 * x.2.1 0 + c 1 * x.2.1 1 + c 2 * x.2.1 2)
    have p2 := sq_nonneg x.2.2
    nlinarith
  have b1 : tripleNormSq (torusPrincipal c y) ≤ 10 * tripleNormSq x := by
    rw [e1]
    have h3 := tripleNormSq_smul_sub_le μ x (torusPotential (t • (1 : ℍ[ℝ])) x)
    have h4 := tripleNormSq_torusPotential_le t x
    nlinarith
  have b2 : tripleNormSq (torusPrincipal c x) ≤ 10 * tripleNormSq y := by
    rw [e2, tripleNormSq_neg]
    have h3 := tripleNormSq_smul_sub_le μ y (torusPotential (t • (1 : ℍ[ℝ])) y)
    have h4 := tripleNormSq_torusPotential_le t y
    nlinarith
  exact ⟨eq_zero_of_tripleNormSq_eq_zero (by linarith),
    eq_zero_of_tripleNormSq_eq_zero (by linarith)⟩

/-- The vector `2 π n` for a non-zero integer vector `n` has square length at least `39`. -/
theorem le_sq_two_pi_mul (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    39 ≤ (2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hsum : (1 : ℤ) ≤ n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
    by_contra hcon
    have h0 := sq_nonneg (n 0)
    have h1 := sq_nonneg (n 1)
    have h2 := sq_nonneg (n 2)
    have e0 : n 0 ^ 2 = 0 := by omega
    have e1 : n 1 ^ 2 = 0 := by omega
    have e2 : n 2 ^ 2 = 0 := by omega
    apply hn
    funext j
    fin_cases j
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e0
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e1
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp e2
  have hsumR : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
    exact_mod_cast hsum
  nlinarith

/-- Coordinates of a triple `(φ, b, f)` adapted to the part of order zero of the operator at a
constant real spinor: half the sums and differences of the components which that part
exchanges. -/
def tripleCoord : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun v := ![(v.1.re + v.2.1 2) / 2, (v.1.re - v.2.1 2) / 2, (v.1.imI - v.2.1 1) / 2,
    (v.1.imI + v.2.1 1) / 2, (v.1.imJ + v.2.1 0) / 2, (v.1.imJ - v.2.1 0) / 2,
    (v.1.imK + v.2.2) / 2, (v.1.imK - v.2.2) / 2]
  invFun g := (⟨g 0 + g 1, g 2 + g 3, g 4 + g 5, g 6 + g 7⟩, ![g 4 - g 5, g 3 - g 2, g 0 - g 1],
    g 6 - g 7)
  map_add' v w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    funext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext <;> simp <;> ring
    · funext k
      fin_cases k <;> simp <;> ring
    · simp
      ring
  right_inv g := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The eigenvalues of the part of order zero of the operator at the constant spinor `t`: three
times `t / 2` and `-t / 2`, and once `t` and `-t`. -/
def torusPotentialEigenvalue (t : ℝ) : Fin 8 → ℝ :=
  ![t / 2, -(t / 2), t / 2, -(t / 2), t / 2, -(t / 2), t, -t]

/-- In the adapted coordinates the part of order zero at the constant spinor `t` is diagonal. -/
theorem tripleCoord_torusPotential (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (i : Fin 8) :
    tripleCoord (torusPotential (t • (1 : ℍ[ℝ])) v) i =
      torusPotentialEigenvalue t i * tripleCoord v i := by
  rw [torusPotential_smul_one]
  fin_cases i <;> simp [tripleCoord, torusPotentialEigenvalue] <;> ring

/-- The part of order zero of the operator at the constant spinor `t`, as an endomorphism of the
space of triples. -/
def torusPotentialEnd (t : ℝ) : Module.End ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun := torusPotential (t • (1 : ℍ[ℝ]))
  map_add' v w := by
    apply tripleCoord.injective
    funext i
    rw [map_add, Pi.add_apply, tripleCoord_torusPotential, tripleCoord_torusPotential,
      tripleCoord_torusPotential, map_add, Pi.add_apply, mul_add]
  map_smul' c v := by
    apply tripleCoord.injective
    funext i
    rw [RingHom.id_apply, map_smul, Pi.smul_apply, tripleCoord_torusPotential,
      tripleCoord_torusPotential, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- The value of the endomorphism. -/
theorem torusPotentialEnd_apply (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusPotentialEnd t v = torusPotential (t • (1 : ℍ[ℝ])) v := rfl

/-- The basis of the space of triples in which the part of order zero of the operator at a
constant real spinor is diagonal. -/
def tripleBasis : Module.Basis (Fin 8) ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :=
  Module.Basis.ofEquivFun tripleCoord

/-- The vectors of the basis are eigenvectors of the part of order zero at the constant spinor
`t`. -/
theorem torusPotentialEnd_tripleBasis (t : ℝ) (i : Fin 8) :
    torusPotentialEnd t (tripleBasis i) = torusPotentialEigenvalue t i • tripleBasis i := by
  apply tripleCoord.injective
  funext j
  rw [torusPotentialEnd_apply, tripleCoord_torusPotential, map_smul, Pi.smul_apply, smul_eq_mul]
  have hb : tripleCoord (tripleBasis i) = Pi.single i 1 := by
    rw [tripleBasis, Module.Basis.coe_ofEquivFun]
    exact tripleCoord.apply_symm_apply _
  rw [hb]
  by_cases hji : j = i
  · subst hji
    rfl
  · simp [Pi.single_eq_of_ne hji]

/-- The pointwise linearised operator of the flat three-torus at the values `ψ` and `A₀ + i a`
of a configuration, as a continuous linear map on jets; it does not depend on the point. -/
def torusSymbolCLM (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) →L[ℝ]
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
        (proj 0) ψ a
      map_add' := linearizationSymbol_add _ _ _ _ _
      map_smul' := linearizationSymbol_smul _ _ _ _ _ }

/-- The continuous linear map `SeibergWitten.torusSymbolCLM` is the pointwise operator at every
point of the torus. -/
theorem torusSymbolCLM_apply (q : FlatTorus 3) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    torusSymbolCLM ψ a J =
      linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q ψ a J := by
  rw [linearizationSymbol_torusFrame]
  exact linearizationSymbol_torusFrame (proj 0) ψ a J

/-- **Eigenvectors for small eigenvalues are constant.**  On the flat three-torus let `J` be an
element of `L²_1` on which the pointwise operator of the constant configuration with the real
spinor `t`, `|t| ≤ 1`, and the base gauge field acts almost everywhere as multiplication by
`μ`, `|μ| ≤ 2`.  Then `J` is a constant `p`, an eigenvector for `μ` of the part of order zero.
All Fourier modes of non-zero frequency vanish, since the principal part is large on them. -/
theorem exists_eq_torusConstJet_of_linearizationSymbol_eq_smul {t μ : ℝ} (ht : |t| ≤ 1)
    (hμ : |μ| ≤ 2)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3))))
    (h : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
      linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) 0 (J.1 q) = μ • (J.1 q).1) :
    ∃ p, torusPotential (t • (1 : ℍ[ℝ])) p = μ • p ∧ J = torusConstJet p := by
  have hae : ∀ {P : FlatTorus 3 → Prop},
      (∀ᵐ q ∂frameVolume (torusFrame (d := 3)), P q) ↔ ∀ᵐ q ∂haar 3, P q := by
    intro P
    rw [frameVolume_torusFrame_eq_haar]
  have hJ : MemLp (fun q => J.1 q) 2 (haar 3) := by
    have aux : ∀ f : FlatTorus 3 →
        (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
        MemLp f 2 (frameVolume (torusFrame (d := 3))) → MemLp f 2 (haar 3) := by
      intro f hf
      rwa [frameVolume_torusFrame_eq_haar] at hf
    exact aux _ (Lp.memLp J.1)
  have h' : ∀ᵐ q ∂haar 3, torusSymbolCLM (t • (1 : ℍ[ℝ])) 0 (J.1 q) = μ • (J.1 q).1 := by
    refine hae.1 ?_
    filter_upwards [h] with q hq
    rw [torusSymbolCLM_apply q, hq]
  have hF : MemLp (fun q => (J.1 q).1) 2 (haar 3) :=
    (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).comp_memLp' hJ
  have hcos1 : ∀ n : Fin 3 → ℤ, (cosCoeff n (fun q => J.1 q)).1 =
      cosCoeff n (fun q => (J.1 q).1) := fun n =>
    (cosCoeff_clm_comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) hJ n).symm
  have hsin1 : ∀ n : Fin 3 → ℤ, (sinCoeff n (fun q => J.1 q)).1 =
      sinCoeff n (fun q => (J.1 q).1) := fun n =>
    (sinCoeff_clm_comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) hJ n).symm
  have hcos2 : ∀ (n : Fin 3 → ℤ) (i : Fin 3), (cosCoeff n (fun q => J.1 q)).2 i =
      (2 * Real.pi * n i) • sinCoeff n (fun q => (J.1 q).1) := fun n i =>
    ((cosCoeff_clm_comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) hJ n).symm).trans
      (cosCoeff_of_isWeakFrameDeriv (J.2 i) n)
  have hsin2 : ∀ (n : Fin 3 → ℤ) (i : Fin 3), (sinCoeff n (fun q => J.1 q)).2 i =
      (2 * Real.pi * n i) • -cosCoeff n (fun q => (J.1 q).1) := fun n i =>
    (((sinCoeff_clm_comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) hJ n).symm).trans
      (sinCoeff_of_isWeakFrameDeriv (J.2 i) n)).trans (smul_neg _ _).symm
  have key1 : ∀ n : Fin 3 → ℤ,
      torusPotential (t • (1 : ℍ[ℝ])) (cosCoeff n (fun q => (J.1 q).1)) +
        torusPrincipal (fun i => 2 * Real.pi * n i) (sinCoeff n (fun q => (J.1 q).1)) =
      μ • cosCoeff n (fun q => (J.1 q).1) := by
    intro n
    have e1 := cosCoeff_clm_comp (torusSymbolCLM (t • (1 : ℍ[ℝ])) 0) hJ n
    rw [cosCoeff_congr_ae h' n, cosCoeff_smul] at e1
    have e2 : cosCoeff n (fun q => J.1 q) = (cosCoeff n (fun q => (J.1 q).1),
        fun i => (2 * Real.pi * n i) • sinCoeff n (fun q => (J.1 q).1)) :=
      Prod.ext (hcos1 n) (funext (hcos2 n))
    rw [e2, torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame_smul] at e1
    exact e1.symm
  have key2 : ∀ n : Fin 3 → ℤ,
      torusPotential (t • (1 : ℍ[ℝ])) (sinCoeff n (fun q => (J.1 q).1)) -
        torusPrincipal (fun i => 2 * Real.pi * n i) (cosCoeff n (fun q => (J.1 q).1)) =
      μ • sinCoeff n (fun q => (J.1 q).1) := by
    intro n
    have e1 := sinCoeff_clm_comp (torusSymbolCLM (t • (1 : ℍ[ℝ])) 0) hJ n
    rw [sinCoeff_congr_ae h' n, sinCoeff_smul] at e1
    have e2 : sinCoeff n (fun q => J.1 q) = (sinCoeff n (fun q => (J.1 q).1),
        fun i => (2 * Real.pi * n i) • -cosCoeff n (fun q => (J.1 q).1)) :=
      Prod.ext (hsin1 n) (funext (hsin2 n))
    rw [e2, torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame_smul,
      torusPrincipal_neg, ← sub_eq_add_neg] at e1
    exact e1.symm
  have hzero : ∀ n : Fin 3 → ℤ, n ≠ 0 → cosCoeff n (fun q => (J.1 q).1) = 0 ∧
      sinCoeff n (fun q => (J.1 q).1) = 0 := fun n hn =>
    eq_zero_of_torusPotential_add_torusPrincipal ht hμ (le_sq_two_pi_mul n hn) (key1 n) (key2 n)
  have hconst := ae_eq_const_of_coeff_eq_zero hF hzero
  refine ⟨cosCoeff 0 (fun q => (J.1 q).1), ?_, ?_⟩
  · have e := key1 0
    have hc0 : (fun i : Fin 3 => 2 * Real.pi * ((0 : Fin 3 → ℤ) i : ℝ)) = 0 := by
      funext i
      simp
    rw [hc0, torusPrincipal_zero, add_zero] at e
    exact e
  · rw [← sub_eq_zero]
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero _ _ ?_
    have hc := torusConstJet_ae (d := 3) (cosCoeff 0 (fun q => (J.1 q).1))
    have hsub := Lp.coeFn_sub J.1 (torusConstJet (d := 3) (cosCoeff 0 (fun q => (J.1 q).1))).1
    filter_upwards [hae.2 hconst, hc, hsub] with q h1 h2 h3
    rw [Submodule.coe_sub, h3, Pi.sub_apply, Prod.fst_sub, h2, h1, sub_self]

/-- The eigenvalues of the part of order zero at a constant spinor `t` with `|t| ≤ 1` are less
than `2` in absolute value. -/
theorem abs_torusPotentialEigenvalue_lt {t : ℝ} (ht : |t| ≤ 1) (i : Fin 8) :
    |torusPotentialEigenvalue t i| < 2 := by
  have h := abs_le.mp ht
  rw [abs_lt]
  fin_cases i <;> simp [torusPotentialEigenvalue] <;> constructor <;> linarith

/-- At the spinor `1` four of the eight eigenvalues of the part of order zero are
non-negative. -/
theorem ncard_nonneg_torusPotentialEigenvalue_one :
    Set.ncard {i | 0 ≤ torusPotentialEigenvalue 1 i} = 4 := by
  have h : {i | 0 ≤ torusPotentialEigenvalue 1 i} = ↑({0, 2, 4, 6} : Finset (Fin 8)) := by
    ext i
    fin_cases i <;> simp [torusPotentialEigenvalue]
  rw [h, Set.ncard_coe_finset]
  rfl

/-- At the spinor `0` all eight eigenvalues of the part of order zero vanish. -/
theorem ncard_nonneg_torusPotentialEigenvalue_zero :
    Set.ncard {i | 0 ≤ torusPotentialEigenvalue 0 i} = 8 := by
  have h : {i | 0 ≤ torusPotentialEigenvalue 0 i} = Set.univ := by
    ext i
    fin_cases i <;> simp [torusPotentialEigenvalue]
  rw [h, Set.ncard_univ]
  simp

/-- The Euclidean scalar product of two triples `(φ, b, f)`. -/
def tripleDot (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℝ :=
  v.1.re * w.1.re + v.1.imI * w.1.imI + v.1.imJ * w.1.imJ + v.1.imK * w.1.imK +
    v.2.1 0 * w.2.1 0 + v.2.1 1 * w.2.1 1 + v.2.1 2 * w.2.1 2 + v.2.2 * w.2.2

/-- The Euclidean scalar product of a triple with itself is its Euclidean square norm. -/
theorem tripleDot_self (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : tripleDot v v = tripleNormSq v := by
  simp only [tripleDot, tripleNormSq]
  ring

/-- The Euclidean scalar product of triples is additive in the first entry. -/
theorem tripleDot_add_left (v v' w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleDot (v + v') w = tripleDot v w + tripleDot v' w := by
  simp only [tripleDot, Prod.fst_add, Prod.snd_add, Pi.add_apply, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  ring

/-- The Euclidean scalar product of triples is homogeneous in the first entry. -/
theorem tripleDot_smul_left (c : ℝ) (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleDot (c • v) w = c * tripleDot v w := by
  simp only [tripleDot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  ring

/-- The Euclidean scalar product of triples is symmetric. -/
theorem tripleDot_comm (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : tripleDot v w = tripleDot w v := by
  simp only [tripleDot]
  ring

/-- The Euclidean scalar product of triples, as a continuous bilinear form. -/
def tripleDotCLM :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
          ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ tripleDot tripleDot_add_left tripleDot_smul_left
        (fun v w w' => by
          rw [tripleDot_comm v, tripleDot_add_left, tripleDot_comm w, tripleDot_comm w'])
        (fun c v w => by
          rw [tripleDot_comm v, tripleDot_smul_left, tripleDot_comm w, smul_eq_mul]))

/-- The value of the bilinear form. -/
theorem tripleDotCLM_apply (v w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleDotCLM v w = tripleDot v w := by
  simp [tripleDotCLM]

end SeibergWitten

namespace SpectralFlow

section Window

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- If the eigenspaces of the partially defined operator `D` for the numbers in `s` are the
images under a linear map `c` of those of an endomorphism `T` of another space, the same holds
for the spectral subspaces for `s`. -/
theorem spectralSubspace_eq_map_of_eigenspace (c : W →ₗ[ℝ] V) (T : Module.End ℝ W)
    (D : V →ₗ.[ℝ] V) (s : Set ℝ) (h : ∀ μ ∈ s, eigenspace D μ = (T.eigenspace μ).map c) :
    spectralSubspace D s = (⨆ μ ∈ s, T.eigenspace μ).map c := by
  unfold spectralSubspace
  rw [Submodule.map_iSup]
  refine iSup_congr fun μ => ?_
  rw [Submodule.map_iSup]
  exact iSup_congr fun hμ => h μ hμ

/-- If the eigenspaces of the partially defined operator `D` for the numbers in `s` are the
images under an injective linear map of those of an endomorphism which is diagonal in a basis
with entries `d i`, then `D` has as many eigenvalues in `s` as there are entries in `s`. -/
theorem eigenCount_eq_ncard_of_eigenspace (c : W →ₗ[ℝ] V) (hc : Function.Injective c)
    (b : Module.Basis ι ℝ W) (T : Module.End ℝ W) (d : ι → ℝ) (hd : ∀ i, T (b i) = d i • b i)
    (D : V →ₗ.[ℝ] V) (s : Set ℝ) (h : ∀ μ ∈ s, eigenspace D μ = (T.eigenspace μ).map c) :
    eigenCount D s = Set.ncard {i | d i ∈ s} := by
  unfold eigenCount
  rw [spectralSubspace_eq_map_of_eigenspace c T D s h,
    ← finrank_iSup_eigenspace_of_diag b T d hd s]
  exact (Submodule.equivMapOfInjective c hc _).finrank_eq.symm

/-- **Spectral flow through a finite diagonal window.**  Let `D t`, `t ∈ [α, β]`, be partially
defined operators whose eigenvectors for the eigenvalues in `[-a, a]` are the images, under a
fixed injective linear map, of the eigenvectors of endomorphisms `T t` of a space with a finite
basis in which every `T t` is diagonal, with entries `d t i` of absolute value less than `a`
that depend continuously on `t`.  Then `a` is a gap level over the whole interval and the
family has the spectral flow: the number of non-negative entries at `β` minus the number of
non-negative entries at `α`. -/
theorem isSpectralFlow_of_eigenspace_eq_map [Finite ι] (c : W →ₗ[ℝ] V)
    (hc : Function.Injective c) (b : Module.Basis ι ℝ W) (T : ℝ → Module.End ℝ W)
    (d : ℝ → ι → ℝ) (hd : ∀ t i, T t (b i) = d t i • b i) (D : ℝ → (V →ₗ.[ℝ] V)) {α β a : ℝ}
    (hαβ : α ≤ β) (ha : 0 < a) (hda : ∀ t ∈ Set.Icc α β, ∀ i, |d t i| < a)
    (hcont : ∀ i, ContinuousOn (fun t => d t i) (Set.Icc α β))
    (h : ∀ t ∈ Set.Icc α β, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = ((T t).eigenspace μ).map c) :
    IsSpectralFlow D α β
      ((Set.ncard {i | 0 ≤ d β i} : ℤ) - (Set.ncard {i | 0 ≤ d α i} : ℤ)) := by
  have hW : Module.Finite ℝ W := Module.Finite.of_basis b
  have hbot : ∀ t ∈ Set.Icc α β, ∀ μ ∈ Set.Icc (-a) a, |μ| = a → eigenspace (D t) μ = ⊥ := by
    intro t ht μ hμ hμa
    have he : {i | d t i = μ} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hi
      have := hda t ht i
      rw [hi, hμa] at this
      exact lt_irrefl _ this
    rw [h t ht μ hμ, eigenspace_eq_span_of_diag b (T t) (d t) (hd t), he, Set.image_empty,
      Submodule.span_empty, Submodule.map_bot]
  have hcount : ∀ t ∈ Set.Icc α β, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      eigenCount (D t) s = Set.ncard {i | d t i ∈ s} := fun t ht s hs =>
    eigenCount_eq_ncard_of_eigenspace c hc b (T t) (d t) (hd t) (D t) s
      fun μ hμ => h t ht μ (hs hμ)
  have hall : ∀ t ∈ Set.Icc α β, {i | d t i ∈ Set.Icc (-a) a} = Set.univ := by
    intro t ht
    ext i
    have := abs_lt.mp (hda t ht i)
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨this.1.le, this.2.le⟩
  have hnn : ∀ t ∈ Set.Icc α β, {i | d t i ∈ Set.Icc 0 a} = {i | 0 ≤ d t i} := by
    intro t ht
    ext i
    have := abs_lt.mp (hda t ht i)
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
    exact fun _ => this.2.le
  have hα : α ∈ Set.Icc α β := ⟨le_rfl, hαβ⟩
  have hβ : β ∈ Set.Icc α β := ⟨hαβ, le_rfl⟩
  have hsub : Set.Icc 0 a ⊆ Set.Icc (-a) a := Set.Icc_subset_Icc (by linarith) le_rfl
  have hgapT : IsGapLevel (fun t => (T t).toPMap ⊤) α β a := by
    rw [isGapLevel_diagonal_iff b T (fun i t => d t i) hd hcont]
    refine ⟨ha, fun t ht => ⟨fun i hi => ?_, fun i hi => ?_, Set.toFinite _⟩⟩
    · have := hda t ht i
      rw [hi, abs_of_pos ha] at this
      exact lt_irrefl _ this
    · have := hda t ht i
      rw [hi, abs_neg, abs_of_pos ha] at this
      exact lt_irrefl _ this
  have hgap : IsGapLevel D α β a :=
    hgapT.of_eigenspace_eq_map c hc fun t ht μ hμ => by rw [h t ht μ hμ, eigenspace_toPMap]
  have key := hgap.isSpectralFlow hαβ
  rw [hcount β hβ _ hsub, hcount α hα _ hsub, hnn β hβ, hnn α hα] at key
  exact key

end Window

end SpectralFlow
