/-
The Weitzenböck argument for the Seiberg-Witten equations on the flat three-torus.
-/
import Canon.SeibergWitten.Monopole
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.Lemmas.Manifold.TorusWeakIntegrals
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock.Core

/-!
# The Weitzenböck argument on the flat three-torus

On the flat three-torus `ℝ³ / ℤ³` with its coordinate frame `e 0, e 1, e 2`, the spin-c structure
of the field `e 2` and a perturbation `η` with constant components, a configuration
`(ψ, A₀ + i a)` of Sobolev class `L²_1` which solves the Seiberg-Witten equations satisfies

`∫ ∑ i, |∇ᵢ ψ|² + (1 / 8) ∫ |ψ k star ψ - 4 η̂|² = 0`,

where `∇ᵢ ψ = ∂ᵢ ψ - (aᵢ / 2) ψ k` is the covariant derivative and `η̂` is the vector of the
components of `η`: the spinor is parallel and the quadratic map of the spinor is `4 η̂`.

The proof is the classical one.  The pointwise identity
`SeibergWitten.weitzenbock_algebra` writes the density as the sum of a multiple of the equations
and of terms of three kinds, each of integral zero: `∂ᵢ φ ∂ⱼ φ' - ∂ᵢ φ' ∂ⱼ φ` (weak derivatives
commute, `Manifold.FlatTorus.integral_isWeakFrameDeriv_mul_comm`), `aⱼ ∂ᵢ (φ φ') + ∂ᵢ aⱼ φ φ'`
(integration by parts for three functions of class `L²_1` in dimension three, which rests on the
Sobolev embedding in `L⁴`: `Manifold.FlatTorus.integral_mul_deriv_mul_eq_neg`), and `∂ᵢ aⱼ`.  No
regularity beyond `L²_1` is used, and no elliptic theory.

## Main results

* `SeibergWitten.seibergWittenAt_torusFrame`: the Seiberg-Witten map of the flat three-torus
  in quaternion and frame components.
* `Manifold.FlatTorus.ae_parallel_of_seibergWitten`: the argument for real components.
* `SeibergWitten.IsMonopole.ae_parallel_torusFrame`: monopoles of class `L²_1` for a constant
  perturbation are parallel almost everywhere, with `ψ k star ψ = 4 s k`.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal Real ComplexConjugate

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- The Seiberg-Witten map of the flat three-torus for the spin-c structure of the third
coordinate field. -/
theorem seibergWittenAt_torusFrame
    (η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ) (q : FlatTorus 3)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q J =
      (∑ i, imQ (Pi.single i 1) * ((J.2 i).1 - (J.1.2 i / 2) • (J.1.1 * imQ (Pi.single 2 1))),
        fun k => (1 / 4) * ![2 * (J.1.1.imI * J.1.1.imK + J.1.1.re * J.1.1.imJ),
              2 * (J.1.1.imJ * J.1.1.imK - J.1.1.re * J.1.1.imI),
              J.1.1.re ^ 2 - J.1.1.imI ^ 2 - J.1.1.imJ ^ 2 + J.1.1.imK ^ 2] k
          - ((J.2 (k + 1)).2 (k + 2) - (J.2 (k + 2)).2 (k + 1)
            + η q ![torusFrame (k + 1) q, torusFrame (k + 2) q])) := by
  have hd := direction_torusFrame_two
  have hfd : ∀ i, frameDeriv (torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => imQ (Pi.single 2 1 : Fin 3 → ℝ)) q = 0 :=
    fun i => frameDeriv_torusFrame_const i _ q
  have hfd' : ∀ i, frameDeriv (torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => (Pi.single 2 1 : Fin 3 → ℝ)) q = 0 :=
    fun i => frameDeriv_torusFrame_const i _ q
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, dirac, spinorDeriv, hd, hfd, spinCoeff_torusFrame, clifford]
    simp
  · simp only [seibergWittenAt, curvature, hd, hfd', structureFunction_torusFrame, quadratic,
      spinorInner, spinorSMul, clifford]
    fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The pointwise Weitzenböck identity on the flat three-torus, in components. -/
theorem weitzenbock_algebra (w x y z w0 x0 y0 z0 w1 x1 y1 z1 w2 x2 y2 z2 a0 a1 a2
    da01 da10 da12 da21 da20 da02 s : ℝ)
    (hre : -(x0 - a0 / 2 * y) - (y1 + a1 / 2 * x) - (z2 - a2 / 2 * w) = 0)
    (hI : (w0 + a0 / 2 * z) + (z1 - a1 / 2 * w) - (y2 + a2 / 2 * x) = 0)
    (hJ : -(z0 - a0 / 2 * w) + (w1 + a1 / 2 * z) + (x2 - a2 / 2 * y) = 0)
    (hK : (y0 + a0 / 2 * x) - (x1 - a1 / 2 * y) + (w2 + a2 / 2 * z) = 0)
    (h0 : 1 / 4 * (2 * (x * z + w * y)) - (da12 - da21) = 0)
    (h1 : 1 / 4 * (2 * (y * z - w * x)) - (da20 - da02) = 0)
    (h2 : 1 / 4 * (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2) - (da01 - da10 + s) = 0) :
    ((w0 + a0 / 2 * z) ^ 2 + (x0 - a0 / 2 * y) ^ 2 + (y0 + a0 / 2 * x) ^ 2 + (z0 - a0 / 2 * w) ^ 2
      + ((w1 + a1 / 2 * z) ^ 2 + (x1 - a1 / 2 * y) ^ 2 + (y1 + a1 / 2 * x) ^ 2
        + (z1 - a1 / 2 * w) ^ 2)
      + ((w2 + a2 / 2 * z) ^ 2 + (x2 - a2 / 2 * y) ^ 2 + (y2 + a2 / 2 * x) ^ 2
        + (z2 - a2 / 2 * w) ^ 2))
      + 1 / 8 * ((2 * (x * z + w * y)) ^ 2 + (2 * (y * z - w * x)) ^ 2
        + (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 - 4 * s) ^ 2) =
    -2 * (((w0 * z1 - z0 * w1) + (x0 * y1 - y0 * x1)) + ((y0 * w2 - w0 * y2) + (x0 * z2 - z0 * x2))
        + ((w1 * x2 - x1 * w2) + (y1 * z2 - z1 * y2)))
      + 1 / 2 * (
          (a1 * (2 * (w * w0 - x * x0 - y * y0 + z * z0)) + da01 * (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2))
        - (a0 * (2 * (w * w1 - x * x1 - y * y1 + z * z1)) + da10 * (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2))
        + (a2 * (2 * (x1 * z + x * z1 + w1 * y + w * y1)) + da12 * (2 * (x * z + w * y)))
        - (a1 * (2 * (x2 * z + x * z2 + w2 * y + w * y2)) + da21 * (2 * (x * z + w * y)))
        + (a0 * (2 * (y2 * z + y * z2 - w2 * x - w * x2)) + da20 * (2 * (y * z - w * x)))
        - (a2 * (2 * (y0 * z + y * z0 - w0 * x - w * x0)) + da02 * (2 * (y * z - w * x))))
      - 2 * s * (da01 - da10) := by
  linear_combination
    (-(x0 - a0 / 2 * y) - (y1 + a1 / 2 * x) - (z2 - a2 / 2 * w)) * hre
    + ((w0 + a0 / 2 * z) + (z1 - a1 / 2 * w) - (y2 + a2 / 2 * x)) * hI
    + (-(z0 - a0 / 2 * w) + (w1 + a1 / 2 * z) + (x2 - a2 / 2 * y)) * hJ
    + ((y0 + a0 / 2 * x) - (x1 - a1 / 2 * y) + (w2 + a2 / 2 * z)) * hK
    + (1 / 2) * (2 * (x * z + w * y)) * h0
    + (1 / 2) * (2 * (y * z - w * x)) * h1
    + (1 / 2) * (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 - 4 * s) * h2

end SeibergWitten

namespace Manifold

namespace FlatTorus

section Weitzenbock

variable {φ : Fin 4 → FlatTorus 3 → ℝ} {dφ : Fin 3 → Fin 4 → FlatTorus 3 → ℝ}
  {a : Fin 3 → FlatTorus 3 → ℝ} {da : Fin 3 → Fin 3 → FlatTorus 3 → ℝ}

/-- The terms of the first kind in the Weitzenböck formula: `∂ᵢ φ ∂ⱼ φ' - ∂ᵢ φ' ∂ⱼ φ` has integral
zero. -/
theorem integralZero_deriv_mul_sub
    (hdφ : ∀ i p, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (φ p) (dφ i p))
    (hdφ2 : ∀ i p, MemLp (dφ i p) 2 (haar 3)) (i j : Fin 3) (p p' : Fin 4) :
    IntegralZero fun q => dφ i p q * dφ j p' q - dφ i p' q * dφ j p q := by
  have i1 : Integrable (fun q => dφ i p q * dφ j p' q) (haar 3) :=
    (hdφ2 i p).integrable_mul (hdφ2 j p')
  have i2 : Integrable (fun q => dφ i p' q * dφ j p q) (haar 3) :=
    (hdφ2 i p').integrable_mul (hdφ2 j p)
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, integral_isWeakFrameDeriv_mul_comm (hdφ i p) (hdφ j p) (hdφ i p')
    (hdφ j p') (hdφ2 i p) (hdφ2 j p) (hdφ2 i p') (hdφ2 j p'), sub_eq_zero]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  ring

/-- The terms of the second kind in the Weitzenböck formula: `aⱼ ∂ᵢ (φ φ') + ∂ᵢ aⱼ φ φ'` has
integral zero, for functions of class `L²_1` on the flat three-torus. -/
theorem integralZero_parts
    (hφ : ∀ p, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (φ p))
    (ha : ∀ j, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (a j))
    (hdφ : ∀ i p, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (φ p) (dφ i p))
    (hdφ2 : ∀ i p, MemLp (dφ i p) 2 (haar 3))
    (hda : ∀ i j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (a j) (da i j))
    (hda2 : ∀ i j, MemLp (da i j) 2 (haar 3)) (i j : Fin 3) (p p' : Fin 4) :
    IntegralZero fun q => a j q * (dφ i p q * φ p' q + φ p q * dφ i p' q)
      + da i j q * (φ p q * φ p' q) := by
  have a4 := memLp_four_of_memFrameL2Sobolev_one_real (ha j)
  have p4 := memLp_four_of_memFrameL2Sobolev_one_real (hφ p)
  have p4' := memLp_four_of_memFrameL2Sobolev_one_real (hφ p')
  have i1 : Integrable (fun q => a j q * (dφ i p q * φ p' q)) (haar 3) :=
    integrable_mul_mul_of_memLp_real a4 (hdφ2 i p) p4'
  have i2 : Integrable (fun q => a j q * (φ p q * dφ i p' q)) (haar 3) := by
    refine (integrable_mul_mul_of_memLp_real a4 (hdφ2 i p') p4).congr (ae_of_all _ fun q => ?_)
    ring
  have i12 : Integrable (fun q => a j q * (dφ i p q * φ p' q + φ p q * dφ i p' q)) (haar 3) := by
    refine (i1.add i2).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.add_apply]
    ring
  have i3 : Integrable (fun q => da i j q * (φ p q * φ p' q)) (haar 3) :=
    (hda2 i j).integrable_mul (memLp_two_mul_of_memLp_four_real p4 p4')
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_mul_deriv_mul_eq_neg (ha j) (hφ p) (hφ p') (hda i j)
    (hda2 i j) (hdφ i p) (hdφ2 i p) (hdφ i p') (hdφ2 i p')]
  ring

set_option maxHeartbeats 1000000 in
/-- **The Weitzenböck argument on the flat three-torus**, for real components.  Let `φ 0, …, φ 3`
be the components of a spinor and `a 0, a 1, a 2` those of a one-form, all of Sobolev class
`L²_1`, with weak derivatives `dφ i p` and `da i j` along the coordinate fields.  If they solve
the Seiberg-Witten equations for the spin-c structure of the third coordinate field and the
perturbation with constant components `(0, 0, s)` almost everywhere, then almost everywhere the
spinor is parallel for the gauge field and `ψ k star ψ = 4 s k`. -/
theorem ae_parallel_of_seibergWitten
    (hφ : ∀ p, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (φ p))
    (ha : ∀ j, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (a j))
    (hdφ : ∀ i p, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (φ p) (dφ i p))
    (hdφ2 : ∀ i p, MemLp (dφ i p) 2 (haar 3))
    (hda : ∀ i j, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (a j) (da i j))
    (hda2 : ∀ i j, MemLp (da i j) 2 (haar 3)) {s : ℝ}
    (heq : ∀ᵐ q ∂haar 3,
      -(dφ 0 1 q - a 0 q / 2 * φ 2 q) - (dφ 1 2 q + a 1 q / 2 * φ 1 q)
          - (dφ 2 3 q - a 2 q / 2 * φ 0 q) = 0 ∧
      (dφ 0 0 q + a 0 q / 2 * φ 3 q) + (dφ 1 3 q - a 1 q / 2 * φ 0 q)
          - (dφ 2 2 q + a 2 q / 2 * φ 1 q) = 0 ∧
      -(dφ 0 3 q - a 0 q / 2 * φ 0 q) + (dφ 1 0 q + a 1 q / 2 * φ 3 q)
          + (dφ 2 1 q - a 2 q / 2 * φ 2 q) = 0 ∧
      (dφ 0 2 q + a 0 q / 2 * φ 1 q) - (dφ 1 1 q - a 1 q / 2 * φ 2 q)
          + (dφ 2 0 q + a 2 q / 2 * φ 3 q) = 0 ∧
      1 / 4 * (2 * (φ 1 q * φ 3 q + φ 0 q * φ 2 q)) - (da 1 2 q - da 2 1 q) = 0 ∧
      1 / 4 * (2 * (φ 2 q * φ 3 q - φ 0 q * φ 1 q)) - (da 2 0 q - da 0 2 q) = 0 ∧
      1 / 4 * (φ 0 q ^ 2 - φ 1 q ^ 2 - φ 2 q ^ 2 + φ 3 q ^ 2)
          - (da 0 1 q - da 1 0 q + s) = 0) :
    ∀ᵐ q ∂haar 3,
      (∀ i, dφ i 0 q + a i q / 2 * φ 3 q = 0 ∧ dφ i 1 q - a i q / 2 * φ 2 q = 0 ∧
        dφ i 2 q + a i q / 2 * φ 1 q = 0 ∧ dφ i 3 q - a i q / 2 * φ 0 q = 0) ∧
      φ 1 q * φ 3 q + φ 0 q * φ 2 q = 0 ∧ φ 2 q * φ 3 q - φ 0 q * φ 1 q = 0 ∧
      φ 0 q ^ 2 - φ 1 q ^ 2 - φ 2 q ^ 2 + φ 3 q ^ 2 = 4 * s := by
  have A1 := integralZero_deriv_mul_sub hdφ hdφ2
  have A2 := integralZero_parts hφ ha hdφ hdφ2 hda hda2
  have A3 : ∀ i j, IntegralZero (da i j) := fun i j => .of_isWeakFrameDeriv (hda i j)
  have T0 : ∀ i j, IntegralZero _ := fun i j => ((A2 i j 1 3).add (A2 i j 0 2)).const_mul 2
  have T1 : ∀ i j, IntegralZero _ := fun i j => ((A2 i j 2 3).sub (A2 i j 0 1)).const_mul 2
  have T2 : ∀ i j, IntegralZero _ := fun i j =>
    (((A2 i j 0 0).sub (A2 i j 1 1)).sub (A2 i j 2 2)).add (A2 i j 3 3)
  have hG' := (((((((A1 0 1 0 3).add (A1 0 1 1 2)).add (A1 0 2 2 0)).add (A1 0 2 1 3)).add
    (A1 1 2 0 1)).add (A1 1 2 2 3)).const_mul (-2)).add
    ((((((((T2 0 1).sub (T2 1 0)).add (T0 1 2)).sub (T0 2 1)).add (T1 2 0)).sub
      (T1 0 2)).const_mul (1 / 2)).sub (((A3 0 1).sub (A3 1 0)).const_mul (2 * s)))
  -- the density of the Weitzenböck formula
  let N : FlatTorus 3 → ℝ := fun q =>
      ((dφ 0 0 q + a 0 q / 2 * φ 3 q) ^ 2 + (dφ 0 1 q - a 0 q / 2 * φ 2 q) ^ 2
          + (dφ 0 2 q + a 0 q / 2 * φ 1 q) ^ 2 + (dφ 0 3 q - a 0 q / 2 * φ 0 q) ^ 2
        + ((dφ 1 0 q + a 1 q / 2 * φ 3 q) ^ 2 + (dφ 1 1 q - a 1 q / 2 * φ 2 q) ^ 2
          + (dφ 1 2 q + a 1 q / 2 * φ 1 q) ^ 2 + (dφ 1 3 q - a 1 q / 2 * φ 0 q) ^ 2)
        + ((dφ 2 0 q + a 2 q / 2 * φ 3 q) ^ 2 + (dφ 2 1 q - a 2 q / 2 * φ 2 q) ^ 2
          + (dφ 2 2 q + a 2 q / 2 * φ 1 q) ^ 2 + (dφ 2 3 q - a 2 q / 2 * φ 0 q) ^ 2))
        + 1 / 8 * ((2 * (φ 1 q * φ 3 q + φ 0 q * φ 2 q)) ^ 2
          + (2 * (φ 2 q * φ 3 q - φ 0 q * φ 1 q)) ^ 2
          + (φ 0 q ^ 2 - φ 1 q ^ 2 - φ 2 q ^ 2 + φ 3 q ^ 2 - 4 * s) ^ 2)
  obtain ⟨G, hGdef, hG⟩ : ∃ G : FlatTorus 3 → ℝ, G = _ ∧ IntegralZero G := ⟨_, rfl, hG'⟩
  have hNG : ∀ᵐ q ∂haar 3, N q = G q := by
    filter_upwards [heq] with q hq
    obtain ⟨hre, hI, hJ, hK, h0, h1, h2⟩ := hq
    have hW := SeibergWitten.weitzenbock_algebra (φ 0 q) (φ 1 q) (φ 2 q) (φ 3 q) (dφ 0 0 q)
      (dφ 0 1 q) (dφ 0 2 q) (dφ 0 3 q) (dφ 1 0 q) (dφ 1 1 q) (dφ 1 2 q) (dφ 1 3 q) (dφ 2 0 q)
      (dφ 2 1 q) (dφ 2 2 q) (dφ 2 3 q) (a 0 q) (a 1 q) (a 2 q) (da 0 1 q) (da 1 0 q) (da 1 2 q)
      (da 2 1 q) (da 2 0 q) (da 0 2 q) s hre hI hJ hK h0 h1 h2
    refine hW.trans ?_
    rw [hGdef]
    beta_reduce
    ring
  have hN0 : ∀ q, 0 ≤ N q := fun q => by positivity
  filter_upwards [(hG.congr hNG).ae_eq_zero hN0] with q hq
  obtain ⟨he, hr0, hr1, hr2⟩ := SeibergWitten.eq_zero_of_sum_sq_eq_zero
    ![dφ 0 0 q + a 0 q / 2 * φ 3 q, dφ 0 1 q - a 0 q / 2 * φ 2 q, dφ 0 2 q + a 0 q / 2 * φ 1 q,
      dφ 0 3 q - a 0 q / 2 * φ 0 q, dφ 1 0 q + a 1 q / 2 * φ 3 q, dφ 1 1 q - a 1 q / 2 * φ 2 q,
      dφ 1 2 q + a 1 q / 2 * φ 1 q, dφ 1 3 q - a 1 q / 2 * φ 0 q, dφ 2 0 q + a 2 q / 2 * φ 3 q,
      dφ 2 1 q - a 2 q / 2 * φ 2 q, dφ 2 2 q + a 2 q / 2 * φ 1 q, dφ 2 3 q - a 2 q / 2 * φ 0 q]
    (2 * (φ 1 q * φ 3 q + φ 0 q * φ 2 q)) (2 * (φ 2 q * φ 3 q - φ 0 q * φ 1 q))
    (φ 0 q ^ 2 - φ 1 q ^ 2 - φ 2 q ^ 2 + φ 3 q ^ 2 - 4 * s) hq
  refine ⟨fun i => ?_, by linarith, by linarith, by linarith⟩
  fin_cases i
  · exact ⟨he 0, he 1, he 2, he 3⟩
  · exact ⟨he 4, he 5, he 6, he 7⟩
  · exact ⟨he 8, he 9, he 10, he 11⟩

end Weitzenbock

end FlatTorus

end Manifold

namespace SeibergWitten

open Manifold.FlatTorus

section Components

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (c : Configuration (isLocalFrameOn_torusFrame (d := 3)))
  (L : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] W)

/-- A continuous linear function of the value of a configuration of the flat three-torus has the
same function of the derivative components as weak derivatives. -/
theorem configuration_clm_isWeakFrameDeriv [CompleteSpace W] (i : Fin 3) :
    IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (fun q => L (c.1 q).1)
      (fun q => L ((c.1 q).2 i)) :=
  (c.2 i).clm_comp L

theorem configuration_clm_memLp : MemLp (fun q => L (c.1 q).1) 2 (haar 3) := by
  have h1 : MemLp (fun q => c.1 q) 2 (frameVolume (torusFrame (d := 3))) := Lp.memLp c.1
  exact (L.comp_memLp' h1.fst).mono_measure frameVolume_torusFrame_eq_haar.ge

theorem configuration_clm_memLp_deriv (i : Fin 3) :
    MemLp (fun q => L ((c.1 q).2 i)) 2 (haar 3) := by
  have h1 : MemLp (fun q => c.1 q) 2 (frameVolume (torusFrame (d := 3))) := Lp.memLp c.1
  exact (L.comp_memLp' ((memLp_pi_iff.mp h1.snd) i)).mono_measure
    frameVolume_torusFrame_eq_haar.ge

theorem configuration_clm_memFrameL2Sobolev [CompleteSpace W] :
    MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (fun q => L (c.1 q).1) := by
  refine ⟨?_, fun i q => L ((c.1 q).2 i), fun i => ⟨configuration_clm_isWeakFrameDeriv c L i, ?_⟩⟩
  · exact (configuration_clm_memLp c L).mono_measure frameVolume_torusFrame_eq_haar.le
  · exact (configuration_clm_memLp_deriv c L i).mono_measure frameVolume_torusFrame_eq_haar.le

end Components

/-- The components of the spinor of a value of a configuration, as continuous linear maps. -/
def spinorCoord (p : Fin 4) : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (quaternionCoord p).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))

/-- The components of the one-form of a value of a configuration, as continuous linear maps. -/
def formCoord (j : Fin 3) : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))

@[simp] theorem spinorCoord_zero (v : ℍ[ℝ] × (Fin 3 → ℝ)) : spinorCoord 0 v = v.1.re := rfl

@[simp] theorem spinorCoord_one (v : ℍ[ℝ] × (Fin 3 → ℝ)) : spinorCoord 1 v = v.1.imI := rfl

@[simp] theorem spinorCoord_two (v : ℍ[ℝ] × (Fin 3 → ℝ)) : spinorCoord 2 v = v.1.imJ := rfl

@[simp] theorem spinorCoord_three (v : ℍ[ℝ] × (Fin 3 → ℝ)) : spinorCoord 3 v = v.1.imK := rfl

@[simp] theorem formCoord_apply (j : Fin 3) (v : ℍ[ℝ] × (Fin 3 → ℝ)) : formCoord j v = v.2 j :=
  rfl

/-- **Monopoles of the flat three-torus for a constant perturbation are parallel.**  On the flat
three-torus with the spin-c structure of the third coordinate field, let `c = (ψ, A₀ + i a)` be a
monopole of class `L²_1` for a perturbation with the constant components
`η (e 0, e 1) = s`, `η (e 1, e 2) = η (e 2, e 0) = 0`.  Then almost everywhere the spinor is
parallel, `dψ i = (a i / 2) ψ k` in components, and `ψ k star ψ = 4 s k`. -/
theorem IsMonopole.ae_parallel_torusFrame {s : ℝ}
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ q ∂haar 3, ∀ k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = ![0, 0, s] k)
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hc : IsMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η c) :
    ∀ᵐ q ∂haar 3,
      (∀ i, ((c.1 q).2 i).1.re + (c.1 q).1.2 i / 2 * (c.1 q).1.1.imK = 0 ∧
        ((c.1 q).2 i).1.imI - (c.1 q).1.2 i / 2 * (c.1 q).1.1.imJ = 0 ∧
        ((c.1 q).2 i).1.imJ + (c.1 q).1.2 i / 2 * (c.1 q).1.1.imI = 0 ∧
        ((c.1 q).2 i).1.imK - (c.1 q).1.2 i / 2 * (c.1 q).1.1.re = 0) ∧
      (c.1 q).1.1.imI * (c.1 q).1.1.imK + (c.1 q).1.1.re * (c.1 q).1.1.imJ = 0 ∧
      (c.1 q).1.1.imJ * (c.1 q).1.1.imK - (c.1 q).1.1.re * (c.1 q).1.1.imI = 0 ∧
      (c.1 q).1.1.re ^ 2 - (c.1 q).1.1.imI ^ 2 - (c.1 q).1.1.imJ ^ 2 + (c.1 q).1.1.imK ^ 2
        = 4 * s := by
  have hc' : ∀ᵐ q ∂haar 3, seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) η q
      (c.1 q) = 0 := by
    rw [← frameVolume_torusFrame_eq_haar]
    exact hc
  have key := ae_parallel_of_seibergWitten (s := s)
    (φ := fun p q => spinorCoord p (c.1 q).1) (dφ := fun i p q => spinorCoord p ((c.1 q).2 i))
    (a := fun j q => formCoord j (c.1 q).1) (da := fun i j q => formCoord j ((c.1 q).2 i))
    (fun p => configuration_clm_memFrameL2Sobolev c (spinorCoord p))
    (fun j => configuration_clm_memFrameL2Sobolev c (formCoord j))
    (fun i p => configuration_clm_isWeakFrameDeriv c (spinorCoord p) i)
    (fun i p => configuration_clm_memLp_deriv c (spinorCoord p) i)
    (fun i j => configuration_clm_isWeakFrameDeriv c (formCoord j) i)
    (fun i j => configuration_clm_memLp_deriv c (formCoord j) i) ?_
  · simpa only [spinorCoord_zero, spinorCoord_one, spinorCoord_two, spinorCoord_three,
      formCoord_apply] using key
  · filter_upwards [hc', hη] with q hq hηq
    rw [seibergWittenAt_torusFrame, Prod.mk_eq_zero] at hq
    obtain ⟨hD, hF⟩ := hq
    have hF0 := congrFun hF 0
    have hF1 := congrFun hF 1
    have hF2 := congrFun hF 2
    have hre := congrArg (fun x : ℍ[ℝ] => x.re) hD
    have hI := congrArg (fun x : ℍ[ℝ] => x.imI) hD
    have hJ := congrArg (fun x : ℍ[ℝ] => x.imJ) hD
    have hK := congrArg (fun x : ℍ[ℝ] => x.imK) hD
    simp only [spinorCoord_zero, spinorCoord_one, spinorCoord_two, spinorCoord_three,
      formCoord_apply]
    have e0 := hηq 0
    have e1 := hηq 1
    have e2 := hηq 2
    simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      at hre hI hJ hK hF0 hF1 hF2 e0 e1 e2
    rw [e0] at hF0
    rw [e1] at hF1
    rw [e2] at hF2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end SeibergWitten
