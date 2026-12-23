/-
The linearised monopole operator on the twisted solid torus, at a point.
-/
import Canon.SeibergWitten.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.SeibergWitten.SolidTorus.Monopole

/-!
# The linearised operator on the twisted solid torus

For a configuration without part `β` the operator splits into the derivatives along the core and
the transversal vortex operator; `α + β j` and the gauge component `b` follow the conventions of
`SolidTorus/Equations`.

## Main definitions

* `SeibergWitten.SolidTorus.torusLap`: the Laplacian on functions.
* `SeibergWitten.SolidTorus.LinearisedEquations`: the eight equations of the kernel.

## Main results

* `SeibergWitten.SolidTorus.linearizationSymbol_torus_eq_zero_iff`: the kernel in coordinates.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ : ℝ}

/-- The Laplacian on functions for the metric of the frame. -/
def torusLap (q : ℝ → ℝ) (s : ℝ) (u : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ k, frameD q s k (frameD q s k u) y -
    (scaleDeriv q 1 y * frameD q s 1 u y + scaleDeriv q 2 y * frameD q s 2 u y)

/-- The kernel equations at a point, with spin coefficients `(s, g₂, -g₁)`, for the spinor value
`p + P i` of the configuration, gauge components `a` and a triple with derivatives `d`, `db`,
`df`. -/
structure LinearisedEquations (s g₁ g₂ p P : ℝ) (a : Fin 3 → ℝ) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ)
    (f : ℝ) (d : Fin 3 → ℍ[ℝ]) (db : Fin 3 → Fin 3 → ℝ) (df : Fin 3 → ℝ) : Prop where
  spinor₀ : (diracSum fun k => torusCovDeriv (a k) (![s, g₂, -g₁] k) φ (d k)).re =
    f * P - b 0 * p / 2
  spinor₁ : (diracSum fun k => torusCovDeriv (a k) (![s, g₂, -g₁] k) φ (d k)).imI =
    -(b 0 * P / 2 + f * p)
  spinor₂ : (diracSum fun k => torusCovDeriv (a k) (![s, g₂, -g₁] k) φ (d k)).imJ =
    (b 2 * p - b 1 * P) / 2
  spinor₃ : (diracSum fun k => torusCovDeriv (a k) (![s, g₂, -g₁] k) φ (d k)).imK =
    -(b 1 * p + b 2 * P) / 2
  form₀ : (p * φ.re + P * φ.imI) / 2 - (db 1 2 - db 2 1 + g₂ * b 1 - g₁ * b 2) + 2 * df 0 = 0
  form₁ : (p * φ.imK + P * φ.imJ) / 2 - (db 2 0 - db 0 2 - s * b 1) + 2 * df 1 = 0
  form₂ : (P * φ.imK - p * φ.imJ) / 2 - (db 0 1 - db 1 0 - s * b 2) + 2 * df 2 = 0
  function : -2 * (db 0 0 + db 1 1 + db 2 2 - g₁ * b 1 - g₂ * b 2) -
    (P * φ.re - p * φ.imI) = 0

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

/-- **The kernel in coordinates**, at a spinor without part `β`. -/
theorem linearizationSymbol_torus_eq_zero_iff (y : Fin 3 → ℝ) {ψ : ℍ[ℝ]} (hJ : ψ.imJ = 0)
    (hK : ψ.imK = 0) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y ψ a J =
        0 ↔
      LinearisedEquations s (scaleDeriv q 1 y) (scaleDeriv q 2 y) ψ.re ψ.imI a J.1.1 J.1.2.1
        J.1.2.2 (fun k => (J.2 k).1) (fun k => (J.2 k).2.1) fun k => (J.2 k).2.2 := by
  obtain ⟨⟨φ, b, f⟩, dJ⟩ := J
  have hc : ∀ k, spinScalar q s y k = (![s, scaleDeriv q 2 y, -scaleDeriv q 1 y] : Fin 3 → ℝ) k :=
    fun _ => rfl
  have hD : ∀ d : Fin 3 → ℍ[ℝ],
      dirac (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y a φ d =
        diracSum fun k => torusCovDeriv (a k) (![s, scaleDeriv q 2 y, -scaleDeriv q 1 y] k) φ
          (d k) := fun d => by
    simp only [dirac, spinorDeriv_torusFrame hqs hq, hc, Fin.sum_univ_three, diracSum]
    ext <;> simp [clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h1 : linearizationSpinor (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y
      ψ a φ b f (fun k => (dJ k).1) =
      0 ↔
      let D := diracSum fun k =>
        torusCovDeriv (a k) (![s, scaleDeriv q 2 y, -scaleDeriv q 1 y] k) φ (dJ k).1
      D.re = f * ψ.imI - b 0 * ψ.re / 2 ∧ D.imI = -(b 0 * ψ.imI / 2 + f * ψ.re) ∧
        D.imJ = (b 2 * ψ.re - b 1 * ψ.imI) / 2 ∧ D.imK = -(b 1 * ψ.re + b 2 * ψ.imI) / 2 := by
    simp only [linearizationSpinor, hD, direction_torusFrame hqs hq, Quaternion.ext_iff]
    simp [clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hJ, hK]
    constructor <;> rintro ⟨e0, e1, e2, e3⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h2 : ∀ k, linearizationForm (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0)
      y ψ φ b (fun l => (dJ l).2.1) (fun l => (dJ l).2.2) k =
      ![(ψ.re * φ.re + ψ.imI * φ.imI) / 2 - ((dJ 1).2.1 2 - (dJ 2).2.1 1 +
          scaleDeriv q 2 y * b 1 - scaleDeriv q 1 y * b 2) + 2 * (dJ 0).2.2,
        (ψ.re * φ.imK + ψ.imI * φ.imJ) / 2 - ((dJ 2).2.1 0 - (dJ 0).2.1 2 - s * b 1) +
          2 * (dJ 1).2.2,
        (ψ.imI * φ.imK - ψ.re * φ.imJ) / 2 - ((dJ 0).2.1 1 - (dJ 1).2.1 0 - s * b 2) +
          2 * (dJ 2).2.2] k := fun k => by
    simp only [linearizationForm, direction_torusFrame hqs hq, quadraticPolar_eq,
      structureFunction_torusFrame hqs hq, Fin.sum_univ_three]
    fin_cases k <;> simp [spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK,
      hJ, hK, Complex.mul_im] <;> ring
  have h3 : linearizationFunction (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0)
      y ψ φ b (fun l => (dJ l).2.1) =
      -2 * ((dJ 0).2.1 0 + (dJ 1).2.1 1 + (dJ 2).2.1 2 - scaleDeriv q 1 y * b 1 -
        scaleDeriv q 2 y * b 2) - (ψ.imI * φ.re - ψ.re * φ.imI) := by
    simp only [linearizationFunction, direction_torusFrame hqs hq,
      frameDivergence_torusFrame hqs hq, Fin.sum_univ_three]
    simp [spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hJ, hK]
    ring
  simp only [linearizationSymbol, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, h1, h2,
    h3, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Pi.zero_apply]
  exact ⟨fun ⟨⟨a0, a1, a2, a3⟩, ⟨e0, e1, e2⟩, e3⟩ => ⟨a0, a1, a2, a3, e0, e1, e2, e3⟩,
    fun h => ⟨⟨h.spinor₀, h.spinor₁, h.spinor₂, h.spinor₃⟩, ⟨h.form₀, h.form₁, h.form₂⟩,
      h.function⟩⟩

end SeibergWitten.SolidTorus

end
