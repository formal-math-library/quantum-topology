/-
The Levi-Civita and spin connections of the product spin-c structure of the flat four-torus.
-/
import Canon.Lemmas.Manifold.SpincFour.FlatTorus
import Canon.Lemmas.Manifold.SpincFour.FlatTorusCalculus

/-!
# Connections on the flat four-torus

On the flat torus the Levi-Civita derivative of a field is the derivative of its components.  For
a connection `d + i θ` on the trivial determinant line the spin connection of the product
structure is `i θ / 2` on both spinor bundles, and it is the only one.  The Dirac sum
`∑ γ(b k) L(b k)` does not depend on the orthonormal basis `b`.
-/

open Matrix Module Set Filter
open Complex (I)
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold

namespace SpincStructureFour

variable {θ : (q : FlatTorus 4) → TangentSpace (𝓡 4) q [⋀^Fin 1]→L[ℝ] ℝ}
  (hθ : IsSmoothForm (𝓡 4) θ)

/-- The spin connection of `d + i θ` on the product structure is `i θ / 2` on both bundles. -/
theorem isSpinConnectionAt_flatTorus (i : Unit) (x : FlatTorus 4) :
    (flatTorusConnection θ hθ).IsSpinConnectionAt i x (flatSpinForm (θ x))
      (flatSpinForm (θ x)) := by
  refine ⟨fun v => ⟨?_, ?_, ?_⟩, fun Y hY v a b => ?_⟩
  · change ((I / 2 * (θ x ![v] : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      -((I / 2 * (θ x ![v] : ℂ)) • 1)
    simp [neg_smul, neg_div]
  · change ((I / 2 * (θ x ![v] : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      -((I / 2 * (θ x ![v] : ℂ)) • 1)
    simp [neg_smul, neg_div]
  · change ((I / 2 * (θ x ![v] : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace =
      I * (θ x ![v] : ℂ)
    simp
    ring
  · have hY' : ContMDiffAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun q => (Y q : EuclideanSpace ℝ (Fin 4))) x :=
      (FlatTorus.contMDiff_tangentBundle_snd (d := 4)).contMDiffAt.comp x hY
    have hd := hY'.mdifferentiableAt (by norm_num)
    change (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => flatMatrix (Y y) a b) x v) +
        (((I / 2 * (θ x ![v] : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * flatMatrix (Y x) -
          flatMatrix (Y x) * ((I / 2 * (θ x ![v] : ℂ)) • 1)) a b =
      flatMatrix (leviCivita (FlatTorus.metric 4) Y x v) a b
    erw [mfderiv_flatMatrix_comp hd v a b, FlatTorus.leviCivita_metric Y x hd v]
    simp

/-- The product structure has only one spin connection for a connection on the determinant
line. -/
theorem eq_flatSpinForm_of_isSpinConnectionAt {i : Unit} {x : FlatTorus 4}
    {ωp ωm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : (flatTorusConnection θ hθ).IsSpinConnectionAt i x ωp ωm) :
    ωp = flatSpinForm (θ x) ∧ ωm = flatSpinForm (θ x) := by
  have hc : ∀ (w v : EuclideanSpace ℝ (Fin 4)),
      ωm v * flatMatrix w = flatMatrix w * ωp v := by
    intro w v
    ext a b
    have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun _ : FlatTorus 4 => w) x := mdifferentiableAt_const
    have h2 := h.2 (fun _ => w) (FlatTorus.contMDiff_constField w x) v a b
    change (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun _ : FlatTorus 4 => flatMatrix w a b) x v) +
        (ωm v * flatMatrix w - flatMatrix w * ωp v) a b =
      flatMatrix (leviCivita (FlatTorus.metric 4) (fun _ => w) x v) a b at h2
    erw [FlatTorus.leviCivita_metric _ x hd v] at h2
    rw [mfderiv_const, mfderiv_const] at h2
    change (0 : ℂ) + (ωm v * flatMatrix w - flatMatrix w * ωp v) a b = flatMatrix 0 a b at h2
    simpa [sub_eq_zero] using h2
  have hpm : ∀ v, ωm v = ωp v := by
    intro v
    have h0 : flatMatrix (EuclideanSpace.single 0 1) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [flatMatrix_apply]
    simpa [h0] using hc (EuclideanSpace.single 0 1) v
  have hp : ∀ v, ωp v = flatSpinForm (θ x) v := by
    intro v
    have h1 := hc (EuclideanSpace.single 1 1) v
    have h2 := hc (EuclideanSpace.single 2 1) v
    rw [hpm] at h1 h2
    have e01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h1
    have e10 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 1 0) h1
    have e00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h2
    have ht : ωp v 0 0 + ωp v 1 1 = I * (θ x ![v] : ℂ) := by
      have h3 := (h.1 v).2.2
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag] at h3
      exact h3
    simp [flatMatrix_apply, Matrix.mul_apply] at e01 e10 e00
    have z01 : ωp v 0 1 = 0 := by linear_combination (I / 2) * e01 + ωp v 0 1 * Complex.I_sq
    have z10 : ωp v 1 0 = 0 := by linear_combination (-I / 2) * e10 + ωp v 1 0 * Complex.I_sq
    have hdg : ωp v 0 0 = ωp v 1 1 := e00
    change ωp v = (I / 2 * (θ x ![v] : ℂ)) • 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [z01, z10]
    · linear_combination (1 / 2 : ℂ) * ht + (1 / 2 : ℂ) * hdg
    · linear_combination (1 / 2 : ℂ) * ht - (1 / 2 : ℂ) * hdg
  exact ⟨LinearMap.ext hp, LinearMap.ext fun v => (hpm v).trans (hp v)⟩

/-- The Dirac sum of a constant spinor on the flat torus: `i / 2` times Clifford multiplication by
the vector dual to the connection form. -/
theorem diracSum_const {x : FlatTorus 4}
    {ωp ωm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (h : (flatTorusConnection θ hθ).IsSpinConnectionAt () x ωp ωm)
    (b : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (hb : ∀ k l, inner ℝ (b k) (b l) = if k = l then (1 : ℝ) else 0) (c : Fin 2 → ℂ) :
    ∑ k, flatMatrix (b k) *ᵥ (ωp (b k) *ᵥ c) =
      ∑ k : Fin 4, (I / 2 * (θ x ![EuclideanSpace.single k (1 : ℝ)] : ℂ)) •
        (flatMatrix (EuclideanSpace.single k 1) *ᵥ c) := by
  obtain ⟨rfl, -⟩ := eq_flatSpinForm_of_isSpinConnectionAt hθ h
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Fin 2 → ℂ :=
    ((Matrix.mulVecBilin ℝ ℝ).flip c).comp (flatSpinForm (θ x))
  have key := sum_flatMatrix_mulVec_eq b hb L
  refine key.trans (Finset.sum_congr rfl fun k _ => ?_)
  change flatMatrix _ *ᵥ (((I / 2 * (θ x ![EuclideanSpace.single k (1 : ℝ)] : ℂ)) •
    (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ c) = _
  rw [smul_mulVec, one_mulVec, mulVec_smul]

/-- Clifford multiplication by a non-zero vector has no kernel. -/
theorem flatMatrix_mulVec_eq_zero_iff {v : EuclideanSpace ℝ (Fin 4)} {c : Fin 2 → ℂ}
    (hv : v ≠ 0) : flatMatrix v *ᵥ c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
  have h2 := congrArg (fun w => (flatMatrix v)ᴴ *ᵥ w) h
  simp only [mulVec_mulVec, mulVec_zero, conjTranspose_flatMatrix_mul, smul_mulVec, one_mulVec,
    smul_eq_zero, Complex.ofReal_eq_zero, inner_self_eq_zero] at h2
  exact h2.resolve_left hv

end SpincStructureFour

end Manifold
