/-
First lemmas: change of the field inside one spin-c structure.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Change of the field inside one spin-c structure: first lemmas
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix Filter Module

noncomputable section

namespace SeibergWitten

section Algebra

/-- Multiplication by `G` is complex linear from the structure of `n` to that of the conjugated
vector. -/
theorem spinorSMul_conjVec_mul {G : ℍ[ℝ]} (hG : normSq G = 1) (n : Fin 3 → ℝ) (z : ℂ)
    (ψ : ℍ[ℝ]) : spinorSMul (conjVec G n) z (ψ * G) = spinorSMul n z ψ * G := by
  simp only [spinorSMul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_imQ_conjVec hG,
    Quaternion.mul_coe_eq_smul]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The curvature of the transported gauge field is the curvature of the gauge field. -/
theorem curvature_conjugationForm
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    curvature he u' x (a + conjugationForm he u g x)
        (fun i => da i + frameDeriv e i (conjugationForm he u g) x) (k + 1) (k + 2) =
      curvature he u x a da (k + 1) (k + 2) := by
  have h1 := congrFun (congrArg Prod.snd (seibergWittenAt_conjugationJet hdir hn hg hg1 h 0 x
    ((0, a), fun i => (0, da i)))) k
  have h0 : ∀ n v, quadratic n 0 v = 0 := fun n v => by
    simp [quadratic, spinorInner, clifford, Complex.ext_iff]
  simp only [seibergWittenAt, conjugationJet, zero_mul, h0] at h1
  linarith

end SeibergWitten
