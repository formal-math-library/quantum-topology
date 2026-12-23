/-
Linearity of the pointwise linearised Seiberg-Witten operator.
-/
import Canon.SeibergWitten.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.Dirac

/-!
# Linearity of the linearised operator at a point

The map `SeibergWitten.linearizationSymbol he u x ψ a` is real linear in the first-order jet.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

theorem linearizationSpinor_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (φ φ' : ℍ[ℝ])
    (b b' : Fin 3 → ℝ) (f f' : ℝ) (dφ dφ' : Fin 3 → ℍ[ℝ]) :
    linearizationSpinor he u x ψ a (φ + φ') (b + b') (f + f') (dφ + dφ') =
      linearizationSpinor he u x ψ a φ b f dφ + linearizationSpinor he u x ψ a φ' b' f' dφ' := by
  simp only [linearizationSpinor, dirac_add, clifford_add_left, spinorSMul_add, add_smul, smul_add]
  abel

theorem linearizationSpinor_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (c : ℝ) (φ : ℍ[ℝ])
    (b : Fin 3 → ℝ) (f : ℝ) (dφ : Fin 3 → ℍ[ℝ]) :
    linearizationSpinor he u x ψ a (c • φ) (c • b) (c • f) (c • dφ) =
      c • linearizationSpinor he u x ψ a φ b f dφ := by
  simp only [linearizationSpinor, dirac_smul, clifford_smul_left, spinorSMul_smul, smul_sub,
    smul_add, smul_comm c, smul_eq_mul, mul_smul]

theorem linearizationForm_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (φ φ' : ℍ[ℝ]) (b b' : Fin 3 → ℝ)
    (db db' : Fin 3 → Fin 3 → ℝ) (df df' : Fin 3 → ℝ) (k : Fin 3) :
    linearizationForm he u x ψ (φ + φ') (b + b') (db + db') (df + df') k =
      linearizationForm he u x ψ φ b db df k + linearizationForm he u x ψ φ' b' db' df' k := by
  simp only [linearizationForm, quadraticPolar_eq, spinorInner_add_right, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Complex.add_im, Complex.ofReal_add]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.mul_re]
  ring

theorem linearizationForm_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (c : ℝ) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ)
    (db : Fin 3 → Fin 3 → ℝ) (df : Fin 3 → ℝ) (k : Fin 3) :
    linearizationForm he u x ψ (c • φ) (c • b) (c • db) (c • df) k =
      c * linearizationForm he u x ψ φ b db df k := by
  simp only [linearizationForm, quadraticPolar_eq, spinorInner_smul_right, Pi.smul_apply,
    smul_eq_mul, mul_sub, mul_add, Finset.mul_sum]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.mul_re]
  have h : ∀ m, structureFunction he (k + 1) (k + 2) m x * (c * b m) =
      c * (structureFunction he (k + 1) (k + 2) m x * b m) := fun m => by ring
  simp only [h]
  ring

theorem linearizationFunction_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (φ φ' : ℍ[ℝ]) (b b' : Fin 3 → ℝ)
    (db db' : Fin 3 → Fin 3 → ℝ) :
    linearizationFunction he u x ψ (φ + φ') (b + b') (db + db') =
      linearizationFunction he u x ψ φ b db + linearizationFunction he u x ψ φ' b' db' := by
  simp only [linearizationFunction, spinorInner_add_left, Pi.add_apply, mul_add,
    Finset.sum_add_distrib, Complex.add_im]
  ring

theorem linearizationFunction_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (c : ℝ) (φ : ℍ[ℝ]) (b : Fin 3 → ℝ)
    (db : Fin 3 → Fin 3 → ℝ) :
    linearizationFunction he u x ψ (c • φ) (c • b) (c • db) =
      c * linearizationFunction he u x ψ φ b db := by
  have h : ∀ i, (c • db) i i + frameDivergence he i x * (c • b) i =
      c * (db i i + frameDivergence he i x * b i) := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [linearizationFunction, spinorInner_smul_left, h, ← Finset.mul_sum]
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- The pointwise linearised operator is additive in the jet. -/
theorem linearizationSymbol_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J J' : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x ψ a (J + J') =
      linearizationSymbol he u x ψ a J + linearizationSymbol he u x ψ a J' :=
  Prod.ext (linearizationSpinor_add he u x ψ a J.1.1 J'.1.1 J.1.2.1 J'.1.2.1 J.1.2.2 J'.1.2.2
      (fun i => (J.2 i).1) (fun i => (J'.2 i).1))
    (Prod.ext (funext fun k => linearizationForm_add he u x ψ J.1.1 J'.1.1 J.1.2.1 J'.1.2.1
        (fun i => (J.2 i).2.1) (fun i => (J'.2 i).2.1) (fun i => (J.2 i).2.2)
        (fun i => (J'.2 i).2.2) k)
      (linearizationFunction_add he u x ψ J.1.1 J'.1.1 J.1.2.1 J'.1.2.1
        (fun i => (J.2 i).2.1) (fun i => (J'.2 i).2.1)))

/-- The pointwise linearised operator commutes with real scalars. -/
theorem linearizationSymbol_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ) (c : ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x ψ a (c • J) = c • linearizationSymbol he u x ψ a J :=
  Prod.ext (linearizationSpinor_smul he u x ψ a c J.1.1 J.1.2.1 J.1.2.2 (fun i => (J.2 i).1))
    (Prod.ext (funext fun k => linearizationForm_smul he u x ψ c J.1.1 J.1.2.1
        (fun i => (J.2 i).2.1) (fun i => (J.2 i).2.2) k)
      (linearizationFunction_smul he u x ψ c J.1.1 J.1.2.1 (fun i => (J.2 i).2.1)))

end SeibergWitten
