/-
Charge conjugation of the Seiberg-Witten equations at a point.
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Canon.SeibergWitten.Monopole
import Canon.SeibergWitten.LinearizationSymbol
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# Charge conjugation at a point

In the frame model the spin-c structures of `u` and of `-u` have the quaternions as common space
of spinors, with conjugate complex structures: the direction of `-u` is minus the one of `u`.
Hence the change `(ψ, a) ↦ (ψ, -a)` of configurations carries the Seiberg-Witten equations of
`u`, perturbed by `η`, to those of `-u`, perturbed by `-η`, and `(φ, b, f) ↦ (φ, -b, -f)` carries
the linearised operators into each other.

## Main definitions and results

* `SeibergWitten.conjugateMap V`: the map `(ψ, v) ↦ (ψ, -v)`.
* `SeibergWitten.conjugateJet J`: the same map on values and derivatives.
* `SeibergWitten.seibergWittenAt_neg_field`: the equations.
* `SeibergWitten.linearizationSymbol_neg_field`: the linearised operator.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten

section Algebra

/-- The opposite vector as an imaginary quaternion. -/
theorem imQ_neg (v : Fin 3 → ℝ) : imQ (-v) = -imQ v := by
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The opposite vector gives the conjugate complex structure. -/
theorem spinorSMul_neg_vec (n : Fin 3 → ℝ) (z : ℂ) (ψ : ℍ[ℝ]) :
    spinorSMul (-n) z ψ = spinorSMul n (starRingEnd ℂ z) ψ := by
  simp [spinorSMul, imQ_neg]

/-- Multiplication by `i` for the opposite vector. -/
theorem spinorSMul_neg_vec_I (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    spinorSMul (-n) Complex.I ψ = -spinorSMul n Complex.I ψ := by
  simp [spinorSMul, imQ_neg]

/-- The opposite vector gives the conjugate Hermitian product. -/
theorem spinorInner_neg_vec (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    spinorInner (-n) ψ φ = starRingEnd ℂ (spinorInner n ψ φ) := by
  apply Complex.ext
  · simp [spinorInner]
  · simp only [spinorInner, spinorSMul_neg_vec_I, star_neg, mul_neg, Quaternion.re_neg,
      Complex.conj_im]

/-- The quadratic map of the opposite vector is the conjugate one. -/
theorem quadratic_neg_vec (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadratic (-n) ψ v = starRingEnd ℂ (quadratic n ψ v) := by
  simp [quadratic, spinorInner_neg_vec, map_mul, map_ofNat]

/-- The polarised quadratic map of the opposite vector is the conjugate one. -/
theorem quadraticPolar_neg_vec (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    quadraticPolar (-n) ψ φ v = starRingEnd ℂ (quadraticPolar n ψ φ v) := by
  simp [quadraticPolar, quadratic_neg_vec, map_mul, map_ofNat]

end Algebra

section Maps

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Charge conjugation `(ψ, v) ↦ (ψ, -v)` of the values of a configuration or of a triple. -/
def conjugateMap : ℍ[ℝ] × V →L[ℝ] ℍ[ℝ] × V :=
  (ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap (-ContinuousLinearMap.id ℝ V)

variable {V}

/-- The spinor is unchanged and the other component changes its sign. -/
theorem conjugateMap_apply (p : ℍ[ℝ] × V) : conjugateMap V p = (p.1, -p.2) :=
  rfl

/-- Charge conjugation is an involution. -/
theorem conjugateMap_conjugateMap (p : ℍ[ℝ] × V) : conjugateMap V (conjugateMap V p) = p := by
  simp [conjugateMap_apply]

/-- A value vanishes exactly when its conjugate does. -/
theorem conjugateMap_eq_zero_iff (p : ℍ[ℝ] × V) : conjugateMap V p = 0 ↔ p = 0 := by
  simp [conjugateMap_apply, Prod.ext_iff]

/-- Charge conjugation of a first order jet: of the value and of the derivatives. -/
def conjugateJet (J : (ℍ[ℝ] × V) × (Fin 3 → ℍ[ℝ] × V)) : (ℍ[ℝ] × V) × (Fin 3 → ℍ[ℝ] × V) :=
  (conjugateMap V J.1, fun i => conjugateMap V (J.2 i))

/-- Charge conjugation of jets is an involution. -/
theorem conjugateJet_conjugateJet (J : (ℍ[ℝ] × V) × (Fin 3 → ℍ[ℝ] × V)) :
    conjugateJet (conjugateJet J) = J := by
  simp [conjugateJet, conjugateMap_conjugateMap]

end Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)

/-- The direction of the opposite field is the opposite one. -/
theorem direction_opposite : direction he (-u) = -direction he u := by
  funext x i
  simp [direction]

omit [IsManifold I ∞ M] in
/-- The derivative along the frame of the opposite function. -/
theorem frameDeriv_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 3)
    (f : M → V) (x : M) : frameDeriv e i (-f) x = -frameDeriv e i f x := by
  unfold frameDeriv
  rw [mfderiv_neg]
  rfl

/-- The covariant derivative is that of the opposite field and the opposite gauge field. -/
theorem spinorDeriv_neg_field (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    spinorDeriv he (-u) x (-a) ψ dψ i = spinorDeriv he u x a ψ dψ i := by
  have hf : (fun y => imQ (direction he (-u) y)) = -fun y => imQ (direction he u y) := by
    funext y
    rw [direction_opposite, Pi.neg_apply, imQ_neg]
    rfl
  rw [spinorDeriv, spinorDeriv, hf, frameDeriv_neg]
  simp only [direction_opposite, Pi.neg_apply, imQ_neg, mul_neg, neg_mul, neg_neg, neg_div,
    neg_smul, smul_neg]

/-- The Dirac operator is that of the opposite field and the opposite gauge field. -/
theorem dirac_neg_field (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he (-u) x (-a) ψ dψ = dirac he u x a ψ dψ := by
  simp only [dirac, spinorDeriv_neg_field]

/-- The curvature changes its sign. -/
theorem curvature_neg_field (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature he (-u) x (-a) (-da) i j = -curvature he u x a da i j := by
  simp only [curvature, direction_opposite, frameDeriv_neg, Pi.neg_apply, map_neg,
    LinearMap.neg_apply, neg_neg, neg_dotProduct, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Charge conjugation of the equations.** -/
theorem seibergWittenAt_neg_field (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he (-u) (-η) x (conjugateJet J) =
      conjugateMap (Fin 3 → ℝ) (seibergWittenAt he u η x J) := by
  simp only [seibergWittenAt, conjugateJet, conjugateMap_apply, dirac_neg_field]
  refine Prod.ext rfl (funext fun k => ?_)
  have hda : (fun i => -(J.2 i).2) = -fun i => (J.2 i).2 := rfl
  simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, direction_opposite,
    quadratic_neg_vec, Complex.conj_im, hda, curvature_neg_field]
  ring

/-- **Charge conjugation of the linearised operator.** -/
theorem linearizationSymbol_neg_field (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he (-u) x ψ (-a) (conjugateJet J) =
      conjugateMap ((Fin 3 → ℝ) × ℝ) (linearizationSymbol he u x ψ a J) := by
  have hc : clifford (-J.1.2.1) ψ = -clifford J.1.2.1 ψ := by simp [clifford, imQ_neg]
  have hs : spinorSMul (direction he u x) Complex.I (-clifford J.1.2.1 ψ) =
      -spinorSMul (direction he u x) Complex.I (clifford J.1.2.1 ψ) := by simp [spinorSMul]
  simp only [linearizationSymbol, conjugateJet, conjugateMap_apply, Prod.neg_mk, Prod.fst_neg,
    Prod.snd_neg]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSpinor, dirac_neg_field, direction_opposite, Pi.neg_apply,
      spinorSMul_neg_vec_I, hc, hs, neg_neg, neg_smul, smul_neg]
  · simp only [linearizationForm, direction_opposite, Pi.neg_apply, quadraticPolar_neg_vec,
      Complex.conj_im, mul_neg, Finset.sum_neg_distrib]
    ring
  · simp only [linearizationFunction, direction_opposite, Pi.neg_apply, spinorInner_neg_vec,
      Complex.conj_im, mul_neg, ← neg_add, Finset.sum_neg_distrib]
    ring

end SeibergWitten
