/-
Unitary propagators and the spectral flow they define.
-/
import Canon.Lemmas.Quantum.Lattice.PathTerms
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Unitary propagators

A path with a unitary propagator is self-adjoint on `[0, 1]`, so it has only one; hence the
spectral flow is the conjugation by any propagator of minus its generator.

* `Quantum.SpectralFlow.IsPropagator.isSelfAdjoint`: the generator of unitaries is self-adjoint.
* `Quantum.SpectralFlow.IsPropagator.eqOn`: propagators from one time agree on `[0, 1]`.
* `Quantum.SpectralFlow.IsPropagator.map`: propagators pass through star homomorphisms.
* `Quantum.SpectralFlow.flow_eq_conj`: the flow is `a ↦ U* a U` for a propagator of `-D`.
* `Quantum.SpectralFlow.flow_neg_eq_conj`: for a propagator of `D` it is the flow of `-W`.
-/

open Set
open scoped CStarAlgebra

namespace Quantum.SpectralFlow

variable {A : Type*} [CStarAlgebra A] {D D' : ℝ → A} {s : ℝ} {U V : ℝ → A}

/-- The derivative of the adjoint of a propagator. -/
theorem IsPropagator.hasDerivWithinAt_star (h : IsPropagator D s U) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => star (U r)) (Complex.I • (star (U t) * star (D t))) (Icc 0 1) t :=
  (h.hasDerivWithinAt t ht).star.congr_deriv (by simp [star_smul, star_mul])

/-- A path with a unitary propagator is self-adjoint on the interval. -/
theorem IsPropagator.isSelfAdjoint (h : IsPropagator D s U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSelfAdjoint (D t) := by
  have h1 := (h.hasDerivWithinAt_star ht).mul (h.hasDerivWithinAt t ht)
  have h2 : HasDerivWithinAt (fun r => star (U r) * U r) 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t _ (1 : A)).congr
      (fun r hr => Unitary.star_mul_self_of_mem (h.mem_unitary r hr))
      (Unitary.star_mul_self_of_mem (h.mem_unitary t ht))
  have h3 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one t ht) h1 h2
  simp only [smul_mul_assoc, neg_smul, mul_neg, mul_smul_comm, ← sub_eq_add_neg, ← smul_sub,
    smul_eq_zero_iff_right Complex.I_ne_zero, sub_eq_zero] at h3
  have h4 := congrArg (fun x => U t * x * star (U t)) h3
  have hu := Unitary.mul_star_self_of_mem (h.mem_unitary t ht)
  show star (D t) = D t
  simpa only [← mul_assoc, hu, one_mul, mul_assoc (star (D t)), mul_assoc (D t), mul_one] using h4

/-- A solution of the equation of a propagator from the same value agrees with it. -/
theorem IsPropagator.eqOn_solution (hU : IsPropagator D s U) (hV1 : V s = 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V ((-Complex.I) • (D t * V t)) (Icc 0 1) t) :
    EqOn U V (Icc 0 1) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => star (U r) * V r) 0 (Icc 0 1) t := by
    intro t ht
    refine ((hU.hasDerivWithinAt_star ht).mul (hV t ht)).congr_deriv ?_
    rw [(hU.isSelfAdjoint ht).star_eq]
    simp only [smul_mul_assoc, neg_smul, mul_neg, mul_smul_comm, mul_assoc, add_neg_cancel]
  have hcon : ∀ t ∈ Icc (0 : ℝ) 1, star (U t) * V t = star (U 0) * V 0 :=
    constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt) fun t ht =>
      (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  intro t ht
  have h1 : star (U t) * V t = 1 := by
    rw [hcon t ht, ← hcon s hU.mem_Icc, hU.apply_self, hV1, star_one, mul_one]
  rw [← mul_one (U t), ← h1, ← mul_assoc, Unitary.mul_star_self_of_mem (hU.mem_unitary t ht),
    one_mul]

/-- Propagators from one time agree on the interval. -/
theorem IsPropagator.eqOn (hU : IsPropagator D s U) (hV : IsPropagator D s V) :
    EqOn U V (Icc 0 1) :=
  hU.eqOn_solution hV.apply_self hV.hasDerivWithinAt

/-- Only the values on the interval count. -/
theorem IsPropagator.congr (h : IsPropagator D s U) (hD : EqOn D' D (Icc 0 1)) :
    IsPropagator D' s U :=
  ⟨h.mem_Icc, h.mem_unitary, h.apply_self, fun t ht => by
    rw [hD ht]; exact h.hasDerivWithinAt t ht⟩

/-- The image of a propagator by a star homomorphism is a propagator. -/
theorem IsPropagator.map {B : Type*} [CStarAlgebra B] (h : IsPropagator D s U) (f : A →⋆ₐ[ℂ] B) :
    IsPropagator (fun r => f (D r)) s (fun r => f (U r)) :=
  ⟨h.mem_Icc, fun t ht => Unitary.map_mem f (h.mem_unitary t ht), by rw [h.apply_self, map_one],
    fun t ht =>
      ((({ f.toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous f } :
        A →L[ℝ] B).hasFDerivAt).comp_hasDerivWithinAt t (h.hasDerivWithinAt t ht)).congr_deriv
        (show f ((-Complex.I) • (D t * U t)) = _ by rw [map_smul, map_mul])⟩

/-- The spectral flow is the conjugation by any propagator of minus the generator of the path. -/
theorem flow_eq_conj {W : ℝ → ℝ} {H : ℝ → A} (hU : IsPropagator D s U)
    (hD : ∀ r ∈ Icc (0 : ℝ) 1, D r = -generator W (H r) (derivWithin H (Icc 0 1) r)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (a : A) : flow W H s t a = star (U t) * a * U t := by
  have hU' := hU.congr fun r hr => (hD r hr).symm
  have hex : t ∈ Icc (0 : ℝ) 1 ∧
      ∃ U, IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) s U :=
    ⟨ht, U, hU'⟩
  rw [flow, dif_pos hex, hex.2.choose_spec.eqOn hU' ht]

/-- The generator of `-W` is minus the generator of `W`. -/
theorem generator_neg_weight (W : ℝ → ℝ) (H H' : A) :
    generator (-W) H H' = -generator W H H' := by
  simp [generator, MeasureTheory.integral_neg]

/-- The conjugation by a propagator of the generator is the spectral flow of `-W`. -/
theorem flow_neg_eq_conj {W : ℝ → ℝ} {H : ℝ → A} (hU : IsPropagator D s U)
    (hD : ∀ r ∈ Icc (0 : ℝ) 1, D r = generator W (H r) (derivWithin H (Icc 0 1) r)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (a : A) : flow (-W) H s t a = star (U t) * a * U t :=
  flow_eq_conj hU (fun r hr => by rw [generator_neg_weight, neg_neg, hD r hr]) ht a

end Quantum.SpectralFlow
