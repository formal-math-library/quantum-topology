/-
Classical limits of algebras over the formal power series, and their completions.
-/
import Canon.Lemmas.Hadic.CompletionQuantization
import Canon.Lemmas.Hadic.Sum
import Canon.Lemmas.Poisson.TopologicallyFree
import Canon.RingTheory.Poisson.ClassicalLimit

/-!
# Classical limits and quantizations

Let `k` be a field.  An algebra over `k⟦h⟧` has a given Poisson algebra as classical limit at `h`
exactly when it embeds in its completion and the completion is a quantization of the Poisson
algebra.  The quantizations are the complete algebras among these.

## Main results

* `PoissonAlgebra.IsClassicalLimit.exists_quantization_completion`: the completion.
* `PoissonAlgebra.isClassicalLimit_iff_exists_quantization_completion`: the classical limit in terms
  of the completion.
* `PoissonAlgebra.isClassicalLimit_and_isAdicComplete_iff`: complete algebras.
-/

open PowerSeries

namespace PoissonAlgebra

variable {k A₀ A : Type*} [Field k] [CommRing A₀] [Algebra k A₀] [Ring A] [Algebra k⟦X⟧ A]
  {P : PoissonAlgebra k A₀} {π : A →+* A₀}

/-- **The completion is a quantization** of the classical limit. -/
theorem IsClassicalLimit.exists_quantization_completion
    (h : P.IsClassicalLimit constantCoeff π (X : k⟦X⟧)) :
    ∃ Q : P.Quantization (Hadic.completion k A),
      ∀ a, Q.reduction (Hadic.toCompletion k A a) = π a := by
  obtain ⟨hsurj, hker, halg, hreg, -, hP⟩ := h
  obtain ⟨P', Q, hQ, hP'⟩ := Hadic.exists_quantization_completion π halg hsurj
    (fun s => by simp only [hker, eq_comm]) fun s hs => hreg (by simpa using hs)
  refine ⟨⟨Q.toDeformationQuantization, fun a b c hc => ?_⟩, hQ⟩
  rw [← Q.inducesBracket a b c hc]
  obtain ⟨x, hx⟩ := hsurj (Q.reduction a)
  obtain ⟨y, hy⟩ := hsurj (Q.reduction b)
  obtain ⟨z, hz⟩ := (hker (x * y - y * x)).1 (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])
  rw [← hx, ← hy, hP x y z hz, hP' x y z hz]

/-- **The classical limit in terms of the completion.**  An algebra has `(A₀, P)` as classical limit
along `π` exactly when it embeds in its completion and the completion is a quantization of `(A₀, P)`
whose reduction is `π` on the algebra. -/
theorem isClassicalLimit_iff_exists_quantization_completion :
    P.IsClassicalLimit constantCoeff π (X : k⟦X⟧) ↔
      Function.Injective (Hadic.toCompletion k A) ∧
        ∃ Q : P.Quantization (Hadic.completion k A),
          ∀ a, Q.reduction (Hadic.toCompletion k A a) = π a := by
  constructor
  · intro h
    have := h.2.2.2.2.1
    exact ⟨Hadic.toCompletion_injective k A, h.exists_quantization_completion⟩
  · rintro ⟨hinj, Q, hQ⟩
    refine ⟨fun c => ?_, fun a => ⟨fun ha => ?_, ?_⟩, fun r => ?_, fun a b hab => ?_, ?_,
      fun a b z hz => ?_⟩
    · obtain ⟨x, rfl⟩ := Q.reduction_surjective c
      obtain ⟨s, y, rfl⟩ := Hadic.exists_eq_toCompletion_add_smul k A x 1
      exact ⟨s, by rw [pow_one, map_add, Q.reduction_X_smul, add_zero, hQ]⟩
    · obtain ⟨y, hy⟩ := (Q.reduction_eq_zero_iff _).1 ((hQ a).trans ha)
      have h0 : Ideal.Quotient.mk (Hadic.powIdeal k A 1) a = 0 := by
        rw [← Hadic.toCompletion_apply, hy]
        simpa using Hadic.pow_smul_quotient k A le_rfl (y.1 1)
      obtain ⟨b, hb⟩ := (Hadic.mem_powIdeal k A).1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
      exact ⟨b, by rw [← hb, pow_one]⟩
    · rintro ⟨b, rfl⟩
      rw [← hQ, map_smul, Q.reduction_X_smul]
    · rw [← hQ, AlgHom.commutes, Q.reduction_algebraMap]
    · refine hinj (Q.isSMulRegular ?_)
      show _ • _ = _ • _
      rw [← map_smul, ← map_smul]
      exact congrArg _ hab
    · refine (Hadic.isHausdorff_span_iff _).2 fun a ha => hinj ?_
      rw [map_zero]
      refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 Q.isHausdorff _ fun n => ?_
      obtain ⟨b, hb⟩ := ha n
      exact ⟨Hadic.toCompletion k A b, by rw [← map_smul, ← hb]⟩
    · rw [← hQ, ← hQ, ← hQ]
      exact Q.inducesBracket _ _ _ (by rw [← map_mul, ← map_mul, ← map_sub, hz, map_smul])

/-- **Quantizations are the complete algebras** among those of which the Poisson algebra is the
classical limit. -/
theorem isClassicalLimit_and_isAdicComplete_iff :
    P.IsClassicalLimit constantCoeff π (X : k⟦X⟧) ∧ IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A ↔
      ∃ Q : P.Quantization A, Q.reduction = π := by
  constructor
  · rintro ⟨h, hA⟩
    obtain ⟨Q, -⟩ := h.exists_quantization_completion
    obtain ⟨hsurj, hker, halg, -, -, hP⟩ := h
    exact ⟨⟨⟨π, halg, hsurj, hker, Q.topologicallyFree.map
      (Hadic.toCompletionEquiv k A).toLinearEquiv.trans⟩, hP⟩, rfl⟩
  · rintro ⟨Q, rfl⟩
    have h : P.IsClassicalLimit constantCoeff Q.reduction (X : k⟦X⟧) :=
      ⟨Q.reduction_surjective, Q.reduction_eq_zero_iff, Q.reduction_algebraMap, Q.isSMulRegular,
        Q.isHausdorff, Q.inducesBracket⟩
    obtain ⟨Q', -⟩ := h.exists_quantization_completion
    obtain ⟨e⟩ := Q.topologicallyFree
    obtain ⟨e'⟩ := Q'.topologicallyFree
    have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Hadic.completion k A) :=
      { Hadic.isHausdorff_completion k A, Hadic.isPrecomplete_completion k A with }
    exact ⟨h, Hadic.isAdicComplete_of_linearEquiv (X : k⟦X⟧) (e'.trans e.symm)⟩

end PoissonAlgebra
