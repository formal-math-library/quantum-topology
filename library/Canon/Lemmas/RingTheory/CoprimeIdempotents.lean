import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Idempotents from pairwise coprime ideals

A ring in which finitely many pairwise coprime ideals have intersection zero is the product of the
quotients by these ideals, so it has idempotents that cut out the factors.

## Main result

* `CompleteOrthogonalIdempotents.exists_of_isCoprime`
-/

/-- **Pairwise coprime ideals with intersection zero** split the ring by idempotents. -/
theorem CompleteOrthogonalIdempotents.exists_of_isCoprime {R ι : Type*} [CommRing R] [Fintype ι]
    {I : ι → Ideal R} (hI : Pairwise (Function.onFun IsCoprime I)) (h : ⨅ l, I l = ⊥) :
    ∃ e : ι → R, CompleteOrthogonalIdempotents e ∧ ∀ l, ∀ r ∈ I l, r * e l = 0 := by
  classical
  let f : R →+* ∀ l, R ⧸ I l := RingHom.pi fun l => Ideal.Quotient.mk (I l)
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun r hr =>
    h.le (Ideal.mem_iInf.2 fun l => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hr l))
  choose e he using fun l => Ideal.pi_quotient_surjective hI (Pi.single l 1)
  refine ⟨e, (CompleteOrthogonalIdempotents.map_injective_iff f hf).1 ?_, fun l r hr => hf ?_⟩
  · convert CompleteOrthogonalIdempotents.single fun l => R ⧸ I l with l
    exact funext (he l)
  · rw [map_zero, map_mul]
    refine funext fun j => ?_
    by_cases hj : j = l
    · subst hj
      exact mul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.2 hr) _
    · exact mul_eq_zero_of_right _ ((he l j).trans (Pi.single_eq_of_ne hj _))
