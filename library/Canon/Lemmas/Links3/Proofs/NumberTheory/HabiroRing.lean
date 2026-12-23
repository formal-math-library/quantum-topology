import Canon.Algebra.BigOperators.QPochhammer
import Canon.NumberTheory.HabiroRing.Basic
import Canon.Other.Proofs.QuantumInvariant.HabiroRing.Evaluation
import Mathlib.RingTheory.Polynomial.Tower

/-!
# The Habiro ring and the finite `q`-Pochhammer symbols

`Canon.HabiroRing R` and `Polynomial.CyclotomicCompletion R` are both the inverse limit of the
rings `R[q] / ((q; q)_n)`, for every commutative ring `R`, and `HabiroRing` is the second one for
`R = ℤ`.  They are identified by the residues modulo `(q; q)_n`, and the identification keeps the
values at complex roots of unity.

## Main results

* `Published3.Links.qPochhammer_eq_qPochhammerSelf`: the symbols `(q; q)_n`.
* `Published3.Links.existsUnique_cyclotomicCompletion_equiv`: the completions of `R[q]`.
* `Published3.Links.existsUnique_habiroRing_equiv`: the Habiro rings, with their evaluations.
-/

open Polynomial

namespace Published3.Links

/-- The two finite `q`-Pochhammer symbols `(q; q)_n = (1 - q) ⋯ (1 - q ^ n)` agree for every element
`q` of a commutative ring. -/
theorem qPochhammer_eq_qPochhammerSelf {A : Type*} [CommRing A] (q : A) (n : ℕ) :
    Canon.qPochhammer q n = qPochhammerSelf q n := by
  rw [Canon.qPochhammer, qPochhammerSelf, Finset.range_eq_Ico,
    Finset.prod_Ico_add' (fun i => 1 - q ^ i) 0 n 1, zero_add]
  rfl

/-- **The completions of `R[q]` along the ideals `((q; q)_n)` agree.**  For every commutative ring
`R` exactly one ring isomorphism keeps the residues: an element and its image have the same
representatives modulo `(q; q)_n`, for every `n`. -/
theorem existsUnique_cyclotomicCompletion_equiv (R : Type*) [CommRing R] :
    ∃! e : Canon.HabiroRing R ≃+* CyclotomicCompletion R, ∀ (f : Canon.HabiroRing R) (n : ℕ)
      (p : R[X]), (e f).1 n = Ideal.Quotient.mk _ p ↔
        Canon.HabiroRing.proj n f = Ideal.Quotient.mk _ p := by
  refine ⟨{ toFun f := ⟨f.1, fun m n h => f.2 h⟩
            invFun f := ⟨f.1, fun m n h => f.2 m n h⟩
            map_mul' _ _ := rfl
            map_add' _ _ := rfl
            left_inv _ := rfl
            right_inv _ := rfl }, fun f n p => Iff.rfl, fun e he => RingEquiv.ext fun f => ?_⟩
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (Canon.HabiroRing.proj n f)
  exact ((he f n p).2 hp.symm).trans hp

/-- **The Habiro rings agree.**  The only ring isomorphism that keeps the residues modulo `(q; q)_n`
also keeps the values at all complex roots of unity. -/
theorem existsUnique_habiroRing_equiv :
    ∃! e : Canon.HabiroRing ℤ ≃+* HabiroRing,
      (∀ (f : Canon.HabiroRing ℤ) (n : ℕ) (p : ℤ[X]), (e f).component n = Ideal.Quotient.mk _ p ↔
        Canon.HabiroRing.proj n f = Ideal.Quotient.mk _ p) ∧
      ∀ (ζ : CommGroup.torsion ℂˣ) (h : IsOfFinOrder ((ζ : ℂˣ) : ℂ)) (f : Canon.HabiroRing ℤ),
        (HabiroRing.evalRootOfUnity ζ (e f) : ℂ) = Canon.HabiroRing.eval ((ζ : ℂˣ) : ℂ) h f := by
  obtain ⟨e, he, huniq⟩ := existsUnique_cyclotomicCompletion_equiv ℤ
  refine ⟨e, ⟨he, fun ζ h f => ?_⟩, fun e' he' => huniq e' he'.1⟩
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (Canon.HabiroRing.proj (orderOf (ζ : ℂˣ)) f)
  have h₁ : HabiroRing.evalRootOfUnity ζ (e f) =
      aeval (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
        Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) p := by
    rw [HabiroRing.evalRootOfUnity, RingHom.comp_apply]
    exact congrArg _ ((he f _ p).2 hp.symm)
  have h₂ : Canon.HabiroRing.eval ((ζ : ℂˣ) : ℂ) h f = aeval ((ζ : ℂˣ) : ℂ) p := by
    have hp' : Canon.HabiroRing.proj (orderOf ((ζ : ℂˣ) : ℂ)) f = Ideal.Quotient.mk _ p := by
      rw [orderOf_units, hp]
    rw [Canon.HabiroRing.eval, RingHom.comp_apply, hp']
    rfl
  rw [h₁, h₂]
  exact (aeval_algebraMap_apply ℂ (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
    Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) p).symm

end Published3.Links
