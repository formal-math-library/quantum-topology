import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.ValueIdentity

/-!
# Traces of words as values of the family

If the formal image of a regular parameter has as coefficients the traces of the series of a word
on a preserved subspace, then at every parameter of the domain the trace of the word on the
subspace is the value of that regular parameter.

## Main results

* `Canon.FiniteType.KZ.trace_restrict_wordOperator_eq_value`
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open QuantumGroup (RegularRing regularVar formalExp)

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] {n : ℕ} {κ : Type*} {t : g ⊗[ℂ] g}
  {c : κ → Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V)}
  {Φ : (PowerSeries (EnvelopingPower ℂ g 3))ˣ} {E : (PowerSeries (EnvelopingPower ℂ g 2))ˣ}

/-- The trace of a word at `ℏ` is the value at `exp (a ℏ)` of the regular parameter whose formal
image has the traces of the series of the word as coefficients. -/
theorem trace_restrict_wordOperator_eq_value (hΦ : Φ.val = associatorAt t kzSeries)
    (hE : E.val = halfExp t) (S : Submodule ℂ (⨂[ℂ] _ : Fin (n + 1), V)) (w : List (Fin n ⊕ κ))
    (hS : ∀ z ∈ braidDomain V (n + 1) t, ∀ v ∈ S, wordOperator t c w z v ∈ S)
    (φ : RegularRing →+* PowerSeries ℂ) {a : ℂ}
    (hφ : φ regularVar = (formalExp a : PowerSeries ℂ)) {b : RegularRing}
    (hb : ∀ k, PowerSeries.coeff k (φ b) = LinearMap.trace ℂ S
      ((PowerSeries.coeff k (wordSeries c Φ E w)).restrict
        (coeff_wordSeries_mem hΦ hE S w hS k)))
    {ℏ : ℂ} (hℏ : ℏ ∈ braidDomain V (n + 1) t) (ψ : RegularRing →+* ℂ)
    (hψ : ψ regularVar = Complex.exp (a * ℏ)) :
    LinearMap.trace ℂ S ((wordOperator t c w ℏ).restrict (hS ℏ hℏ)) = ψ b := by
  obtain ⟨f, hf, hf', hT⟩ := exists_trace_restrict_wordOperator (c := c) hΦ hE S w
  rw [← hf' ℏ (hS ℏ hℏ)]
  refine QuantumGroup.eq_regularRing_value_of_taylor_eq isOpen_braidDomain
    isPreconnected_braidDomain zero_mem_braidDomain hf φ hφ ?_ hℏ ψ hψ
  exact PowerSeries.ext fun k => by
    rw [PowerSeries.coeff_mk, hb k]; exact hT k _

end Canon.FiniteType.KZ
