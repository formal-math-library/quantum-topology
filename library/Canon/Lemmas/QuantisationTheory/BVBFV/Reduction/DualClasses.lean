/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Forms
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing

/-!
# The dual classes of a smaller space of residual fields

Matrices between two spaces of residual fields that keep the form degree and the pairing, commute
with the differentials of the forms and send every cycle to a cohomologous cycle also send every
closed combination of the dual forms to a cohomologous one: two such combinations integrate alike
against every class, and the pairing of classes is nondegenerate.

## Main results

* `QuantisationTheory.BVBFV.classB_eq_of_classA_eq`: the class law of the dual forms follows from
  that of the forms.
-/

open scoped Manifold ContDiff
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}

/-- Forms with Dirichlet conditions with the same values are equal. -/
theorem relativeForms_ext {t : Set P.N} {q : ℕ}
    {η : Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q}
    {η' : Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q}
    (h : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))), η.1 x w = η'.1 x w) : η = η' :=
  Subtype.ext (funext fun x => ContinuousAlternatingMap.ext (h x))

/-- Moving coefficients on both sides by matrices that keep the pairing keeps their pairing. -/
theorem sum_mul_of_pairing {R R' : Type} [Fintype R] [Fintype R'] [DecidableEq R']
    {A B : R' → R → ℝ} (h : ∀ t t', ∑ r, A t r * B t' r = if t = t' then 1 else 0)
    (a b : R' → ℝ) :
    ∑ r, (∑ t, b t * B t r) * (∑ t, a t * A t r) = ∑ t, b t * a t := by
  calc ∑ r, (∑ t, b t * B t r) * (∑ t, a t * A t r)
      = ∑ t, ∑ t', b t * (a t' * ∑ r, A t' r * B t r) := by
        simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, b t * a t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [h]

open Classical in
/-- **The class law of the dual forms follows from that of the forms**: if `M true` keeps the form
degree, commutes with the differentials and moves no class, and pairs with `M false` to the
identity, then `M false` moves no class. -/
theorem classB_eq_of_classA_eq (M : Bool → W'.Res → W.Res → ℝ)
    (hdeg : ∀ t r, W.deg r ≠ W'.deg t → M true t r = 0)
    (hpair : ∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0)
    (hD : ∀ t s, ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s)
    (hA : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
      (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
        β.1.1 x w = ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
      P.classA q β = P.classA q β')
    (q : ℕ) (b : W'.Res → ℝ) (β' β : P.closedB q)
    (hval : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w = ∑ t, b t * wedgeValue [⟨n + 1 - W'.deg t, (W'.chiDual t).1 x⟩] w ∧
      β.1.1 x w =
        ∑ r, (∑ t, b t * M false t r) * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w) :
    P.classB q β = P.classB q β' := by
  by_cases hq : n + 1 < q
  · exact (P.cohomologyB_eq_zero hq _).trans (P.cohomologyB_eq_zero hq _).symm
  obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := p) (by omega) _ fun y => ?_)
  obtain ⟨α, rfl⟩ := classA_surjective P _ y
  obtain ⟨a, ha, hcyc, α', hα', hα'val⟩ := W'.exists_cycle p α
  let a₂ : W.Res → ℝ := fun r => ∑ t, a t * M true t r
  have ha₂ : IsHomogeneous W p a₂ := fun r hr => Finset.sum_eq_zero fun t _ => by
    by_cases ht : W'.deg t = p
    · rw [hdeg t r (ht ▸ hr), mul_zero]
    · rw [ha t ht, zero_mul]
  have hzero : differentialA W a₂ = 0 := funext fun s => by
    rw [differentialA_apply]
    calc ∑ r, (∑ t, a t * M true t r) * W.differential r s
        = ∑ t, a t * ∑ r, M true t r * W.differential r s := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ u, (∑ t, a t * W'.differential t u) * M true u s := by
          simp only [hD, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := Finset.sum_eq_zero fun u _ => by rw [hcyc u, zero_mul]
  let γ : P.closedA p := ⟨formA W p a₂, LinearMap.mem_ker.2 (by
    rw [extDeriv_formA W p a₂ ha₂, hzero, map_zero]
    rfl)⟩
  have hγ : P.classA p γ = P.classA p α :=
    (hA p a α' γ ha fun x w => ⟨hα'val x w, formA_apply W p a₂ x w⟩).trans hα'
  let b₂ : W.Res → ℝ := fun r => ∑ t, b t * M false t r
  have e₁ : classPairing P p (n + 1 - p) (P.classB _ β) (P.classA p α) = ∑ r, b₂ r * a₂ r := by
    rw [← hγ, classPairing_apply,
      show β.1 = formB W (n + 1 - p) b₂ from
        relativeForms_ext fun x w => (hval x w).2.trans (formB_apply W _ b₂ x w).symm]
    exact wedgeIntegral_form W hp a₂ b₂ ha₂
  have e₂ : classPairing P p (n + 1 - p) (P.classB _ β') (P.classA p α) = ∑ t, b t * a t := by
    rw [← hα', classPairing_apply,
      show β'.1 = formB W' (n + 1 - p) b from
        relativeForms_ext fun x w => (hval x w).1.trans (formB_apply W' _ b x w).symm,
      show α'.1 = formA W' p a from
        relativeForms_ext fun x w => (hα'val x w).trans (formA_apply W' _ a x w).symm]
    exact wedgeIntegral_form W' hp a b ha
  rw [map_sub, LinearMap.sub_apply, e₁, e₂, sum_mul_of_pairing hpair a b, sub_self]

end QuantisationTheory.BVBFV

end
