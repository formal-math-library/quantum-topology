/-
Propagators whose singularity is that of the propagator with the opposite boundary conditions.
-/
import Canon.FieldTheory.BVBFV.TSymmetry
import Canon.Lemmas.Manifold.Propagator.LocalForm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSymmetric

/-!
# Propagators with a symmetric singularity

A form on pairs of points that is smooth off the diagonal is symmetric up to smooth forms if and
only if near every diagonal point of the interior it differs by a smooth form from the form that is
T-symmetric to it.

## Main results

* `StatementNotions.isSymmetricUpToSmooth_iff`
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold (IsSmoothForm IsSmoothFormOn)
open BVBFV QuantisationTheory.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {n : ℕ} {P : PolarisedManifold n}

/-- **A form is symmetric up to smooth forms if and only if in the interior it has the singularity
of the form that is T-symmetric to it.** -/
theorem isSymmetricUpToSmooth_iff {η : P.PairForm n} (hη : IsSmoothOnTwoPoints P η) :
    IsSymmetricUpToSmooth η ↔ ∃ k : P.PairForm n, AreTSymmetric η k ∧
      ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → ∃ U ∈ 𝓝ˢ {x}, ∃ γ : P.PairForm n,
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
          ∀ y ∈ U ×ˢ U, y.1 ≠ y.2 → η y = k y + γ y := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hsq : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · rintro ⟨D, hD, hv⟩
    have hI : IsOpen ((𝓡∂ (n + 1)).interior P.M) := ModelWithCorners.isOpen_interior (n := ∞)
      (by simp)
    have hne : IsOpen {z : P.M × P.M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hη₁ : IsSmoothFormOn II {z : P.M × P.M | z.1 ≠ z.2} η :=
      fun z hz => hη.contDiffWithinAt z hz
    have hΔ : IsSmoothFormOn II {z : P.M × P.M | z.1 ≠ z.2}
        (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) :=
      hη₁.sub ((hη₁.pullback hne (fun q _ => FieldTheoryResults.BVBFV.contMDiff_swap q)
        fun q hq h => hq h.symm).smul _)
    have hDη : ∀ q : P.M × P.M, q.1 ≠ q.2 → D q = (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) q :=
      fun q hq => ContinuousAlternatingMap.ext fun w => by
        simpa [transposeForm_apply, sub_eq_add_neg] using hv q hq w
    have hDs : IsSmoothFormOn II
        ((𝓡∂ (n + 1)).interior P.M ×ˢ (𝓡∂ (n + 1)).interior P.M) D := fun z hz => by
      obtain ⟨a, b⟩ := z
      by_cases hab : a = b
      · subst hab
        exact (hD a hz.1).contDiffWithinAt
      · exact (hΔ.congr hne hDη) _ (show (a, b) ∈ {z : P.M × P.M | z.1 ≠ z.2} from hab)
    refine ⟨(-1 : ℝ) ^ (n + 1) • transposeForm η, fun x _ w => ?_, fun x hx => ?_⟩
    · show _ = (-1) ^ (n + 1) * ((-1) ^ (n + 1) * transposeForm η x w)
      rw [← mul_assoc, hsq, one_mul, transposeForm_apply]
    · obtain ⟨γ, hγ, he⟩ := hDs.exists_isSmoothForm_eventuallyEq (hI.prod hI) (x := (x, x)) ⟨hx, hx⟩
      rw [nhds_prod_eq, eventually_prod_self_iff'] at he
      obtain ⟨U, hU, h⟩ := he
      refine ⟨U, by rwa [nhdsSet_singleton], γ, hγ, fun y hy hyne => ?_⟩
      rw [show γ y = D y from h y.1 hy.1 y.2 hy.2, hDη y hyne]
      exact (add_sub_cancel _ _).symm
  · rintro ⟨k, hk, h⟩
    refine isSymmetricUpToSmooth_of_local fun x hx => ?_
    obtain ⟨U, hU, γ, hγ, hv⟩ := h x hx
    rw [nhdsSet_singleton] at hU
    refine ⟨interior U ×ˢ interior U, γ, isOpen_interior.prod isOpen_interior,
      ⟨mem_interior_iff_mem_nhds.2 hU, mem_interior_iff_mem_nhds.2 hU⟩, hγ.isSmoothFormOn _,
      fun q hq hne w => ?_⟩
    rw [hk q hne w, hv q ⟨interior_subset hq.1, interior_subset hq.2⟩ hne, ← mul_assoc, hsq,
      one_mul]
    exact (add_sub_cancel_left _ _).symm

end StatementNotions
