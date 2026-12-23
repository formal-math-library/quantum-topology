/-
Free forms from pieces near each limit of configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.FreeForm
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Free forms from local pieces

The closure of the blown-up configurations of a compact manifold is compact.  So a form on
configurations is free if near each point of the closure its products with cut-offs are free.

## Main results

* `QuantisationTheory.BVBFV.IsFreeForm.of_local`
-/

open Function Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}

/-- The zero form is free. -/
theorem isFreeForm_zero :
    IsFreeForm oN (0 : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ) :=
  .smooth fun _ _ _ _ _ => ⟨0, contDiff_const, fun _ _ _ => rfl⟩

/-- Finite sums of free forms are free. -/
theorem isFreeForm_sum {α : Type*} (s : Finset α)
    {κ : α → (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (h : ∀ a ∈ s, IsFreeForm oN (κ a)) :
    IsFreeForm oN (∑ a ∈ s, κ a) :=
  Finset.sum_induction κ (IsFreeForm oN) (fun _ _ => .add) isFreeForm_zero h

/-- **Local pieces.** A form is free if near each point of the closure of the blown-up
configurations its products with cut-offs are free. -/
theorem IsFreeForm.of_local {ε : N → EuclideanSpace ℝ (Fin D)} (hε : Continuous ε)
    {κ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ}
    (h : ∀ z₀ ∈ closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y}),
      ∃ O : Set (BlowupSpace D m), IsOpen O ∧ z₀ ∈ O ∧ ∀ χ : BlowupSpace D m → ℝ,
        ContDiff ℝ ∞ χ → tsupport χ ⊆ O →
          IsFreeForm oN fun y => χ (blowupMap (ε ∘ y)) • κ y) :
    IsFreeForm oN κ := by
  classical
  set K := closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y})
  choose O hO hzO hfree using fun z : K => h z.1 z.2
  obtain ⟨t, ht⟩ := (isCompact_closure_blowup hε).elim_finite_subcover O hO fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, hzO _⟩
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, BlowupSpace D m)
    (isClosed_closure : IsClosed K) (fun z : t => O z.1) (fun z => hO _) fun z hz => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  refine .congr (fun y hy => ?_) (isFreeForm_sum Finset.univ fun (i : t) _ =>
    hfree i.1 (ψ i) (ψ i).contMDiff.contDiff (hψ i))
  rw [Finset.sum_apply, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype,
    ψ.sum_eq_one (subset_closure ⟨y, hy, rfl⟩), one_smul]

end QuantisationTheory.BVBFV

end
