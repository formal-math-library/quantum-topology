/-
Closed forms extending a differential over the diagonal.
-/
import Canon.Lemmas.FieldTheoryResults.BV.RegularForms
import Canon.Lemmas.FieldTheoryResults.BVBFV.ImageParametrix

/-!
# The differential of a parametrix across the diagonal

If near every pair `(x, x)` the differential of a form on pairs is, off the diagonal, a smooth
closed form, then these forms agree where they meet, pairs of distinct points being dense, and
make up one smooth closed form on all pairs.

## Main results

* `QuantisationTheory.BVBFV.exists_closedExtension`: the extension and its values on the diagonal.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **The extension of a differential over the diagonal.** -/
theorem exists_closedExtension {q : ℕ} {η : P.PairForm q}
    (hη : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) {z | z.1 ≠ z.2} η)
    (h : ∀ x : P.M, ∃ (U : Set (P.M × P.M)) (T : P.PairForm (q + 1)), IsOpen U ∧ (x, x) ∈ U ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U T ∧
      (∀ z ∈ U, Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) T z = 0) ∧
      ∀ z ∈ U, z.1 ≠ z.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = T z) :
    ∃ D : P.PairForm (q + 1), Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D ∧
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) D = 0 ∧
      (∀ z, z.1 ≠ z.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = D z) ∧
      ∀ (U : Set (P.M × P.M)) (T : P.PairForm (q + 1)), IsOpen U →
        Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) U T →
        (∀ z ∈ U, z.1 ≠ z.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η z = T z) →
        ∀ z ∈ U, D z = T z := by
  classical
  choose U T hU hxU hT hTd hTη using h
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hne : IsOpen {z : P.M × P.M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  let D : P.PairForm (q + 1) := fun z => if z.1 = z.2 then T z.1 z else Manifold.extDeriv II η z
  have hval : ∀ (V : Set (P.M × P.M)) (S : P.PairForm (q + 1)), IsOpen V →
      Manifold.IsSmoothFormOn II V S →
      (∀ z ∈ V, z.1 ≠ z.2 → Manifold.extDeriv II η z = S z) → ∀ z ∈ V, D z = S z := by
    intro V S hV hS hSη z hz
    by_cases hd : z.1 = z.2
    · obtain ⟨a, b⟩ := z
      obtain rfl : a = b := hd
      exact (if_pos rfl).trans (FieldTheoryResults.BV.eq_of_eq_offDiagonal ((hU a).inter hV)
        ((hT a).mono inter_subset_left) (hS.mono inter_subset_right)
        (fun w hw hne' => (hTη a w hw.1 hne').symm.trans (hSη w hw.2 hne')) ⟨hxU a, hz⟩)
    · exact (if_neg hd).trans (hSη z hz hd)
  have hoff : ∀ z : P.M × P.M, z.1 ≠ z.2 → D z = Manifold.extDeriv II η z := fun z hz => if_neg hz
  obtain ⟨hDs, hDd⟩ := FieldTheoryResults.BVBFV.isSmoothForm_and_closed_of_local (D := D) fun z => by
    by_cases hz : z.1 = z.2
    · refine ⟨U z.1, T z.1, hU _, ?_, hT _, hTd _, hval _ _ (hU _) (hT _) (hTη _)⟩
      obtain ⟨a, b⟩ := z
      obtain rfl : a = b := hz
      exact hxU a
    · exact ⟨_, _, hne, hz, hη.extDeriv hne,
        fun w hw => Manifold.extDeriv_extDeriv_apply hne hη hw, hoff⟩
  exact ⟨D, hDs, hDd, fun z hz => (hoff z hz).symm, hval⟩

end QuantisationTheory.BVBFV
