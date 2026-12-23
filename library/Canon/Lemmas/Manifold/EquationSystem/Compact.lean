/-
Two equations of one submanifold of codimension two agree on a compact set after an isotopy.
-/
import Canon.Lemmas.Manifold.EquationSystem.Unique

/-!
# Two equations of one submanifold on a compact set

Two equations of one submanifold of codimension two agree on a compact set, up to factors and
conjugation, after an isotopy of compact support which keeps the points of the submanifold.  The
submanifold itself need not be compact.

## Main result

* `Manifold.IsEquation.exists_isotopy_isCompact`
-/

open Set
open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {S : Set M} {f g : M → ℂ}

/-- **Two equations of one submanifold** agree on a compact set, up to factors and conjugation,
after an isotopy which keeps the points of the submanifold. -/
theorem IsEquation.exists_isotopy_isCompact (hf : IsEquation I S f) (hg : IsEquation I S g)
    {C : Set M} (hC : IsCompact C) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, IsCompactlySupportedIsotopy I ψ ∧ (∀ t, ∀ x ∈ S, ψ t x = x) ∧
      ∀ x ∈ C, IsConformalAt I (f ∘ ψ 1) g x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hK, hCK⟩ := exists_compact_superset hC
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I hC.isClosed
    hCK
  have hg' := hg.isEquationSystem (ι := Unit) fun _ => isOpen_univ
  have hS : S ⊆ ⋃ _ : Unit, univ := fun _ _ => mem_iUnion.2 ⟨(), trivial⟩
  obtain ⟨ψ, hψ, hψS, h⟩ := hg'.exists_isotopy_of_cutoff hg.isClosed isClosed_univ (subset_univ _)
    subset_rfl hK χ.contMDiff hχ hχ0 hg' (hf.isEquationSystem (ι := Unit) fun _ => isOpen_univ)
    hS hS
  exact ⟨ψ, hψ, fun t x hx => hψS t x (.inr hx), fun x hx => h () () x trivial trivial fun _ =>
    .inl ⟨trivial, hχ1.filter_mono (nhds_le_nhdsSet hx)⟩⟩

end Manifold
