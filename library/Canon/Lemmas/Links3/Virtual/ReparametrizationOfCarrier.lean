/-
Links of a compact manifold with the same image are reparametrizations of each other up to
directions.
-/
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# An unoriented link is its image

Two parametrized links of a compact manifold with the same image differ by a renumbering of the
components, by reversals of components and by changes of parameter.  The manifold is embedded in a
Euclidean space, where the change of parameter between two curves with one image is known.

## Main result

* `Published3.exists_reorient_isReparametrization_of_carrier_eq`.
-/

open scoped Manifold ContDiff

namespace Published3

open Knot Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {n : ℕ}

/-- Two links of a compact manifold with the same image are reparametrizations of each other after
the reversal of some components of the first. -/
theorem exists_reorient_isReparametrization_of_carrier_eq (L L' : Link I M n)
    (h : L.carrier = L'.carrier) :
    ∃ ε : Fin n → Bool, (L.reorient ε).IsReparametrization L' := by
  obtain ⟨N, e, he, hemb, hed⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨σ, hσ⟩ := exists_perm_range_subset_of_carrier_eq L L' h
  set k := (L.reindex σ).map e he hemb.injective hed with hk
  set k' := L'.map e he hemb.injective hed with hk'
  have hrange : ∀ i, Set.range (k' i) ⊆ Set.range (k i) := by
    rintro i _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hσ i ⟨t, rfl⟩
    exact ⟨s, congrArg e hs⟩
  choose τ c hval hc hd using fun i =>
    exists_ne_zero_smul_deriv_of_range_subset (k.contDiff i) (k.periodic i) (k.deriv_ne_zero i)
      (fun _ _ h => (k.injective h).2) (k'.contDiff i) (hrange i) (k'.deriv_ne_zero i 0)
  have hφ : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
        ∀ t, k' i t = k i (Link.flip (decide (c i < 0)) (φ t)) := fun i => by
    let q := k.reorient fun j => decide (c j < 0)
    refine exists_reparam_of_range_subset (q.contDiff i) (q.periodic i) (q.deriv_ne_zero i)
      (fun _ _ h => (q.injective h).2) (k'.contDiff i) (k'.periodic i) (k'.deriv_ne_zero i)
      (fun _ _ h => (k'.injective h).2) ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := hrange i ⟨t, rfl⟩
      exact ⟨Link.flip (decide (c i < 0)) s, by rw [reorient_apply, Link.flip_flip]; exact hs⟩
    · by_cases hneg : c i < 0
      · have hfun : q i = fun t => k i (-t) := by
          funext t
          simp [q, Link.flip, hneg]
        refine ⟨0, -τ i, ?_, -c i, by linarith, ?_⟩
        · rw [hfun]
          simpa using hval i
        · rw [hfun, deriv_comp_neg, neg_neg, smul_neg, neg_smul, neg_neg, hd]
      · have hfun : q i = k i := by
          funext t
          simp [q, Link.flip, hneg]
        exact ⟨0, τ i, by rw [hfun, hval], c i, lt_of_le_of_ne (not_lt.1 hneg) (hc i).symm,
          by rw [hfun, hd]⟩
  choose φ hφ hpos hper hφk using hφ
  refine ⟨fun j => decide (c (σ.symm j) < 0), σ, φ, fun i => ⟨hφ i, hpos i, hper i, fun t => ?_⟩⟩
  rw [reorient_apply, Equiv.symm_apply_apply]
  exact hemb.injective (hφk i t)

end Published3
