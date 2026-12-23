/-
The total variation of a map of the unit interval is a local quantity.
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UnitInterval

/-!
# Total variation and local comparison of distances

The total variation of a map of the unit interval is a local quantity. If near each point of
the interval the distances of the values of `g` are at most the distances of the values of `f`,
then the total variation of `g` is at most that of `f`: the interval is cut into finitely many
pieces on each of which the comparison holds, and the total variation is additive over the
pieces. In particular two maps that differ, near each point of the interval, by an isometry
have the same total variation.

## Main results

* `eVariationOn_univ_le_of_eventually_edist_le`: the comparison of total variations.
* `eVariationOn_univ_eq_of_eventually_eq_isometry`: the equality for maps that differ locally
  by isometries.
-/

open Set Topology unitInterval

variable {X : Type*} [PseudoEMetricSpace X]

/-- Let `f` and `g` be maps of the unit interval such that every point has a neighbourhood in
which the distance of two values of `g` is at most the distance of the two values of `f`. Then
the total variation of `g` is at most the total variation of `f`. -/
theorem eVariationOn_univ_le_of_eventually_edist_le {Y : Type*} [PseudoEMetricSpace Y]
    {f : I → X} {g : I → Y}
    (h : ∀ t : I, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ s' ∈ U, edist (g s) (g s') ≤ edist (f s) (f s')) :
    eVariationOn g univ ≤ eVariationOn f univ := by
  choose U hU hle using h
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i : I => interior (U i)) (fun _ => isOpen_interior)
      (fun i _ => mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 (hU i)⟩)
  have key : ∀ m : ℕ, eVariationOn g (Icc 0 (t m)) ≤ eVariationOn f (Icc 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Icc_self, eVariationOn.subsingleton g subsingleton_singleton]
      exact zero_le
    | succ m ih =>
      obtain ⟨i, hi⟩ := hsub m
      have hpiece : eVariationOn g (Icc (t m) (t (m + 1))) ≤
          eVariationOn f (Icc (t m) (t (m + 1))) :=
        iSup_le fun p => le_iSup_of_le p (Finset.sum_le_sum fun j _ =>
          hle i _ (interior_subset (hi (p.2.2.2 (j + 1)))) _ (interior_subset (hi (p.2.2.2 j))))
      have hg := eVariationOn.Icc_add_Icc g (s := univ) (unitInterval.nonneg' (t := t m))
        (hmono (Nat.le_succ m)) (mem_univ _)
      have hf := eVariationOn.Icc_add_Icc f (s := univ) (unitInterval.nonneg' (t := t m))
        (hmono (Nat.le_succ m)) (mem_univ _)
      simp only [univ_inter] at hg hf
      rw [← hg, ← hf]
      exact add_le_add ih hpiece
  have huniv : Icc (0 : I) (t n) = univ := by
    rw [hn n le_rfl]
    exact eq_univ_of_forall fun s => ⟨unitInterval.nonneg' (t := s), unitInterval.le_one' (t := s)⟩
  rw [← huniv]
  exact key n

/-- Two maps `f` and `g` of the unit interval such that near each point `g` is `f` followed by
an isometry, which may depend on the point, have the same total variation. -/
theorem eVariationOn_univ_eq_of_eventually_eq_isometry {f g : I → X}
    (h : ∀ t : I, ∃ k : X → X, Isometry k ∧ ∀ᶠ s in 𝓝 t, g s = k (f s)) :
    eVariationOn g univ = eVariationOn f univ := by
  choose k hk hev using h
  refine le_antisymm
    (eVariationOn_univ_le_of_eventually_edist_le fun t => ⟨_, hev t, fun s hs s' hs' => ?_⟩)
    (eVariationOn_univ_le_of_eventually_edist_le fun t => ⟨_, hev t, fun s hs s' hs' => ?_⟩)
  · have hs : g s = k t (f s) := hs
    have hs' : g s' = k t (f s') := hs'
    rw [hs, hs', (hk t).edist_eq]
  · have hs : g s = k t (f s) := hs
    have hs' : g s' = k t (f s') := hs'
    rw [hs, hs', (hk t).edist_eq]
