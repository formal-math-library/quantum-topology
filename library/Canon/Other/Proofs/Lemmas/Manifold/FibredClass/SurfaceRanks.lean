import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldTop

/-!
# Euler characteristics of surfaces from their first homology

A closed connected oriented surface with first homology free of rank `a` has Euler
characteristic `2 - a`; a connected non-compact one has `1 - a`.

## Main results

* `Canon.hasEulerChar_closedSurface`
* `Canon.hasEulerChar_noncompactSurface`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- For a path connected space the ranks of homology give the Euler characteristic. -/
theorem hasEulerChar_of_ranks [PathConnectedSpace X] {r : ℕ → ℕ} {N : ℕ} (h0 : r 0 = 1)
    (hr : ∀ n, Module.rank ℤ (singularHomology (n + 1) X) = r (n + 1))
    (hN : ∀ n ≥ N, r n = 0) : HasEulerChar X (alternatingRankSum r N) := by
  refine ⟨r, N, ?_, hN, rfl⟩
  rintro (_ | n)
  · simpa [h0] using rank_reducedHomology_addPoint_zero (X := X)
  · rw [rank_reducedHomology_addPoint_succ, hr]

/-- The rank of first homology is that of a free abelianisation of the fundamental group. -/
theorem rank_singularHomology_one [PathConnectedSpace X] {ι : Type} [Fintype ι] {x : X}
    (e : AbelianizedFundamentalGroup X x ≃+ (ι → ℤ)) :
    Module.rank ℤ (singularHomology 1 X) = (Fintype.card ι : ℕ) := by
  have e' : singularHomology 1 X ≃ₗ[ℤ] AbelianizedFundamentalGroup X x :=
    (Hurewicz.hurewiczIso x).toLinearEquiv.symm
  rw [e'.rank_eq, e.toIntLinearEquiv.rank_eq, rank_fun']

variable [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A compact surface has no homology above degree two. -/
theorem subsingleton_singularHomology_surface [CompactSpace X] {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (singularHomology (i + 1) X) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := X) (n := i) x
  obtain ⟨a, ha⟩ := isTopExact_univ (M := X) (n := 2) two_ne_zero (i + 1) z.1 (by omega)
    (by rw [isCycleAway_succ, show singularBoundary X i z.1 = 0 from z.2]; exact zero_mem _)
    fun e ↦ absurd e (by omega)
  rw [compl_univ, chainsWithin_empty, AddSubgroup.mem_bot, sub_eq_zero] at ha
  exact (cycleClass_eq_zero_iff z).2 ⟨a, ha.symm⟩

/-- A closed connected oriented surface with first homology of rank `a` has Euler
characteristic `2 - a`. -/
theorem hasEulerChar_closedSurface [CompactSpace X] [PathConnectedSpace X]
    [IsManifold (𝓡 2) ∞ X] (o : ManifoldOrientation (𝓡 2) X) {ι : Type} [Fintype ι] {x : X}
    (e : AbelianizedFundamentalGroup X x ≃+ (ι → ℤ)) :
    HasEulerChar X (2 - (Fintype.card ι : ℤ)) := by
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 1) o
  have hg := (hc.isFundamentalClass (c := ⟨c, hc.isSingularCycle⟩)).bijective
  have h2 : Module.rank ℤ (singularHomology 2 X) = 1 :=
    (AddEquiv.ofBijective (zmultiplesHom _ _) hg).toIntLinearEquiv.rank_eq.symm.trans
      (Module.rank_self ℤ)
  let r : ℕ → ℕ := fun n ↦ if n = 1 then Fintype.card ι else if n ≤ 2 then 1 else 0
  have h := hasEulerChar_of_ranks (X := X) (r := r) (N := 3) rfl (fun n ↦ ?_)
    (fun n hn ↦ by simp [r, show n ≠ 1 by omega, show ¬ n ≤ 2 by omega])
  · convert h using 1
    simp [r, alternatingRankSum, Finset.sum_range_succ]
    ring
  · match n with
    | 0 => simpa [r] using rank_singularHomology_one e
    | 1 => simpa [r] using h2
    | n + 2 =>
      have := subsingleton_singularHomology_surface (X := X) (i := n + 2) (by omega)
      simp [r]

/-- A connected non-compact surface with first homology of rank `a` has Euler characteristic
`1 - a`. -/
theorem hasEulerChar_noncompactSurface [NoncompactSpace X] [PathConnectedSpace X] {ι : Type}
    [Fintype ι] {x : X} (e : AbelianizedFundamentalGroup X x ≃+ (ι → ℤ)) :
    HasEulerChar X (1 - (Fintype.card ι : ℤ)) := by
  let r : ℕ → ℕ := fun n ↦ if n = 0 then 1 else if n = 1 then Fintype.card ι else 0
  have h := hasEulerChar_of_ranks (X := X) (r := r) (N := 2) rfl (fun n ↦ ?_)
    (fun n hn ↦ by simp [r, show n ≠ 0 by omega, show n ≠ 1 by omega])
  · convert h using 1
    simp [r, alternatingRankSum, Finset.sum_range_succ]
    ring
  · match n with
    | 0 => simpa [r] using rank_singularHomology_one e
    | n + 1 =>
      have := subsingleton_singularHomology_of_noncompact (M := X) (m := 1) (i := n + 1) (by omega)
      simp [r]

end Canon

end
