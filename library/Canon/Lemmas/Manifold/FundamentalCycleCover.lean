/-
Fundamental cycles of finitely many disjoint open pieces of a manifold add up to one of it.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Fundamental cycles along an open partition

When finitely many disjoint open subsets cover an oriented manifold, the images of fundamental
cycles of the pieces, with the restricted orientations, add up to a fundamental cycle of the
manifold. On a closed manifold every fundamental cycle is homologous to such a sum.

## Main results

* `Manifold.IsFundamentalCycle.sum_restrictOpens`
* `Manifold.IsFundamentalCycle.exists_boundary_eq_sum_restrictOpens_sub`
-/

open AlgebraicTopology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  [BoundarylessManifold J W] {o : Orientation J W} {ι : Type*} [Fintype ι] {U : ι → Opens W}
  {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- **Fundamental cycles of disjoint open pieces add up.** -/
theorem IsFundamentalCycle.sum_restrictOpens (hE : Module.finrank ℝ E = n)
    (hd : Pairwise fun i j => Disjoint (U i : Set W) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)
    {z : ∀ i, singularChain (U i) n} (hz : ∀ i, IsFundamentalCycle (o.restrictOpens (U i)) (z i)) :
    IsFundamentalCycle o
      (∑ i, singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ (z i)) := by
  classical
  let f : ∀ i, C(U i, W) := fun i => ⟨Subtype.val, continuous_subtype_val⟩
  refine isFundamentalCycle_iff.2 ⟨hE, ?_, fun x hx => ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [singularChainBoundary_singularChainPush, (hz i).boundary_eq_zero, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨i, hi⟩ := hc x
    have hpush := IsLocalCycleAt.push (o := o.restrictOpens (U i)) (o' := o) hE (f i)
      (x := (⟨x, hi⟩ : U i)) BoundarylessManifold.isInteriorPoint hx
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (o.restrictOpens_preserves (U i) ⟨x, hi⟩) (fun y h => Subtype.ext h)
      ((isFundamentalCycle_iff.1 (hz i)).2.2 _ BoundarylessManifold.isInteriorPoint)
    refine hpush.of_homologousRel ⟨0, ∑ j ∈ Finset.univ.erase i, singularChainPush n (f j) (z j),
      Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall _ (f j)
        (T := {x}ᶜ) (fun y (hy : (y : W) = x) =>
          Set.disjoint_left.1 (hd (Finset.ne_of_mem_erase hj)) y.2 (hy ▸ hi)) (z j), ?_⟩
    rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel

/-- A fundamental cycle of a closed manifold is homologous to the sum of fundamental cycles of
the pieces of an open partition. -/
theorem IsFundamentalCycle.exists_boundary_eq_sum_restrictOpens_sub [T2Space W] [CompactSpace W]
    (hd : Pairwise fun i j => Disjoint (U i : Set W) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)
    {z₀ : singularChain W n} (hz₀ : IsFundamentalCycle o z₀) {z : ∀ i, singularChain (U i) n}
    (hz : ∀ i, IsFundamentalCycle (o.restrictOpens (U i)) (z i)) :
    ∃ w : singularChain W (n + 1), singularChainBoundary W (n + 1) w =
      ∑ i, singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ (z i) - z₀ :=
  hz₀.exists_boundary_eq_sub (IsFundamentalCycle.sum_restrictOpens hz₀.1 hd hc hz)

end Manifold

end
