import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Subgroup

/-!
# Arcs of a closed subgroup

A loop of a closed subgroup that is an arc of the group is an arc of the subgroup.

## Main result

* `HopfAlgebra.mem_range_toLoopGroup_of_subgroupPoints`
-/

open AlgebraicGeometry (LoopGroup ArcGroup)

/-- **Arcs of a closed subgroup** are the loops of it that are arcs of the group. -/
theorem HopfAlgebra.mem_range_toLoopGroup_of_subgroupPoints {k H R : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] {I : Ideal H} [I.IsHopfIdeal k] [CommRing R] [Algebra k R]
    {g : LoopGroup k (H ⧸ I) R}
    (hg : subgroupPoints I g ∈ (ArcGroup.toLoopGroup k H R).range) :
    g ∈ (ArcGroup.toLoopGroup k (H ⧸ I) R).range := by
  obtain ⟨h, hh⟩ := hg
  obtain ⟨h', rfl⟩ := exists_subgroupPoints_eq I (g := h) fun a ha =>
    HahnSeries.ofPowerSeries_injective ((congrArg (fun p : LoopGroup k H R => p.val.ofConv a)
      hh).trans ((subgroupPoints_vanish I g ha).trans (map_zero _).symm))
  exact ⟨h', subgroupPoints_injective I hh⟩
