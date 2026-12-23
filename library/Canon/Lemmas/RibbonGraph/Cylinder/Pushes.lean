/-
Every object of the cylinder over a Hausdorff 1-manifold has an admissible push.
-/
import Canon.RibbonGraph.Cylinder

/-!
# Admissible pushes exist

The arcs of the caps and cups over an object of a cylinder are pushed apart along the charts of
the 1-manifold by an admissible number (`RibbonGraphB.SurfaceBoundary.IsPush`). Over a Hausdorff
1-manifold every object has a positive admissible push: its finitely many points lie over
finitely many points of the 1-manifold, which have disjoint neighbourhoods, and a small push
keeps the segment of each point in its chart, in the open subset and in its neighbourhood.
-/

open Set Bundle TopologicalSpace Filter

open scoped ContDiff Topology Manifold

universe u

namespace RibbonGraphB

variable {C : Type u} {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
  [ChartedSpace ℝ N] {J : Opens N}

/-- Over a Hausdorff 1-manifold every object of the cylinder has a positive admissible push. -/
theorem SurfaceBoundary.exists_isPush [T2Space N]
    (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) : ∃ c, 0 < c ∧ P.IsPush c := by
  obtain ⟨U, hU, hdis⟩ := (P.finite.image fun a => a.1.proj.1).t2_separation
  have key : ∀ a ∈ P.pts, ∀ᶠ c in 𝓝[>] (0 : ℝ),
      Icc (chartAt ℝ a.1.proj.1 a.1.proj.1) (chartAt ℝ a.1.proj.1 a.1.proj.1 + c * a.1.proj.2) ⊆
        (chartAt ℝ a.1.proj.1).target ∩
          (chartAt ℝ a.1.proj.1).symm ⁻¹' ((J : Set N) ∩ U a.1.proj.1) := by
    intro a ha
    have hs : a.1.proj.2 ∈ Ioo (0 : ℝ) 1 := (P.mem_surface a ha).2
    have hopen : IsOpen ((chartAt ℝ a.1.proj.1).target ∩
        (chartAt ℝ a.1.proj.1).symm ⁻¹' ((J : Set N) ∩ U a.1.proj.1)) :=
      (chartAt ℝ a.1.proj.1).isOpen_inter_preimage_symm (J.isOpen.inter (hU _).2)
    have hmem : chartAt ℝ a.1.proj.1 a.1.proj.1 ∈ (chartAt ℝ a.1.proj.1).target ∩
        (chartAt ℝ a.1.proj.1).symm ⁻¹' ((J : Set N) ∩ U a.1.proj.1) := by
      refine ⟨mem_chart_target ℝ _, ?_⟩
      rw [mem_preimage, (chartAt ℝ a.1.proj.1).left_inv (mem_chart_source ℝ _)]
      exact ⟨(P.mem_surface a ha).1, (hU _).1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
    filter_upwards [Ioo_mem_nhdsGT hε] with c hc y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : c * a.1.proj.2 < c := by nlinarith [hc.1, hs.2]
    constructor <;> linarith [hy.1, hy.2, hc.2]
  obtain ⟨c, hc, hc0⟩ :=
    (((eventually_all_finite P.finite).2 key).and eventually_mem_nhdsWithin).exists
  refine ⟨c, hc0, le_of_lt hc0, fun a ha => ⟨(hc a ha).trans inter_subset_left, ?_⟩,
    fun a ha b hb hab => ?_, fun _ _ _ _ _ _ => hc0⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hc a ha hy).2.1
  · have hd : Disjoint (U a.1.proj.1) (U b.1.proj.1) := hdis ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
    exact Set.disjoint_left.1 hd (hc a ha hy).2.2 (hyz ▸ (hc b hb hz).2.2)

end RibbonGraphB
