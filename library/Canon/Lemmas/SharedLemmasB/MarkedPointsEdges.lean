/-
Marked surfaces with marked points and marked surfaces with boundary edges.
-/
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Skein.EdgeMarkedSurface
import Canon.Skein.MarkedSurface

/-!
# Marked points and boundary edges

A marked surface of Przytycki, Sikora and Muller is an oriented surface with finitely many marked
points on its boundary.  A marked surface of Karuo and Korinman is a compact oriented surface with
finitely many disjoint arcs in its boundary, the boundary edges.  On a compact oriented surface the
sets of marked points are exactly the sets of midpoints of boundary edges.

## Main definition

* `SharedLemmasB.midpoints M`: the midpoints of the boundary edges of `M`.

## Main results

* `SharedLemmasB.existsUnique_mem_midpoints`: there is one of them on each boundary edge.
* `SharedLemmasB.exists_markedSurface_iff`: the comparison.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace SharedLemmasB

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- At a point `b` of the boundary of an oriented surface there is a small boundary edge with the
midpoint `b`: the restriction of an orientation-preserving chart at the boundary. -/
theorem exists_isOrientedHalfDisc_midpoint (o : Manifold.Orientation (𝓡∂ 2) S) {b : S}
    (hb : b ∈ (𝓡∂ 2).boundary S) {W : Set S} (hW : W ∈ 𝓝 b) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧ range ψ ⊆ W ∧
      ψ ⟨!₂[0, -(1 / 2)], by simp⟩ = b := by
  obtain ⟨ψ, ⟨h1, h2, h3, h4⟩, h0, hr, -⟩ := exists_isOrientedHalfDisc_subset o hb hW
  obtain ⟨k1, k2, k3, k4⟩ :=
    HalfPlaneBoundary.isOrientedHalfDisc_stretch (a := 1 / 2) (by norm_num) (1 / 4)
  refine ⟨ψ ∘ HalfPlaneBoundary.stretch (1 / 2) (1 / 4), ⟨h1.comp k1, fun x => ?_, ?_, fun x => ?_⟩,
    (range_comp_subset_range _ _).trans hr, ?_⟩
  · exact (h2 _).comp (k2 x) (h1.mdifferentiableAt (by simp)) (k1.mdifferentiableAt (by simp))
  · refine h3.comp k3 fun x hx k => ?_
    have h := abs_le.1 (hx 1)
    fin_cases k
    · change |(HalfPlaneBoundary.stretch (1 / 2) (1 / 4) x).val 0| ≤ 3
      rw [HalfPlaneBoundary.stretch_val_zero]
      exact hx 0
    · change |(HalfPlaneBoundary.stretch (1 / 2) (1 / 4) x).val 1| ≤ 3
      rw [HalfPlaneBoundary.stretch_val_one, abs_le]
      constructor <;> linarith [h.1, h.2]
  · rw [Function.comp_apply, h4, HalfPlaneBoundary.stretch_val_zero]
  · rw [Function.comp_apply, ← h0]
    congr 1
    refine Subtype.ext ?_
    ext k
    fin_cases k
    · exact HalfPlaneBoundary.stretch_val_zero _ _ _
    · refine (HalfPlaneBoundary.stretch_val_one _ _ _).trans ?_
      change (1 / 2 : ℝ) * -(1 / 2) + 1 / 4 = 0
      norm_num

variable [T2Space S] [CompactSpace S]

/-- The midpoints of the boundary edges of a marked surface. -/
def midpoints (M : EdgeMarkedSurface S) : Set S :=
  range fun a => M.toBoundaryEdgeSurface.param a ⟨1 / 2, by norm_num, by norm_num⟩

/-- Every boundary edge contains exactly one of the midpoints. -/
theorem existsUnique_mem_midpoints (M : EdgeMarkedSurface S) {a : Set S} (ha : a ∈ M.edges) :
    ∃! b, b ∈ midpoints M ∧ b ∈ a := by
  have hmem : ∀ a : M.edges,
      M.toBoundaryEdgeSurface.param a ⟨1 / 2, by norm_num, by norm_num⟩ ∈ (a : Set S) := fun a =>
    M.toBoundaryEdgeSurface.range_param a ▸ mem_range_self _
  refine ⟨_, ⟨⟨⟨a, ha⟩, rfl⟩, hmem ⟨a, ha⟩⟩, ?_⟩
  rintro _ ⟨⟨a', rfl⟩, h⟩
  have h1 : (a' : Set S) = a := by
    by_contra hne
    exact disjoint_left.1 (M.toBoundaryEdgeSurface.pairwiseDisjoint a'.2 ha hne) (hmem a') h
  obtain rfl : a' = ⟨a, ha⟩ := Subtype.ext h1
  rfl

/-- **Marked points are midpoints of boundary edges.**  On a compact oriented surface the sets `B`
of marked points are the sets of midpoints of boundary edges: finitely many points of the boundary,
and finitely many disjoint arcs in it with these midpoints. -/
theorem exists_markedSurface_iff [SecondCountableTopology S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (B : Set S) :
    (∃ X : MarkedSurface S B, X.orientation = o) ↔
      ∃ M : EdgeMarkedSurface S, M.toBoundaryEdgeSurface.orientation = o ∧ midpoints M = B := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨U, hU, hUd⟩ := X.finite.t2_separation
    choose ψ hψ hr hψb using fun b : B => exists_isOrientedHalfDisc_midpoint X.orientation
      (X.subset_boundary b.2) ((hU b).2.mem_nhds (hU b).1)
    let p : B → unitInterval → S := fun b t => ψ b ⟨!₂[0, -(t : ℝ)], by simp⟩
    have hpU : ∀ b, range (p b) ⊆ U b := fun b => by
      rintro _ ⟨t, rfl⟩
      exact hr b (mem_range_self _)
    have hdisj : ∀ b b' : B, b ≠ b' → Disjoint (range (p b)) (range (p b')) := fun b b' h =>
      (hUd b.2 b'.2 fun h' => h (Subtype.ext h')).mono (hpU b) (hpU b')
    have hinj : Function.Injective fun b => range (p b) := fun b b' h => by
      by_contra hne
      have h1 : range (p b) = range (p b') := h
      have h2 := hdisj b b' hne
      rw [← h1, disjoint_self] at h2
      exact (range_nonempty (p b)).ne_empty h2
    have := X.finite.to_subtype
    let N : BoundaryEdgeSurface S (range fun b => range (p b)) :=
      { orientation := X.orientation
        finite := finite_range _
        param := fun a => p a.2.choose
        range_param := fun a => a.2.choose_spec
        isOrientedEmbedding_param := fun a => ⟨ψ a.2.choose, hψ _, fun t => rfl⟩
        pairwiseDisjoint := by
          rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
          exact hdisj b b' fun h' => h (h' ▸ rfl) }
    have hN : ∀ a, N.param a ⟨1 / 2, by norm_num, by norm_num⟩ = (a.2.choose : S) := fun a => hψb _
    refine ⟨⟨_, N⟩, rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact Eq.mpr (congrArg (· ∈ B) (hN a)) a.2.choose.2
    · intro hx
      let a : range fun b => range (p b) := ⟨range (p ⟨x, hx⟩), ⟨x, hx⟩, rfl⟩
      have ha : a.2.choose = ⟨x, hx⟩ := hinj a.2.choose_spec
      exact ⟨a, (hN a).trans (congrArg Subtype.val ha)⟩
  · rintro ⟨M, rfl, rfl⟩
    refine ⟨⟨M.toBoundaryEdgeSurface.orientation, ?_, ?_⟩, rfl⟩
    · have := M.toBoundaryEdgeSurface.finite.to_subtype
      exact finite_range _
    · rintro _ ⟨a, rfl⟩
      obtain ⟨ψ, ⟨-, -, -, h⟩, hp⟩ := M.toBoundaryEdgeSurface.isOrientedEmbedding_param a
      simp only [hp]
      exact (h _).2 rfl

end SharedLemmasB
