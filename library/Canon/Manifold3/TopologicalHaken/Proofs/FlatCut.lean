/-
The flat surface as a cut with a band of the slab.
-/
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutSurface
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The cut along a flat surface

A two-sided flat surface is the surface of a cut whose band of the heights below one is the open
slab of width one quarter.

## Main results

* `NormalSurfaces.Haken.exists_flatCut`.
-/

open Set Topology

namespace NormalSurfaces.Haken

/-- **The cut along a two-sided flat surface.** -/
theorem exists_flatCut {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    (hx : IsFlatCoordinates g x) {ν : τ × Fin 10 × ℕ → ZMod 2} (hν : IsSideChoice g x ν) :
    ∃ C : Canon.TwoSidedCut g.space, C.surface = flatSurface x g ∧
      C.collar '' (univ ×ˢ Ioo (-1) 1) = flatSlab g x {r | |r| < 1 / 4} := by
  have := g.t2Space_space
  have := g.compactSpace_space
  obtain ⟨c, hc, h0, hcl, he⟩ :=
    exists_collar_of_isCutAlong (Retriangulate.isCutAlong_compl_flatSlab hx hν)
  have hS : IsClosed (flatSurface x g) := by
    have hK : (flatSurface x g : Set g.space) =
        c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ c '' {p | p.2 ≠ 0} := by
      ext z
      refine ⟨fun hz => ⟨⟨(⟨z, hz⟩, 0), by simp, h0 ⟨z, hz⟩⟩, ?_⟩, ?_⟩
      · rintro ⟨⟨s, t⟩, ht, e⟩
        have := hc.injective (e.trans (h0 ⟨z, hz⟩).symm)
        exact ht (congrArg Prod.snd this)
      · rintro ⟨⟨⟨s, t⟩, -, rfl⟩, hn⟩
        obtain rfl : t = 0 := by
          by_contra h
          exact hn ⟨(s, t), h, rfl⟩
        rw [h0]
        exact s.2
    rw [hK]
    exact hcl.sdiff (hc.isOpenMap _ (isOpen_ne.preimage continuous_snd))
  refine ⟨⟨flatSurface x g, c, hS.isCompact, hc, h0⟩, rfl, ?_⟩
  rw [← compl_compl (flatSlab g x _), he, compl_compl]
  exact congrArg (c '' ·) (Set.ext fun p => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)

end NormalSurfaces.Haken
