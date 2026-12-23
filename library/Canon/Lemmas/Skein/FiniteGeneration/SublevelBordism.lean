/-
Compact subsets of an open surface lie in compact domains with smooth boundary.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarRestrict

/-!
# Sublevel sets of a proper function as bordisms

Let `M` be a σ-compact Hausdorff oriented surface without boundary.  A smooth real function `f`
on `M` with compact sublevel sets has regular values above every bound, and a regular level is
bicollared (`Surface.nonempty_levelCollar`).  The sublevel set `f ≤ c` at a regular value `c` is
therefore a compact domain whose frontier is the level `f = c`, and the bicollar enters it for
nonpositive times: it is a bordism from the empty manifold to the level
(`BordismB.exists_of_bicollars`).  Taking `c` above the values of `f` on a compact set `K`, the
domain contains `K`.

## Main results

* `Surface.exists_bordism_of_isCompact`: every compact subset of the surface lies in the image of
  a bordism from the empty manifold under a continuous injective map.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M]

omit [SigmaCompactSpace M] in
/-- **A sublevel set below a bicollared level is a bordism.**  For a continuous function `f`
with a bicollar of the level `f = c`, a compact sublevel set `f ≤ c` is the image of a bordism
from the empty manifold to the level under a smooth injective map. -/
theorem LevelCollar.exists_bordism_preimage_Iic {o : Manifold.Orientation (𝓡∂ 2) M} {f : M → ℝ}
    {c : ℝ} (D : LevelCollar o f c) (hf : Continuous f) (hc : IsCompact (f ⁻¹' Iic c)) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) D.L) (j : W.carrier → M),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ Function.Injective j ∧ range j = f ⁻¹' Iic c := by
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 1).carrier → M := fun q => isEmptyElim q.2
  have hP₂ : ∀ p : ℝ × D.L.carrier, |p.1| < D.δ →
      (D.β (-p.1, p.2) ∈ f ⁻¹' Iic c ↔ 0 ≤ p.1) := by
    rintro ⟨s, y⟩ hs
    have hs' : |-s| < D.δ := by rwa [abs_neg]
    have h1 : f (D.β (-s, y)) = c + -s := D.f_β (-s, y) hs'
    show f (D.β (-s, y)) ≤ c ↔ 0 ≤ s
    rw [h1]
    constructor <;> intro h <;> linarith
  have hfr : frontier (f ⁻¹' Iic c) ⊆ β₁ '' {p | p.1 = 0} ∪
      (fun q : ℝ × D.L.carrier => D.β (-q.1, q.2)) '' {p | p.1 = 0} := by
    intro x hx
    have hxc : f x = c := by
      have h1 : x ∈ f ⁻¹' frontier (Iic c) := hf.frontier_preimage_subset _ hx
      rwa [frontier_Iic, mem_preimage, mem_singleton_iff] at h1
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := D.eq_iff_mem_image.1 hxc
    obtain rfl : s = 0 := hs
    refine Or.inr ⟨(0, y), rfl, ?_⟩
    show D.β (-0, y) = D.β (0, y)
    rw [neg_zero]
  obtain ⟨W, j, h1, h2, h3, -⟩ := BordismB.exists_of_bicollars o
    (BordismB.ClosedOrientedManifold.empty 1) D.L β₁
    (fun q : ℝ × D.L.carrier => D.β (-q.1, q.2)) (f ⁻¹' Iic c) D.δ_pos hc
    (fun x _ => BoundarylessManifold.isInteriorPoint' x) (fun p => isEmptyElim p.2)
    (fun p hp => D.isLocalDiffeomorphAt_comp_neg (N := D.L) (ψ := id)
      (Diffeomorph.refl (𝓡 1) D.L.carrier ∞).isLocalDiffeomorph p hp)
    (fun p => isEmptyElim p.2) (D.injOn_comp_neg Function.injective_id)
    (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
    (fun p => isEmptyElim p.2) D.preservesAt_β_neg (fun p => isEmptyElim p.2) hP₂ hfr
  exact ⟨W, j, h1, h2, h3⟩

/-- **Compact sets lie in compact domains.**  Every compact subset of a σ-compact Hausdorff
oriented surface without boundary lies in the image of a bordism from the empty manifold to a
closed one-manifold under a continuous injective map: a sublevel set, at a regular value, of a
smooth function with compact sublevel sets. -/
theorem exists_bordism_of_isCompact (o : Manifold.Orientation (𝓡∂ 2) M) {K : Set M}
    (hK : IsCompact K) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L) (j : W.carrier → M),
      Continuous j ∧ Function.Injective j ∧ K ⊆ range j := by
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := M)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨c₀, hc₀⟩ := (hK.image hf.continuous).bddAbove
  obtain ⟨c, hc, hregc⟩ := hreg c₀
  obtain ⟨D⟩ := nonempty_levelCollar o hf hproper hregc
  obtain ⟨W, j, h1, h2, h3⟩ := D.exists_bordism_preimage_Iic hf.continuous (hproper c)
  refine ⟨D.L, W, j, h1.continuous, h2, fun x hx => ?_⟩
  rw [h3]
  exact (hc₀ (mem_image_of_mem f hx)).trans hc.le

end Surface
