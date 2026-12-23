/-
An isotopy of a marked surface that moves the marked points slightly along the boundary.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Published5.EndShift.Edges
import Canon.Lemmas.MixedLemmas.Skein.BoundaryMotion
import Canon.Lemmas.MixedLemmas.Skein.ForwardFlow

/-!
# Pushing the marked points along the boundary

The flow of the half-plane along its boundary, carried to the surface by end charts, moves the
marked points slightly along the boundary and nothing far from them.

## Main result

* `Published5.EndShift.exists_push`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.RelFibred Skein.HalfPlaneBoundary MixedLemmas.Skein

noncomputable section

namespace Published5.EndShift

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {P : Set S} {U : TopologicalSpace.Opens S}

/-- **An isotopy which pushes the marked points slightly along the boundary**, and which carries the
tangles over the marked points to tangles of the punctured surface. -/
theorem exists_push (o : Manifold.Orientation (𝓡∂ 2) S) (hU : IsPunctured P U) :
    ∃ Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S),
      ((∀ x, (Φ x).1 = x.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
        ∃ ψ : P → EuclideanHalfSpace 2 → S,
          (∀ b, IsOrientedHalfDisc o (ψ b) ∧ ψ b 0 = b) ∧
          (Pairwise fun b c =>
            Disjoint (ψ b '' standardHalfDisc) (ψ c '' standardHalfDisc)) ∧
          (∀ t x, (∀ b, x ∉ ψ b '' standardHalfDisc) → Φ (t, x) = (t, x)) ∧
          ∀ b : P, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ y ∈ standardHalfDisc,
            y.1 0 = 0 ∧ y.1 1 < 0 ∧ Φ (t, b) = (t, ψ b y)) ∧
      ∀ T : MarkedTangle (𝓡∂ 2) P, ∃ T' : StatedSurfaceTangle (𝓡∂ 2) U,
        Export.IsPlusStated T' ∧ (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
          (fun p : S × ℝ => ((Φ (1, p.1)).2, p.2)) '' T.1.1 := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hU.finite fun x hx => hU.mem_boundary x (hU.notMem x hx)
  obtain ⟨φ, hφ, htr⟩ := hκ.exists_isForwardFlow one_pos
  have hmark : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      φ t ((κ i).symm (halfPoint 0 0)) = (κ i).symm (halfPoint 0 t) := fun t ht i => by
    rw [htr i t 0 0 ht ⟨le_rfl, two_pos.le⟩ (by simp), zero_add]
  let Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S) :=
    { toFun := fun p => (p.1, φ p.1 p.2)
      invFun := fun p => (p.1, φ (-p.1) p.2)
      left_inv := fun p => Prod.ext rfl (hφ.apply_neg_apply p.1 p.2)
      right_inv := fun p => Prod.ext rfl (by simpa using hφ.apply_neg_apply (-p.1) p.2)
      contMDiff_toFun := contMDiff_fst.prodMk hφ.1
      contMDiff_invFun := contMDiff_fst.prodMk
        (hφ.1.comp (contMDiff_fst.neg.prodMk contMDiff_snd)) }
  obtain ⟨ψ, hψ, hd, hfix, hmov⟩ := hφ.2.2.2
  refine ⟨Φ, ⟨fun _ => rfl, fun q => Prod.ext rfl (hφ.2.1 q), ψ, hψ, hd, fun t x hx =>
    Prod.ext rfl (hfix t x hx), fun b t ht => ?_⟩, fun T => exists_isPlusStated hU hκ
      (hφ.diffeomorph 1).contMDiff ⟨(hφ.diffeomorph 1).injective, ?_, fun i => ?_⟩ T⟩
  · obtain ⟨y, hy, hy0, hy1, he⟩ := hmov b t ht.1
    exact ⟨y, hy, hy0, hy1, Prod.ext rfl he⟩
  · exact o.preserves_of_diffeomorph_family hφ.diffeomorph hφ.1 (Diffeomorph.ext hφ.2.1) 1
  · change φ 1 _ ∈ _
    rw [hmark 1 ⟨zero_le_one, le_rfl⟩]
    exact symm_halfPoint_mem_edgeAfter hU hκ i one_pos

end Published5.EndShift
