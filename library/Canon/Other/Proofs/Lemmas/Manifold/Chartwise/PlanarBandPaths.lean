import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisEndLoops

/-!
# Paths in a band

The edge of a band at a height is the loop once round it, and the straight paths across the band
join two heights at angle zero. Loops round a band at two heights are carried to each other by
the straight path between them.

## Main definitions

* `Canon.bandEdge`, `Canon.bandSeg`.

## Main results

* `Canon.bandEdge_trans_bandSeg`: edges are carried along the straight paths.
-/

noncomputable section

open Set
open scoped unitInterval Manifold
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)

/-- The loop once round a band at height `u`. -/
def bandEdge (u : ℝ) : Path (b (0, u)) (b (0, u)) where
  toFun t := b ((t : ℝ), u)
  continuous_toFun := hb.contMDiff.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  source' := by simp
  target' := by simpa using hb.periodic 0 u

/-- The straight path across a band at angle zero. -/
def bandSeg (u v : ℝ) : Path (b (0, u)) (b (0, v)) where
  toFun t := b (0, AffineMap.lineMap u v (t : ℝ))
  continuous_toFun := hb.contMDiff.continuous.comp
    (continuous_const.prodMk (AffineMap.lineMap_continuous.comp continuous_subtype_val))
  source' := by simp
  target' := by simp

@[simp] lemma bandEdge_apply (u : ℝ) (t : I) : bandEdge hb u t = b ((t : ℝ), u) := rfl

@[simp] lemma bandSeg_apply (u v : ℝ) (t : I) :
    bandSeg hb u v t = b (0, AffineMap.lineMap u v (t : ℝ)) := rfl

/-- Edges are carried to each other along the straight paths across the band. -/
theorem bandEdge_trans_bandSeg (u v : ℝ) :
    (mk (bandEdge hb u)).trans (mk (bandSeg hb u v)) =
      (mk (bandSeg hb u v)).trans (mk (bandEdge hb v)) := by
  let F : C(ℝ × ℝ, M) := ⟨fun q => b (q.1, AffineMap.lineMap u v q.2),
    hb.contMDiff.continuous.comp
      (continuous_fst.prodMk (AffineMap.lineMap_continuous.comp continuous_snd))⟩
  refine AxisPunctures.square_trans F (by simp [F]) ?_ ?_ (by simp [F]) _ _ _ _
    (fun t => by simp [F]) (fun t => ?_) (fun t => rfl) (fun t => by simp [F])
  · simpa [F] using hb.periodic 0 u
  · simpa [F] using hb.periodic 0 v
  · simpa [F] using (hb.periodic 0 (AffineMap.lineMap u v (t : ℝ))).symm

end Canon

end
