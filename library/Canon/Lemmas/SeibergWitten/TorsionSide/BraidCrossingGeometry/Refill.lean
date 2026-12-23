/-
Filling a component of a link back in, in any closed oriented three-manifold.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LongitudinalFilling

/-!
# Refilling

A class of the exterior of a link which vanishes on the meridian of the last component extends
over the filling of that component back in, where it takes on the core the value it took on the
parallel.

## Main results

* `SeibergWitten.TorsionSide.exists_hom_refill_id`
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] {n : ℕ}
  {L : Link (𝓡 3) M (n + 1)}

/-- **A class which kills the meridian of a component extends over it.** -/
theorem exists_hom_refill_id (T : Tube L) (o : Manifold.Orientation (𝓡 3) M)
    {G : Type} [AddCommGroup G] [IsAddTorsionFree G] (p : (linkPiece T o).H →+ G)
    (h : p (linkMeridian T o (Fin.last n)) = 0) :
    ∃ c : (linkPiece (TubeTurn.id T o).tube o).H →+ G,
      c.comp (TubeTurn.id T o).filling.inclH = p ∧
      c (TubeTurn.id T o).filling.core = p (linkParallel T o (Fin.last n)) := by
  let f := (TubeTurn.id T o).filling
  let g : C(Torus, Circle × ℂ) := ⟨fun q => (q.1, (q.2 : ℂ)), by fun_prop⟩
  have hg : f.solidTorus.comp g = f.incl.comp ((linkPiece T o).torus f.slot) :=
    ContinuousMap.ext fun q => Subtype.ext (by
      show solidMap (T.componentTube (Fin.last n)) 0 (q.1, (q.2 : ℂ)) =
        punctMap T (Fin.last n) (q, 0)
      rw [punctMap, neg_zero, Real.exp_zero, one_smul]
      rfl)
  obtain ⟨c, hc⟩ := f.exists_hom_comp_inclH p g hg fun v hv => by
    obtain ⟨a, b, rfl⟩ := exists_torus_coordinates v
    have hpar : ContinuousMap.fst.comp g = (ContinuousMap.fst : C(Torus, Circle)) := rfl
    rw [hpar, map_add, map_zsmul, map_zsmul, ← integralH1.map_comp_apply,
      ← integralH1.map_comp_apply,
      show ContinuousMap.fst.comp parallelCurve = ContinuousMap.id Circle from rfl,
      show ContinuousMap.fst.comp meridianCurve = ContinuousMap.const Circle (1 : Circle) from rfl,
      integralH1.map_id, integralH1.map_const] at hv
    have ha : a = 0 := by
      have := congrArg (Hurewicz.circleHomologyOneEquiv (AlgebraicTopology.coeffEquiv.{0} ℤ)) hv
      simpa [integralH1.circleHomologyOneEquiv_circleGenerator] using this
    rw [ha, zero_smul, zero_add, map_zsmul, map_zsmul, map_zsmul]
    refine (congrArg (b • ·) (?_ : p (linkMeridian T o (Fin.last n)) = 0)).trans (smul_zero b)
    exact h
  refine ⟨c, hc, ?_⟩
  rw [← (TubeTurn.id T o).inclH_linkParallel_last]
  exact DFunLike.congr_fun hc _

end SeibergWitten.TorsionSide

end
