import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCycles
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Mathlib.Topology.Order.ProjIcc

/-!
# The surface of a ribbon cycle

The loops of a ribbon cycle at the distances between two bounds sweep a strip. As a chain it is
the image of a prism over one period, bounded by the two loops.

## Main definitions

* `Canon.SmoothTriangulation.RibbonCycle.strip`, `Canon.SmoothTriangulation.RibbonCycle.surface`.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.singularBoundary_surface`;
* `Canon.SmoothTriangulation.RibbonCycle.surface_mem_chainsWithin`.
-/

noncomputable section

open Set Function
open scoped Manifold unitInterval

namespace Canon.SmoothTriangulation.RibbonCycle

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ} (R : RibbonCycle F C δ) {a b : ℝ}

/-- The distance from the core at a height of the strip between two bounds. -/
def stripDistance (a b s : ℝ) : ℝ :=
  (1 - (projIcc 0 1 zero_le_one s : ℝ)) * a + projIcc 0 1 zero_le_one s * b

theorem continuous_stripDistance (a b : ℝ) : Continuous (stripDistance a b) := by
  unfold stripDistance
  fun_prop

theorem stripDistance_zero (a b : ℝ) : stripDistance a b 0 = a := by simp [stripDistance]

theorem stripDistance_one (a b : ℝ) : stripDistance a b 1 = b := by simp [stripDistance]

theorem stripDistance_mem_uIcc (a b s : ℝ) : stripDistance a b s ∈ uIcc a b :=
  convex_uIcc a b left_mem_uIcc right_mem_uIcc (sub_nonneg.2 (projIcc 0 1 zero_le_one s).2.2)
    (projIcc 0 1 zero_le_one s).2.1 (sub_add_cancel _ _)

theorem continuous_loop_stripDistance (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Continuous fun p : I × ℝ => R.loop (stripDistance a b p.2) p.1 := by
  have hl : ∀ p : I × ℝ, stripDistance a b p.2 ∈ Icc (0 : ℝ) 1 := fun p =>
    uIcc_subset_Icc ha hb (stripDistance_mem_uIcc a b p.2)
  have hc : ∀ v, Continuous fun q : ℝ × ℝ => R.curve q.1 q.2 v := fun v => by
    simp only [curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub continuous_fst).mul
        ((continuous_apply v).comp (R.continuous_coreWeight.comp continuous_snd))).add
      (continuous_fst.mul ((continuous_apply v).comp
        (R.continuous_outerWeight.comp continuous_snd)))
  have hd : Continuous fun p : I × ℝ => ((stripDistance a b p.2, (p.1 : ℝ)) : ℝ × ℝ) :=
    ((continuous_stripDistance a b).comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)
  have hmem : ∀ p : I × ℝ, R.curve (stripDistance a b p.2) p.1 ∈ geometricRealization T'.complex :=
    fun p => R.curve_mem (hl p) p.1
  have hlift : Continuous fun p : I × ℝ =>
      (⟨R.curve (stripDistance a b p.2) p.1, hmem p⟩ : geometricRealization T'.complex) :=
    Continuous.subtype_mk (continuous_pi fun v => (hc v).comp hd) _
  have e : (fun p : I × ℝ => R.loop (stripDistance a b p.2) p.1) = fun p : I × ℝ =>
      T'.homeo ⟨R.curve (stripDistance a b p.2) p.1, hmem p⟩ := funext fun p =>
    T'.toTriangulation.extend_apply ⟨R.curve (stripDistance a b p.2) p.1, hmem p⟩
  rw [e]
  exact T'.homeo.continuous.comp hlift

/-- The strip of the loops between two distances: one period by the height. -/
def strip (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : C(I × ℝ, M) :=
  ⟨fun p => R.loop (stripDistance a b p.2) p.1, R.continuous_loop_stripDistance ha hb⟩

theorem strip_apply (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (p : I × ℝ) :
    R.strip ha hb p = R.loop (stripDistance a b p.2) p.1 := rfl

/-- The loop at a distance, over one period. -/
def loopEdge {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : C(I, M) :=
  ⟨fun t => R.loop l t, (R.continuous_loop hl).comp continuous_subtype_val⟩

/-- The chain of the strip between two distances. -/
def surface (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : singularChains M 2 :=
  pushChain (R.strip ha hb) 2
    (prismChain I 1 1 (pathSimplex (ContinuousMap.id I)).toChain)

/-- A loop closes up after one period. -/
theorem loop_one (l : ℝ) : R.loop l 1 = R.loop l 0 := by
  have h := R.curve_periodic l 0
  rw [zero_add] at h
  rw [loop, loop, h]

/-- The surface lies over the loops at the distances between the two bounds. -/
theorem surface_mem_chainsWithin (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    R.surface ha hb ∈ chainsWithin (image2 R.loop (uIcc a b) (Icc 0 1)) 2 :=
  pushChain_mem (R.strip ha hb) (fun p => by
    rw [R.strip_apply ha hb p]
    exact mem_image2_of_mem (f := R.loop) (stripDistance_mem_uIcc a b p.2) p.1.2) _

/-- The surface is bounded by its two loops. -/
theorem singularBoundary_surface (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    singularBoundary M 1 (R.surface ha hb) =
      (pathSimplex (R.loopEdge hb)).toChain - (pathSimplex (R.loopEdge ha)).toChain := by
  rw [surface, ← pushChain_singularBoundary, singularBoundary_prismChain,
    singularBoundary_pathSimplex, map_sub, map_sub, map_sub, map_sub, ← pushChain_comp,
    ← pushChain_comp, pushChain_toChain, pushChain_toChain]
  have hends : pushChain (R.strip ha hb) 1 (prismChain I 1 0
        (SingularSimplex.toChain (ContinuousMap.const _ (1 : I) : SingularSimplex I 0))) =
      pushChain (R.strip ha hb) 1 (prismChain I 1 0
        (SingularSimplex.toChain (ContinuousMap.const _ (0 : I) : SingularSimplex I 0))) := by
    simp only [prismChain_toChain, FiniteGauge.prismSum, map_sum, map_zsmul, pushChain_toChain]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    simp only [ContinuousMap.comp_apply, strip_apply, prismSimplex, ContinuousMap.prod_eval,
      ContinuousMap.const_apply, Icc.coe_one, Icc.coe_zero]
    exact R.loop_one _
  simp only [ContinuousMap.id_apply]
  rw [hends, sub_self, sub_zero]
  refine congrArg₂ (fun x y => SingularSimplex.toChain x - SingularSimplex.toChain y)
    (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_) <;>
    simp only [ContinuousMap.comp_apply, strip_apply, pathSimplex, loopEdge,
        ContinuousMap.prod_eval,
      ContinuousMap.const_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply, stripDistance_one,
      stripDistance_zero]

end Canon.SmoothTriangulation.RibbonCycle

end
