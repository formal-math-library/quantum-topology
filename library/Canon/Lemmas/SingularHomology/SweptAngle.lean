import Canon.Lemmas.SingularHomology.RealChainOf
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The angle swept by a singular simplex of the circle

A singular simplex of the circle lifts to the real line along `t ↦ exp (t i)`.  The angle swept by
a singular `1`-simplex is the increase of a lift between its two vertices; it does not depend on
the lift, the three faces of a `2`-simplex sweep angles with alternating sum zero, and the loop
winding `k` times around the circle sweeps `2πk`.

## Main definitions and results

* `TopCat.sweptAngle`: the angle swept by a singular `1`-simplex of the circle.
* `TopCat.sweptAngle_faces`: the alternating sum over the faces of a `2`-simplex is zero.
* `TopCat.sweptAngle_circleLoopSimplex`: the angle swept by a loop.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology

namespace TopCat

noncomputable section

/-- Two lifts to the real line of a singular `1`-simplex of the circle have the same increase
between any two points of the standard simplex: the map `t ↦ exp (t i)` from the real line onto
the circle is a covering map. -/
theorem circleSimplexLift_sub_eq (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle))
    (F G : C(stdSimplex ℝ (Fin 2), ℝ)) (hF : ∀ s, Circle.exp (F s) = σ s)
    (hG : ∀ s, Circle.exp (G s) = σ s) (v w : stdSimplex ℝ (Fin 2)) :
    F w - F v = G w - G v := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hc : Circle.exp (F v - G v) = 1 := by
    have h := (hF v).trans (hG v).symm
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, h, mul_inv_cancel]
  have cov : IsCoveringMap Circle.exp :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).homeomorph_comp AddCircle.homeomorphCircle'
  have h := cov.eq_of_comp_eq (g₁ := fun s => G s + (F v - G v)) (g₂ := F)
    (G.continuous.add continuous_const) F.continuous (by
      funext s
      show Circle.exp (G s + (F v - G v)) = Circle.exp (F s)
      rw [Circle.exp_add, hc, mul_one, hG, hF]) v (by ring)
  have hw : G w + (F v - G v) = F w := congrFun h w
  linarith

/-- Every singular simplex of the circle lifts to the real line. -/
theorem exists_circleSimplexLift {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), TopCat.of Circle)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), ℝ), ∀ s, Circle.exp (F s) = σ s := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  have := (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  have cov : IsCoveringMap Circle.exp :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).homeomorph_comp AddCircle.homeomorphCircle'
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts σ
    (stdSimplex.vertex 0) (Complex.arg ((σ (stdSimplex.vertex 0) : Circle) : ℂ))
    (Circle.exp_arg _)
  exact ⟨F, fun s => congrFun hF s⟩

/-- The angle swept by a singular `1`-simplex of the circle: the increase of a lift to the real
line from the vertex `0` to the vertex `1`. -/
def sweptAngle (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle)) : ℝ :=
  (exists_circleSimplexLift σ).choose (stdSimplex.vertex 1) -
    (exists_circleSimplexLift σ).choose (stdSimplex.vertex 0)

/-- The swept angle is computed by any lift. -/
theorem sweptAngle_eq (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle))
    (G : C(stdSimplex ℝ (Fin 2), ℝ)) (hG : ∀ s, Circle.exp (G s) = σ s) :
    sweptAngle σ = G (stdSimplex.vertex 1) - G (stdSimplex.vertex 0) :=
  circleSimplexLift_sub_eq σ _ G (exists_circleSimplexLift σ).choose_spec hG _ _

/-- The angles swept by the three faces of a singular `2`-simplex have alternating sum zero. -/
theorem sweptAngle_faces (τ : C(stdSimplex ℝ (Fin 3), TopCat.of Circle)) :
    sweptAngle (τ.comp (stdFace 0)) - sweptAngle (τ.comp (stdFace 1)) +
      sweptAngle (τ.comp (stdFace 2)) = 0 := by
  obtain ⟨T, hT⟩ := exists_circleSimplexLift τ
  have hface : ∀ i : Fin 3, sweptAngle (τ.comp (stdFace i)) =
      T (stdFace i (stdSimplex.vertex 1)) - T (stdFace i (stdSimplex.vertex 0)) := fun i =>
    sweptAngle_eq _ (T.comp (stdFace i)) fun s => hT _
  have hv : ∀ (i : Fin 3) (j : Fin 2),
      stdFace i (stdSimplex.vertex j) = stdSimplex.vertex (i.succAbove j) := fun i j =>
    stdSimplex.map_vertex _ _
  simp only [hface, hv]
  have e0 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
  have e1 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have e2 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have e3 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
  have e4 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
  have e5 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
  rw [e0, e1, e2, e3, e4, e5]
  ring

/-- The loop winding `k` times around the circle sweeps the angle `2πk`. -/
theorem sweptAngle_circleLoopSimplex (k : ℤ) :
    sweptAngle (circleLoopSimplex k) = 2 * Real.pi * k := by
  rw [sweptAngle_eq (circleLoopSimplex k)
    ⟨fun s => 2 * Real.pi * k * s.1 1, continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val)⟩ fun s => rfl]
  simp [stdSimplex.vertex]

end

end TopCat
