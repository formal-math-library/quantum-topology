/-
The product of a triangle in the line and a simplex, mapped by a map of the ball.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Simplices
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Staircase

/-!
# The grid of a triangle and a simplex in the ball

For a map `φ` of the unit ball of `ℂ^(e+1)`, a triangle `α` in the line and a simplex `p` of
`ℂ^e`, the product of the two standard simplices maps by `φ`.  The points of the simplices read
from lists are the affine combinations of the pairs of vertices.

## Main definitions

* `StableMappingClass.Moduli.gridMap`: the map of the product;
* `StableMappingClass.Moduli.gridSimplex`: its simplex at given vertices.

## Main results

* `StableMappingClass.Moduli.toMap_gridSimplex`: the points of a simplex.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

/-- The standard simplex of dimension `n` as a space in any universe. -/
abbrev StdSpace (n : ℕ) : Type u := ULift.{u} (stdSimplex ℝ (Fin (n + 1)))

/-- The identical simplex of the standard simplex. -/
def stdSingularSimplex (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (StdSpace.{u} n))) _⦋n⦌ :=
  SingularSimplex.ofMap ⟨ULift.up, continuous_uliftUp⟩

/-- The identical simplex sends a point to itself. -/
theorem toMap_stdSingularSimplex {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (stdSingularSimplex.{u} n) t = ULift.up t := by
  rw [stdSingularSimplex, SingularSimplex.toMap_ofMap]
  rfl

variable {Y : Type u} [TopologicalSpace Y] {e n : ℕ}

/-- A point with coordinates in the unit balls lies in the unit ball. -/
theorem cons_mem_ball {z : ℂ} (hz : ‖z‖ < 1) {c : Fin e → ℂ} (hc : c ∈ Metric.ball 0 1) :
    (Fin.cons z c : Fin (e + 1) → ℂ) ∈ Metric.ball 0 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  exact fun i => Fin.cases (by simpa using hz)
    (fun i => by simpa using (pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 hc) i) i

/-- The last coordinates of a point of the unit ball lie in the unit ball. -/
theorem tail_mem_ball (b : Metric.ball (0 : Fin (e + 1) → ℂ) 1) :
    Fin.tail b.1 ∈ Metric.ball (0 : Fin e → ℂ) 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
  exact fun i => (pi_norm_lt_iff one_pos).1 (mem_ball_zero_iff.1 b.2) i.succ

variable (φ : C(Metric.ball (0 : Fin (e + 1) → ℂ) 1, Y)) {α : Fin 3 → ℂ} (hα : ∀ i, ‖α i‖ < 1)
  {p : Fin (n + 1) → (Fin e → ℂ)} (hp : ∀ j, p j ∈ Metric.ball (0 : Fin e → ℂ) 1)

/-- The product of the two simplices followed by the map. -/
def gridMap : C(StdSpace.{u} 2 × StdSpace.{u} n, Y) :=
  φ.comp ⟨fun z => ⟨Fin.cons (SingularSimplex.affine α z.1.down)
      (SingularSimplex.affine p z.2.down),
    cons_mem_ball (mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1).sum_mem (fun i _ => z.1.down.2.1 i)
        z.1.down.2.2 fun i _ => mem_ball_zero_iff.2 (hα i)))
      ((convex_ball (0 : Fin e → ℂ) 1).sum_mem (fun j _ => z.2.down.2.1 j) z.2.down.2.2
        fun j _ => hp j)⟩,
    (Continuous.finCons ((SingularSimplex.affine α).continuous.comp
      (continuous_uliftDown.comp continuous_fst)) ((SingularSimplex.affine p).continuous.comp
      (continuous_uliftDown.comp continuous_snd))).subtype_mk _⟩

/-- The simplex of the product at given vertices, followed by the map. -/
def gridSimplex {r : ℕ} (v : Fin (r + 1) → Fin 3 × Fin (n + 1)) :
    (TopCat.toSSet.obj (TopCat.of Y)) _⦋r⦌ :=
  (TopCat.toSSet.map (TopCat.ofHom (gridMap φ hα hp))).app (op ⦋r⦌)
    (pairSimplex (SingularSimplex.reindex (Prod.fst ∘ v) (stdSingularSimplex 2))
      (SingularSimplex.reindex (Prod.snd ∘ v) (stdSingularSimplex n)))

/-- A pulled back cochain on a simplex read from a list. -/
theorem singularCochainMap_gridMap {r : ℕ} (χ : singularCochain Y ℂ r)
    (v : Fin (r + 1) → Fin 3 × Fin (n + 1)) :
    singularCochainMap ℂ ℂ r (gridMap φ hα hp) χ
      (pairSimplex (SingularSimplex.reindex (Prod.fst ∘ v) (stdSingularSimplex 2))
        (SingularSimplex.reindex (Prod.snd ∘ v) (stdSingularSimplex n))) =
      χ (gridSimplex φ hα hp v) :=
  rfl

/-- **The points of a simplex of the grid.** -/
theorem toMap_gridSimplex {r : ℕ} (v : Fin (r + 1) → Fin 3 × Fin (n + 1))
    (t : stdSimplex ℝ (Fin (r + 1)))
    {b : Metric.ball (0 : Fin (e + 1) → ℂ) 1}
    (hb : b.1 = Fin.cons (SingularSimplex.affine (α ∘ Prod.fst ∘ v) t)
      (SingularSimplex.affine (p ∘ Prod.snd ∘ v) t)) :
    SingularSimplex.toMap (gridSimplex φ hα hp v) t = φ b := by
  change gridMap φ hα hp (SingularSimplex.toMap (pairSimplex
    (SingularSimplex.reindex (Prod.fst ∘ v) (stdSingularSimplex 2))
    (SingularSimplex.reindex (Prod.snd ∘ v) (stdSingularSimplex n))) t) = _
  rw [toMap_pairSimplex_reindex, toMap_stdSingularSimplex, toMap_stdSingularSimplex]
  refine congrArg φ (Subtype.ext ?_)
  rw [hb]
  change (Fin.cons (SingularSimplex.affine α (stdSimplex.map (Prod.fst ∘ v) t))
    (SingularSimplex.affine p (stdSimplex.map (Prod.snd ∘ v) t)) : Fin (e + 1) → ℂ) = _
  rw [SingularSimplex.affine_map, SingularSimplex.affine_map]

/-- The faces of a simplex of the grid are simplices of the grid. -/
theorem reindex_gridSimplex {r k : ℕ} (f : Fin (k + 1) → Fin (r + 1))
    (v : Fin (r + 1) → Fin 3 × Fin (n + 1)) :
    SingularSimplex.reindex f (gridSimplex φ hα hp v) = gridSimplex φ hα hp (v ∘ f) := by
  refine SingularSimplex.ext_toMap fun t => ?_
  rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
  have hb : ∀ w : stdSimplex ℝ (Fin (r + 1)),
      (Fin.cons (SingularSimplex.affine (α ∘ Prod.fst ∘ v) w)
        (SingularSimplex.affine (p ∘ Prod.snd ∘ v) w) : Fin (e + 1) → ℂ) ∈ Metric.ball 0 1 :=
    fun w => cons_mem_ball (mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1).sum_mem
      (fun i _ => w.2.1 i) w.2.2 fun i _ => mem_ball_zero_iff.2 (hα _)))
      ((convex_ball (0 : Fin e → ℂ) 1).sum_mem (fun j _ => w.2.1 j) w.2.2 fun j _ => hp _)
  refine (toMap_gridSimplex φ hα hp v (stdSimplex.map f t) (b := ⟨_, hb _⟩) rfl).trans
    (toMap_gridSimplex φ hα hp (v ∘ f) t ?_).symm
  change (Fin.cons (SingularSimplex.affine (α ∘ Prod.fst ∘ v) (stdSimplex.map f t))
    (SingularSimplex.affine (p ∘ Prod.snd ∘ v) (stdSimplex.map f t)) : Fin (e + 1) → ℂ) = _
  rw [SingularSimplex.affine_map, SingularSimplex.affine_map]
  rfl

/-- **A list meets the product point only through the corner**: if no vertex lies over both the
last vertex of the triangle and the first of the simplex, the two weights there sum to at most
one. -/
theorem map_add_map_le_one {r : ℕ} (v : Fin (r + 1) → Fin 3 × Fin (n + 1))
    (hv : ∀ k, (v k).2 = 0 → (v k).1 ≠ 2) (t : stdSimplex ℝ (Fin (r + 1))) :
    stdSimplex.map (Prod.fst ∘ v) t 2 + stdSimplex.map (Prod.snd ∘ v) t 0 ≤ 1 := by
  classical
  rw [AlgebraicTopology.stdSimplex_map_apply, AlgebraicTopology.stdSimplex_map_apply, ← Finset.sum_union]
  · exact (Finset.sum_le_univ_sum_of_nonneg t.2.1).trans (stdSimplex.sum_eq_one t).le
  · exact Finset.disjoint_filter.2 fun k _ h h' => hv k h' h

end StableMappingClass.Moduli
