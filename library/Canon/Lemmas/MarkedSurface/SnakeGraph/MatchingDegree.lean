/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.LabelMatrix
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum
import Canon.MarkedSurface.SnakeGraph.Crossing

/-!
# The weight of a matching from its height set

Turning a tile of a matching over multiplies the weight by the ratio of the two pairs of opposite
sides of the tile, a monomial that depends only on the crossed arc: the column of the matrix
with a row for every label, boundary segments included.  So the weight of a perfect matching is
the weight of the minimal matching times these monomials over its height set.

## Main results

* `MarkedSurface.CrossingPath.prod_edgeLabel_eq_min_mul`: the weight from the height set.
* `MarkedSurface.CrossingPath.column_eq`: the monomial of a tile is a column of the matrix.
-/

open Cluster.Snake
open scoped Manifold Classical

noncomputable section

namespace MarkedSurface.CrossingPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
  (c : CrossingPath R.triangulation.side d) {A : Type*} [CommGroup A]
  (W : ι ⊕ Fin R.segmentCount → A)

/-- The ratio of the side after a side to the side before it, in their triangle. -/
def cornerRatio (a : Fin R.faceCount × Fin 3) : A :=
  W (R.triangulation.side a.1 (a.2 + 1)) / W (R.triangulation.side a.1 (a.2 + 1 + 1))

/-- The factor of a crossing, from that of the zero vector and the ratios at its two triangles. -/
theorem slotWeight_eq {h : ℕ → Bool} (hA : Allowed c.turn d h) (j : ℕ) (hj : j < d) :
    c.slotWeight W h j = c.slotWeight W (fun _ => false) j *
      ((bif h j then cornerRatio W (c.entryDart ⟨j, hj⟩) else 1) *
        if hj' : j + 1 < d then
          (bif h (j + 1) then cornerRatio W (c.exitDart ⟨j + 1, hj'⟩) else 1)
        else 1) := by
  by_cases hj' : j + 1 < d
  · have hx := c.exit_succ_eq j hj'
    have ht : c.turn j = decide (c.exit ⟨j + 1, hj'⟩ ≠ c.entry ⟨j, hj⟩ + 1) := by
      simp [turn, hj']
    rw [← ht] at hx
    have hf : (⟨j + 1, hj'⟩ : Fin d).castSucc = (⟨j, hj⟩ : Fin d).succ := Fin.ext rfl
    have hd' : c.exitDart ⟨j + 1, hj'⟩ = ((c.entryDart ⟨j, hj⟩).1,
        (c.entryDart ⟨j, hj⟩).2 + bif c.turn j then 2 else 1) := by
      rw [exitDart, entryDart, hf, hx]
    have a0 := hA j hj'
    have f : ∀ a : Fin 3, a + 1 + 1 = a + 2 ∧ a + 2 + 1 = a := by decide
    have hlab : W (Sum.inl (c.label ⟨j, hj⟩)) =
        W (R.triangulation.side (c.entryDart ⟨j, hj⟩).1 (c.entryDart ⟨j, hj⟩).2) :=
      congrArg W (c.side_entry _).symm
    simp only [dif_pos hj', hd', slotWeight, hlab]
    generalize he : c.entryDart ⟨j, hj⟩ = e
    cases t : c.turn j <;> cases u : h j <;> cases u' : h (j + 1) <;>
      simp [hj, hj', Joins, t, u, u', he, Cluster.Farey.stripOuter, cornerRatio,
        f] at a0 ⊢
  · have hJ : ∀ g : ℕ → Bool, ¬ Joins c.turn d g j := fun g hJ => hj' hJ.1
    cases u : h j <;>
      simp [slotWeight, hj, hj', hJ, u, Cluster.Farey.stripOuter, cornerRatio]

/-- **The weight of a perfect matching from its height set.** -/
theorem prod_edgeLabel_eq_min_mul (hd : 0 < d) (col : ι → A)
    (hcol : ∀ j, col (c.label j) =
      cornerRatio W (c.exitDart j) * cornerRatio W (c.entryDart j))
    {Pmin P : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (hP : c.IsPerfectMatching P) {J : Finset (Fin d)} (hJ : c.IsHeightSet Pmin P J) :
    ∏ e ∈ P, W (c.edgeLabel e) = (∏ e ∈ Pmin, W (c.edgeLabel e)) * ∏ j ∈ J, col (c.label j) := by
  have hA := ((c.isPerfectMatching_iff P).1 hP).allowed
  rw [(c.isHeightSet_iff hmin hP J).1 hJ, ← c.heightMatching_heightOf hP, hmin.eq_zero,
    c.prod_edgeLabel_heightMatching W hd, c.prod_edgeLabel_heightMatching W hd,
    c.heightMatching_heightOf hP, Finset.prod_filter]
  set h := heightOf c.turn (c.tileEdges P)
  let t : ℕ → A := fun i =>
    if hi : i < d then bif h i then cornerRatio W (c.exitDart ⟨i, hi⟩) else 1 else 1
  let u : ℕ → A := fun i =>
    if hi : i < d then bif h i then cornerRatio W (c.entryDart ⟨i, hi⟩) else 1 else 1
  let b : Fin 3 → A := fun k => W (R.triangulation.side (c.exitDart ⟨0, hd⟩).1 k)
  let k₀ : Fin 3 := (c.exitDart ⟨0, hd⟩).2
  have hfirst : (bif h 0 then b (k₀ + 1) else b (k₀ + 1 + 1)) = b (k₀ + 1 + 1) * t 0 := by
    cases u0 : h 0 <;> simp [t, b, k₀, hd, u0, cornerRatio]
  have hprod : ∏ j ∈ Finset.range d, c.slotWeight W h j =
      (∏ j ∈ Finset.range d, c.slotWeight W (fun _ => false) j) *
        ((∏ j ∈ Finset.range d, u j) * ∏ j ∈ Finset.range d, t (j + 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [c.slotWeight_eq W hA j (Finset.mem_range.1 hj)]
    simp [u, t, Finset.mem_range.1 hj]
  have hcols : (∏ j : Fin d, if h j = true then col (c.label j) else 1) =
      ∏ j ∈ Finset.range d, t j * u j := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases uj : h j <;> simp [t, u, uj, hcol]
  have hshift : t 0 * ∏ j ∈ Finset.range d, t (j + 1) = ∏ j ∈ Finset.range d, t j := by
    rw [mul_comm, ← Finset.prod_range_succ', Finset.prod_range_succ]
    simp [t]
  simp only [b, k₀] at hfirst
  rw [hfirst, hprod, hcols, Finset.prod_mul_distrib, ← hshift]
  simp only [cond_false]
  ac_rfl

omit [CommGroup A] in
/-- **The monomial of a tile is a column of the matrix with all rows.** -/
theorem column_eq [DecidableEq ι] (j : Fin d) (l : ι ⊕ Fin R.segmentCount) :
    Multiplicative.ofAdd (R.labelMatrix l (c.label j)) =
      cornerRatio (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0)) (c.exitDart j) *
        cornerRatio (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0))
          (c.entryDart j) := by
  have hdarts : (Finset.univ.filter fun p : Fin R.faceCount × Fin 3 =>
      R.triangulation.side p.1 p.2 = Sum.inl (c.label j)) =
      {c.exitDart j, c.entryDart j} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hp => ?_, ?_⟩
    · rcases R.triangulation.side_le_two p (c.exitDart j) (c.entryDart j)
        (hp.trans (c.side_exit j).symm) ((c.side_exit j).trans (c.side_entry j).symm) with
        h | h | h
      · exact Or.inl h
      · exact absurd h (c.exit_ne_entry j)
      · exact Or.inr h
    · rintro (rfl | rfl)
      exacts [c.side_exit j, c.side_entry j]
  let ind : Fin R.faceCount × Fin 3 → ℤ := fun p =>
    if R.triangulation.side p.1 p.2 = l then 1 else 0
  have hratio : ∀ p, cornerRatio (fun i => Multiplicative.ofAdd (if i = l then (1 : ℤ) else 0)) p =
      Multiplicative.ofAdd (ind (nextSide p) - ind (nextSide (nextSide p))) := fun p => by
    simp only [cornerRatio, ind, nextSide, ofAdd_sub]
  have hsum : R.labelMatrix l (c.label j) = ∑ p : Fin R.faceCount × Fin 3,
      if R.triangulation.side p.1 p.2 = Sum.inl (c.label j) then
        ind (nextSide p) - ind (nextSide (nextSide p)) else 0 := by
    simp only [Realisation.labelMatrix, Matrix.of_apply,
      Surface.IdealTriangulation.skewAdjacency, Surface.skewAdjacency, Fintype.sum_prod_type,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have e : ∀ (p q : Prop) [Decidable p] [Decidable q],
        (if p ∧ q then (1 : ℤ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
      intro p q _ _; split_ifs <;> simp_all
    have e' : ∀ (p : Prop) [Decidable p] (x : ℤ),
        (if p then x else 0) = (if p then (1 : ℤ) else 0) * x := by
      intro p _ x; split_ifs <;> simp
    have key : ∀ α β : Fin 3 → ℤ, ∑ k, -(α k * β (k + 1) - β k * α (k + 1)) =
        ∑ k, β k * (α (k + 1) - α (k + 1 + 1)) := fun α β => by
      simp [Fin.sum_univ_three]; ring
    simp only [e, e' (R.triangulation.side f _ = _) (_ - _), ind, nextSide]
    exact key (fun k => if R.triangulation.side f k = l then 1 else 0)
      (fun k => if R.triangulation.side f k = Sum.inl (c.label j) then 1 else 0)
  rw [hsum, ← Finset.sum_filter, hdarts,
    Finset.sum_pair (show c.exitDart j ≠ c.entryDart j from c.exit_ne_entry j), hratio, hratio,
    ofAdd_add]

end MarkedSurface.CrossingPath
