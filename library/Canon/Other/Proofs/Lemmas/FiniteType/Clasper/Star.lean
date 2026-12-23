import Canon.Other.Proofs.FiniteType.Clasper.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.StandardCharts
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Map
import Mathlib.Data.Fintype.BigOperators

/-!
# Star-shaped claspers in space

A node at the origin with three straight edges along the axes, each to an outer end of any kind
other than a node; with three leaves this is the standard Y-graph.
-/

noncomputable section

namespace Canon.ClasperModels

open Canon Canon.Clasper Set Topology Module
open Canon.ClasperCharts (Space3 flipLinear flipLinear_apply endChart endChart_zero endChart_one)
open scoped Manifold ContDiff

theorem nodeTurn_zero (p : EuclideanSpace ℝ (Fin 3)) : nodeTurn 0 p = p := by
  ext i; simp [nodeTurn]

theorem nodeTurn_one (p : EuclideanSpace ℝ (Fin 3)) : nodeTurn 1 p = !₂[p 2, p 0, p 1] := by
  ext i; fin_cases i <;> simp [nodeTurn] <;> rfl

theorem nodeTurn_two (p : EuclideanSpace ℝ (Fin 3)) : nodeTurn 2 p = !₂[p 1, p 2, p 0] := by
  ext i; fin_cases i <;> simp [nodeTurn] <;> rfl

theorem turn_eq_self {k : Constituent} (hk : k ≠ .node) (j : Fin k.numEnds) (p : Space3) :
    k.turn j p = p := by
  have h : (Fin.castLE k.numEnds_le j : Fin 3) = 0 := by
    have hj : (j : ℕ) = 0 := by
      have := j.isLt; cases k <;> simp_all [Constituent.numEnds]
    exact Fin.ext (by simpa using hj)
  rw [Constituent.turn, h, nodeTurn_zero]

/-- An affine map of positive determinant is a positive embedding of every open set. -/
theorem isPositiveEmbeddingOn_affine {U : Set Space3} (hU : IsOpen U) (c : Space3)
    (L : Space3 ≃L[ℝ] Space3)
    (hL : 0 < Matrix.det (Matrix.of fun i j => L (EuclideanSpace.single j 1) i)) :
    IsPositiveEmbeddingOn (standardOrientation 3) U fun p => c + L p :=
  ClasperCharts.affine_positive hU c L hL

theorem region_subset_slab {k : Constituent} (hk : k ≠ .node) : k.region ⊆ slab := by
  cases k <;> simp_all [Constituent.region]

theorem mem_edgeRegion {p : Space3} : p ∈ edgeRegion ↔
    p 0 ∈ Icc (-6 : ℝ) 6 ∧ p 1 ∈ Icc (-2 : ℝ) 2 ∧ p 2 ∈ Icc (-2 : ℝ) 2 := by
  constructor
  · rintro h
    obtain ⟨b, q, ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, rfl⟩ := mem_iUnion.1 h
    cases b <;> simp [edgeTurn] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    rcases le_or_gt (p 0) 0 with h | h
    · refine mem_iUnion.2 ⟨false, !₂[-p 0, p 1, -p 2], ?_, ?_⟩
      · simp only [slab, mem_ofPred_eq, mem_Icc]
        simp
        exact ⟨⟨by linarith, by linarith⟩, ⟨h1, h1'⟩, by linarith, by linarith⟩
      · ext i; fin_cases i <;> simp [edgeTurn]
    · refine mem_iUnion.2 ⟨true, !₂[p 0, p 2, -p 1], ?_, ?_⟩
      · simp only [slab, mem_ofPred_eq, mem_Icc]
        simp
        exact ⟨⟨by linarith, h0'⟩, ⟨h2, h2'⟩, by linarith, by linarith⟩
      · ext i; fin_cases i <;> simp [edgeTurn]

theorem numEnds_eq_one {k : Constituent} (hk : k ≠ .node) : k.numEnds = 1 := by
  cases k <;> simp_all [Constituent.numEnds]

/-- The cyclic change of coordinates as a linear equivalence. -/
def nodeTurnEquiv (j : Fin 3) : Space3 ≃L[ℝ] Space3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := nodeTurn j
      map_add' := fun p q => by ext i; simp [nodeTurn]
      map_smul' := fun c p => by ext i; simp [nodeTurn]
      invFun := nodeTurn (-j)
      left_inv := fun p => by ext i; simp [nodeTurn]
      right_inv := fun p => by ext i; simp [nodeTurn] }

theorem nodeTurnEquiv_apply (j : Fin 3) (p : Space3) : nodeTurnEquiv j p = nodeTurn j p := rfl

theorem det_nodeTurn_pos (j : Fin 3) :
    0 < Matrix.det (Matrix.of fun i k => nodeTurnEquiv j (EuclideanSpace.single k 1) i) := by
  fin_cases j <;>
    simp [Matrix.det_fin_three, nodeTurnEquiv_apply, nodeTurn_zero, nodeTurn_one, nodeTurn_two]

theorem det_comp_pos {A B : Space3 ≃L[ℝ] Space3}
    (hA : 0 < Matrix.det (Matrix.of fun i j => A (EuclideanSpace.single j 1) i))
    (hB : 0 < Matrix.det (Matrix.of fun i j => B (EuclideanSpace.single j 1) i)) :
    0 < Matrix.det (Matrix.of fun i j => B.trans A (EuclideanSpace.single j 1) i) := by
  have : (Matrix.of fun i j => B.trans A (EuclideanSpace.single j 1) i) =
      (Matrix.of fun i j => A (EuclideanSpace.single j 1) i) *
        Matrix.of fun i j => B (EuclideanSpace.single j 1) i := by
    ext i j
    have h : B (EuclideanSpace.single j 1) =
        ∑ k, B (EuclideanSpace.single j 1) k • EuclideanSpace.single k (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
    simp only [Matrix.of_apply, ContinuousLinearEquiv.trans_apply, Matrix.mul_apply]
    conv_lhs => rw [h]
    simp [Fin.sum_univ_three, mul_comm]
  rw [this, Matrix.det_mul]
  exact mul_pos hA hB

theorem abs_le_two_of_mem_node_region {p : Space3} (hp : p ∈ Constituent.node.region) (i : Fin 3) :
    p i ∈ Icc (-3 : ℝ) 6 ∧ (6 < p i → False) ∧ ∀ k, k ≠ i → 2 < |p k| → |p i| ≤ 2 := by
  obtain ⟨j, q, ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩, rfl⟩ := mem_iUnion.1 hp
  fin_cases j <;> fin_cases i <;>
    simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two, abs_le, lt_abs, Fin.forall_fin_succ] <;> grind

/-- The kinds of a node with three outer ends of kinds `k`. -/
def starKind (k : Fin 3 → Constituent) : Fin 4 → Constituent := Fin.cons .node k

/-- The ends: the node has one at the near side of each edge. -/
def starEnds (k : Fin 3 → Constituent) (hk : ∀ v, k v ≠ .node) :
    (Σ v, Fin (starKind k v).numEnds) ≃ Fin 3 × Bool where
  toFun x :=
    Fin.cases (motive := fun v => Fin (starKind k v).numEnds → Fin 3 × Bool)
      (fun j => (Fin.castLE le_rfl j, false)) (fun v _ => (v, true)) x.1 x.2
  invFun i :=
    bif i.2 then ⟨i.1.succ, ⟨0, by simp [starKind, numEnds_eq_one (hk _)]⟩⟩
    else ⟨0, Fin.castLE le_rfl i.1⟩
  left_inv := by
    rintro ⟨v, j⟩
    cases v using Fin.cases with
    | zero => simp; rfl
    | succ v =>
      have : Subsingleton (Fin (starKind k v.succ).numEnds) := by
        simp only [starKind, Fin.cons_succ, numEnds_eq_one (hk v)]; infer_instance
      simp only [Fin.cases_succ, cond_true, Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Subsingleton.elim _ _
  right_inv := by rintro ⟨e, b⟩; cases b <;> simp; rfl

/-- The linear part of the chart of a constituent of the star. -/
def starLinear : Fin 4 → Space3 ≃L[ℝ] Space3 :=
  Fin.cons (ContinuousLinearEquiv.refl ℝ _) fun j => flipLinear.trans (nodeTurnEquiv j)

/-- The chart of a constituent of the star. -/
def starChart (v : Fin 4) (p : Space3) : Space3 :=
  (Fin.cons 0 fun j => nodeTurn j !₂[20, 0, 0] : Fin 4 → Space3) v + starLinear v p

theorem starChart_zero (p : Space3) : starChart 0 p = p := by simp [starChart, starLinear]

theorem starChart_succ (j : Fin 3) (p : Space3) :
    starChart j.succ p = nodeTurn j !₂[20 - p 0, p 2, p 1] := by
  simp only [starChart, starLinear, Fin.cons_succ]
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [nodeTurnEquiv_apply, flipLinear_apply, nodeTurn_zero, nodeTurn_one, nodeTurn_two] <;>
    ring

/-- The chart of an edge of the star. -/
def starEdge (j : Fin 3) (p : Space3) : Space3 :=
  nodeTurn j !₂[10, 0, 0] + nodeTurnEquiv j p

theorem starEdge_apply (j : Fin 3) (p : Space3) :
    starEdge j p = nodeTurn j !₂[p 0 + 10, p 1, p 2] := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [starEdge, nodeTurnEquiv_apply, nodeTurn_zero, nodeTurn_one, nodeTurn_two] <;> ring

theorem coord_of_mem_outer {k : Constituent} (hk : k ≠ .node) {j : Fin 3} {p : Space3}
    (hp : p ∈ starChart j.succ '' k.region) :
    14 ≤ p j ∧ ∀ i, i ≠ j → |p i| ≤ 2 := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := region_subset_slab hk hq
  rw [starChart_succ]
  fin_cases j <;>
    simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two, abs_le,
      Fin.forall_fin_succ] <;> grind

theorem coord_of_mem_edge {j : Fin 3} {p : Space3} (hp : p ∈ starEdge j '' edgeRegion) :
    4 ≤ p j ∧ p j ≤ 16 ∧ ∀ i, i ≠ j → |p i| ≤ 2 := by
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := mem_edgeRegion.1 hq
  fin_cases j <;>
    simp [starEdge_apply, nodeTurn_zero, nodeTurn_one, nodeTurn_two, abs_le,
      Fin.forall_fin_succ] <;> grind

/-- A node at the origin with an edge along each axis to an end of kind `k j`. -/
def starClasper (k : Fin 3 → Constituent) (hk : ∀ v, k v ≠ .node) :
    GraphClasper (standardOrientation 3) where
  numConstituents := 4
  numEdges := 3
  kind := starKind k
  endEquiv := starEnds k hk
  constituentChart := starChart
  edgeChart := starEdge
  constituentChart_isPositiveEmbeddingOn v := by
    refine isPositiveEmbeddingOn_affine (Constituent.isOpen_chartDomain _) _ _ ?_
    cases v using Fin.cases with
    | zero => simp [starLinear, Matrix.det_fin_three]
    | succ j =>
      simp only [starLinear, Fin.cons_succ]
      exact det_comp_pos (det_nodeTurn_pos j)
        (by simp [Matrix.det_fin_three, flipLinear_apply])
  edgeChart_isPositiveEmbeddingOn j :=
    isPositiveEmbeddingOn_affine isOpen_univ _ _ (det_nodeTurn_pos j)
  constituents_disjoint v w hvw := by
    refine Set.disjoint_left.2 fun p hv hw => ?_
    cases v using Fin.cases with
    | zero =>
      cases w using Fin.cases with
      | zero => exact hvw rfl
      | succ j =>
        obtain ⟨q, hq, rfl⟩ := hv
        have h := coord_of_mem_outer (hk j) hw
        rw [starChart_zero] at h
        linarith [(abs_le_two_of_mem_node_region hq j).1.2, h.1]
    | succ i =>
      have h := coord_of_mem_outer (hk i) hv
      cases w using Fin.cases with
      | zero =>
        obtain ⟨q, hq, rfl⟩ := hw
        rw [starChart_zero] at h
        linarith [(abs_le_two_of_mem_node_region hq i).1.2, h.1]
      | succ j =>
        have h' := coord_of_mem_outer (hk j) hw
        have := abs_le.1 (h'.2 i fun e => hvw (congrArg Fin.succ e))
        linarith [h.1]
  edges_disjoint i j hij := Set.disjoint_left.2 fun p hi hj => by
    have := abs_le.1 ((coord_of_mem_edge hj).2.2 i hij)
    linarith [(coord_of_mem_edge hi).1]
  joined := by
    rintro ⟨v, j⟩
    refine ⟨true, fun p _ => ?_⟩
    cases v using Fin.cases with
    | zero =>
      simp only [starEnds, Equiv.coe_fn_mk, Fin.cases_zero, starChart_zero, starEdge_apply]
      show nodeTurn _ p = _
      congr 1
      ext i; fin_cases i <;> simp [edgeTurn, joinMap]
    | succ v =>
      simp only [starEnds, Equiv.coe_fn_mk, Fin.cases_succ, starChart_succ, starEdge_apply,
        turn_eq_self (show starKind k v.succ ≠ .node by simpa [starKind] using hk v)]
      congr 1
      ext i; fin_cases i <;> simp [edgeTurn, joinMap]; ring
  inter_subset := by
    rintro v e p ⟨hv, he⟩
    obtain ⟨h4, h16, hle⟩ := coord_of_mem_edge he
    cases v using Fin.cases with
    | zero =>
      obtain ⟨q, hq, rfl⟩ := hv
      simp only [starChart_zero] at h4 h16 hle
      refine mem_iUnion₂.2 ⟨(e : Fin 3), by simp [starEnds], q, ⟨nodeTurn (-e) q, ?_, ?_⟩, rfl⟩
      · have h6 := (abs_le_two_of_mem_node_region hq e).1.2
        fin_cases e <;>
          simp [joint, nodeTurn, abs_le, Fin.forall_fin_succ] at hle h4 h6 ⊢ <;> grind
      · show nodeTurn e (nodeTurn (-e) q) = q
        ext i; simp [nodeTurn]
    | succ v =>
      obtain ⟨h14, hle'⟩ := coord_of_mem_outer (hk v) hv
      obtain rfl : v = e := by
        by_contra h
        have := abs_le.1 (hle v h)
        linarith
      obtain ⟨q, hq, rfl⟩ := hv
      have hn : starKind k v.succ ≠ .node := by simpa [starKind] using hk v
      obtain ⟨⟨-, h0'⟩, h1, h2⟩ := region_subset_slab hn hq
      refine mem_iUnion₂.2 ⟨⟨0, by rw [numEnds_eq_one hn]; norm_num⟩, by simp [starEnds], q,
        ⟨q, ⟨⟨?_, h0'⟩, h1, h2⟩, turn_eq_self hn _ q⟩, rfl⟩
      rw [starChart_succ] at h16
      fin_cases v <;> simp [nodeTurn_zero, nodeTurn_one, nodeTurn_two] at h16 <;> linarith

/-- The clasper with a node and three leaves: a Y-graph. -/
def threeLeaves : GraphClasper (standardOrientation 3) := starClasper (fun _ => .leaf) (by simp)

theorem star_component (k : Fin 3 → Constituent) (hk : ∀ v, k v ≠ .node) (v w : Fin 4) :
    (starClasper k hk).InSameComponent v w := by
  have h : ∀ j : Fin 3, (starClasper k hk).Adjacent (0 : Fin 4) j.succ ∧
      (starClasper k hk).Adjacent j.succ (0 : Fin 4) := by
    intro j
    let a : Fin ((starClasper k hk).kind j.succ).numEnds :=
      ⟨0, by show 0 < (starKind k j.succ).numEnds; simp [starKind, numEnds_eq_one (hk j)]⟩
    exact ⟨⟨(j : Fin 3), a, by simp [starClasper, starEnds]; rfl⟩,
      ⟨a, (j : Fin 3), by simp [starClasper, starEnds]; rfl⟩⟩
  have h0 : ∀ u : Fin 4, (starClasper k hk).InSameComponent (0 : Fin 4) u ∧
      (starClasper k hk).InSameComponent u (0 : Fin 4) := by
    intro u
    cases u using Fin.cases with
    | zero => exact ⟨.refl, .refl⟩
    | succ j => exact ⟨.single (h j).1, .single (h j).2⟩
  exact (h0 v).2.trans (h0 w).1

end Canon.ClasperModels
