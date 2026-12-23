import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star

/-!
# Claspers with one edge in space

A clasper with one straight edge along the first axis and an end other than a node at each side;
with two leaves or disk-leaves it is a basic clasper.

## Main definitions

* `Canon.ClasperModels.chord`: the clasper with one edge;
* `Canon.ClasperModels.basicClasper`: the one with two disk-leaves;
* `Canon.ClasperModels.crossingLines`: two lines through its discs.
-/

noncomputable section

namespace Canon.ClasperModels

open Canon Canon.Clasper Set Topology Module
open Canon.ClasperCharts (Space3 endChart endChart_zero endChart_one)
open scoped Manifold ContDiff

/-- The ends of a clasper with one edge: the two ends of the edge lie at different constituents. -/
def chordEnds (k : Fin 2 → Constituent) (hk : ∀ v, k v ≠ .node) :
    (Σ v, Fin (k v).numEnds) ≃ Fin 1 × Bool where
  toFun x := (0, x.1 == 1)
  invFun i := ⟨cond i.2 1 0, ⟨0, by rw [numEnds_eq_one (hk _)]; norm_num⟩⟩
  left_inv := by
    rintro ⟨v, j, hj⟩
    rw [numEnds_eq_one (hk _)] at hj
    obtain rfl : j = 0 := by omega
    fin_cases v <;> simp
  right_inv := by
    rintro ⟨e, b⟩
    cases b <;> simp [Fin.eq_zero e]

theorem chordEnds_apply (k : Fin 2 → Constituent) (hk : ∀ v, k v ≠ .node)
    (x : Σ v, Fin (k v).numEnds) : chordEnds k hk x = (0, x.1 == 1) := rfl

/-- A clasper with one edge along the first axis and an end of kind `k v` at each side. -/
def chord (k : Fin 2 → Constituent) (hk : ∀ v, k v ≠ .node) :
    GraphClasper (standardOrientation 3) where
  numConstituents := 2
  numEdges := 1
  kind := k
  endEquiv := chordEnds k hk
  constituentChart := endChart
  edgeChart _ := id
  constituentChart_isPositiveEmbeddingOn v := by
    exact ClasperCharts.endChart_positive (Clasper.Constituent.isOpen_chartDomain _) v
  edgeChart_isPositiveEmbeddingOn _ :=
    ⟨IsOpenEmbedding.id.comp isOpen_univ.isOpenEmbedding_subtypeVal, contMDiffOn_id,
      finrank_euclideanSpace_fin, fun p _ => Skein.Closure.isPositiveFrame_id _ p⟩
  constituents_disjoint v w hvw := by
    have key : ∀ v : Fin 2, ∀ p ∈ endChart v '' (k v).region,
        (v = 0 ∧ p 0 < 0) ∨ (v = 1 ∧ 0 < p 0) := by
      rintro v _ ⟨q, hq, rfl⟩
      obtain ⟨⟨-, h⟩, -, -⟩ := region_subset_slab (hk v) hq
      fin_cases v
      · left; simp [endChart_zero]; linarith
      · right; simp [endChart_one]; linarith
    refine Set.disjoint_left.2 fun p hv hw => ?_
    rcases key v p hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases key w p hw with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;>
      first | exact hvw rfl | linarith
  edges_disjoint e f hef := absurd (Subsingleton.elim e f) hef
  joined := by
    rintro ⟨v, j⟩
    refine ⟨true, fun p _ => ?_⟩
    rw [turn_eq_self (hk v)]
    fin_cases v <;> ext i <;> fin_cases i <;>
      simp [endChart_zero, endChart_one, chordEnds_apply, joinMap, edgeTurn]
  inter_subset := by
    rintro v e _ ⟨⟨q, hq, rfl⟩, q', hq', he⟩
    obtain ⟨⟨-, h0⟩, ⟨h1, h1'⟩, h2, h2'⟩ := region_subset_slab (hk v) hq
    obtain rfl : q' = endChart v q := he
    obtain ⟨⟨h3, h3'⟩, -, -⟩ := mem_edgeRegion.1 hq'
    refine mem_iUnion₂.2 ⟨⟨0, by rw [numEnds_eq_one (hk v)]; norm_num⟩, Subsingleton.elim _ _,
      q, ⟨q, ⟨⟨?_, h0⟩, ⟨h1, h1'⟩, h2, h2'⟩, turn_eq_self (hk v) _ q⟩, rfl⟩
    fin_cases v
    · simp [endChart_zero] at h3; linarith
    · simp [endChart_one] at h3'; linarith

/-- The basic clasper with two disk-leaves. -/
def basicClasper : GraphClasper (standardOrientation 3) := chord (fun _ => .diskLeaf) (by simp)

/-- The straight line through the disc at the left end and the one at the right end. -/
def crossingLines : Set Space3 := {p | p 0 = -9 ∧ p 1 = 0} ∪ {p | p 0 = 9 ∧ p 2 = 0}

/-- Each line crosses its disc in one point. -/
theorem basicClasper_meets : ∀ v, basicClasper.DiskLeafMeets crossingLines v {((1 : ℝ), 0)} := by
  intro v
  refine ⟨by simp; norm_num, fun p hp => ?_⟩
  obtain ⟨⟨h0, h0'⟩, -, -⟩ := hp
  change endChart v p ∈ crossingLines ↔ _
  obtain rfl | rfl : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨v, rfl⟩
  all_goals simp [crossingLines, endChart_zero, endChart_one, Prod.ext_iff]
  all_goals grind

/-- The lines miss the edge. -/
theorem edge_disjoint_crossingLines :
    Disjoint (id '' edgeRegion) crossingLines := by
  rw [image_id, Set.disjoint_left]
  intro p hp
  obtain ⟨⟨h0, h0'⟩, -, -⟩ := mem_edgeRegion.1 hp
  simp [crossingLines]
  constructor <;> intro h <;> linarith

end Canon.ClasperModels
