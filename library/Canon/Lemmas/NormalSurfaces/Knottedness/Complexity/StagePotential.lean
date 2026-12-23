/-
The potential of a stage: a sum over the cells that are no prisms.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Bound
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PrismCell

/-!
# The potential of a stage

The core of a stage consists of the cells that are no prisms between two lakes.  The rank of a core
cell is its complexity with, after it, the number of its glued darts that meet the core, and the
potential is the sum over the core cells of a fixed base to the power of the rank.  The base
exceeds the number of cells that can come from one cell in a step, so the potential falls when
cells give cells of no higher rank, one alone where the rank stays and of lower rank somewhere.

## Main definitions

* `PatternedComplex.IsCore`, `PatternedComplex.cellRank`, `PatternedComplex.stagePotential`.
* `PatternedComplex.IsSmallStage`: small core cells.

## Main results

* `PatternedComplex.IsDescent.stagePotential_le_and`: the potential along a descent.
* `PatternedComplex.card_coreDarts_le`: the core darts are linearly many in the potential.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset

open scoped Classical

/-- More than the children of a cell with `n` darts: two more than the families of subsets of a
set with `n` elements.  It is counted by `Nat.card`, so that it is not evaluated. -/
noncomputable def childBound (n : ℕ) : ℕ :=
  Nat.card (Finset (Finset (Fin n))) + 2

/-- The bound on children is at least two. -/
theorem two_le_childBound (n : ℕ) : 2 ≤ childBound n :=
  Nat.le_add_left 2 _

/-- Families of subsets of a set with at most `n` elements are fewer than the bound. -/
theorem card_powerset_powerset_lt {α : Type*} {s : Finset α} {n : ℕ} (hs : s.card ≤ n) :
    s.powerset.powerset.card < childBound n := by
  rw [childBound, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_finset,
    Fintype.card_fin, card_powerset, card_powerset]
  exact Nat.lt_add_right 1 (Nat.lt_succ_of_le
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hs)))

/-- The base of the potential, more than the children of a cell with 120 darts. -/
noncomputable def potentialBase : ℕ :=
  childBound 120

/-- The base of the potential is at least two. -/
theorem two_le_potentialBase : 2 ≤ potentialBase :=
  two_le_childBound 120

variable (C : PatternedComplex)

/-- The cell of the dart is no prism between two lakes. -/
def IsCore (d : Fin C.size) : Prop :=
  ¬ IsPrismCell d

/-- One dart of each core cell. -/
noncomputable def coreCells : Finset (Fin C.size) :=
  {d | C.IsCore d ∧ ∀ e ∈ cellDarts d, d ≤ e}

/-- The glued darts of a cell that meet the core. -/
noncomputable def coreGluedDarts (d : Fin C.size) : Finset (Fin C.size) :=
  {e ∈ cellDarts d | C.kind e = .glued ∧ C.IsCore (C.glue e)}

/-- The complexity of a cell, followed by the number of its glued darts that meet the core. -/
noncomputable def cellRank (d : Fin C.size) : ℕ :=
  complexity (cellDarts d) * 256 + (C.coreGluedDarts d).card

/-- The potential of a stage. -/
noncomputable def stagePotential : ℕ :=
  ∑ d ∈ C.coreCells, potentialBase ^ C.cellRank d

/-- The core cells are small. -/
structure IsSmallStage : Prop where
  /-- Core cells are small. -/
  weight_le : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120

variable {C}

/-- Being of one cell gives the same darts. -/
theorem cellDarts_eq_of_cellSetoid {d e : Fin C.size} (h : C.cellSetoid d e) :
    cellDarts d = cellDarts e :=
  Finset.ext fun x => by
    simp only [mem_cellDarts]
    exact ⟨fun hx => Setoid.trans' _ (Setoid.symm' _ h) hx, fun hx => Setoid.trans' _ h hx⟩

/-- Being core belongs to the cell. -/
theorem IsCore.congr {d e : Fin C.size} (h : C.cellSetoid d e) (hd : C.IsCore d) : C.IsCore e :=
  fun he => hd (he.congr (Setoid.symm' _ h))

/-- The rank belongs to the cell. -/
theorem cellRank_eq_of_cellSetoid {d e : Fin C.size} (h : C.cellSetoid d e) :
    C.cellRank d = C.cellRank e := by
  simp only [cellRank, coreGluedDarts, cellDarts_eq_of_cellSetoid h]

/-- Every core dart has the chosen dart of its cell. -/
theorem exists_mem_coreCells {d : Fin C.size} (hd : C.IsCore d) :
    ∃ e ∈ C.coreCells, C.cellSetoid d e := by
  have hne : (cellDarts d).Nonempty := ⟨d, mem_cellDarts.2 (Setoid.refl' _ d)⟩
  have hm := mem_cellDarts.1 (min'_mem _ hne)
  refine ⟨_, mem_filter.2 ⟨mem_univ _, hd.congr hm, fun x hx => ?_⟩, hm⟩
  rw [← cellDarts_eq_of_cellSetoid hm] at hx
  exact min'_le _ x hx

/-- A core cell has one chosen dart. -/
theorem eq_of_mem_coreCells {d e : Fin C.size} (hd : d ∈ C.coreCells) (he : e ∈ C.coreCells)
    (h : C.cellSetoid d e) : d = e :=
  le_antisymm ((mem_filter.1 hd).2.2 e (mem_cellDarts.2 h))
    ((mem_filter.1 he).2.2 d (mem_cellDarts.2 (Setoid.symm' _ h)))

/-- The glued darts meeting the core are no more than the weight. -/
theorem card_coreGluedDarts_le (d : Fin C.size) :
    (C.coreGluedDarts d).card ≤ weight (cellDarts d) :=
  (card_filter_le _ _).trans (card_le_weight _).1

/-- Cells of equal rank are equally complex. -/
theorem complexity_eq_of_cellRank_eq {C' : PatternedComplex} {d : Fin C.size} {e : Fin C'.size}
    (hd : weight (cellDarts d) ≤ 120) (he : weight (cellDarts e) ≤ 120)
    (h : C'.cellRank e = C.cellRank d) :
    complexity (cellDarts e) = complexity (cellDarts d) ∧
      (C'.coreGluedDarts e).card = (C.coreGluedDarts d).card := by
  have := card_coreGluedDarts_le d
  have := card_coreGluedDarts_le e
  simp only [cellRank] at h
  omega

/-- A cell that is no more complex, with no more glued darts at the core, has no higher rank. -/
theorem cellRank_le {C' : PatternedComplex} {d : Fin C.size} {e : Fin C'.size}
    (he : weight (cellDarts e) ≤ 120) (hc : complexity (cellDarts e) ≤ complexity (cellDarts d))
    (hq : complexity (cellDarts e) = complexity (cellDarts d) →
      (C'.coreGluedDarts e).card ≤ (C.coreGluedDarts d).card) :
    C'.cellRank e ≤ C.cellRank d := by
  have := card_coreGluedDarts_le e
  simp only [cellRank]
  rcases hc.lt_or_eq with h | h
  · omega
  · have := hq h
    omega

variable {C' : PatternedComplex} (φ : Fin C'.size → Fin C.size)

/-- The children of one cell weigh no more, and less unless one of them keeps its rank. -/
theorem sum_children_le {d : Fin C.size} {s : Finset (Fin C'.size)}
    (hcard : s.card < potentialBase) (hle : ∀ e ∈ s, C'.cellRank e ≤ C.cellRank d)
    (hone : ∀ e ∈ s, C'.cellRank e = C.cellRank d → ∀ e' ∈ s, e' = e) :
    ∑ e ∈ s, potentialBase ^ C'.cellRank e ≤ potentialBase ^ C.cellRank d ∧
      ((∀ e ∈ s, C'.cellRank e < C.cellRank d) →
        ∑ e ∈ s, potentialBase ^ C'.cellRank e < potentialBase ^ C.cellRank d) := by
  have hb : 1 ≤ potentialBase := (Nat.le_succ 1).trans two_le_potentialBase
  by_cases h : ∃ e ∈ s, C'.cellRank e = C.cellRank d
  · obtain ⟨e, he, heq⟩ := h
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨he, hone e he heq⟩, sum_singleton, heq]
    refine ⟨le_rfl, fun h => ?_⟩
    have := h e (mem_singleton_self e)
    omega
  · have hlt : ∀ e ∈ s, C'.cellRank e < C.cellRank d :=
      fun e he => (hle e he).lt_of_ne fun heq => h ⟨e, he, heq⟩
    have key : ∑ e ∈ s, potentialBase ^ C'.cellRank e < potentialBase ^ C.cellRank d := by
      rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · rw [sum_empty]
        exact Nat.pow_pos hb
      · obtain ⟨r, hr⟩ : ∃ r, C.cellRank d = r + 1 :=
          ⟨C.cellRank d - 1, by have := hlt e he; omega⟩
        calc ∑ e ∈ s, potentialBase ^ C'.cellRank e ≤ s.card * potentialBase ^ r := by
              rw [← smul_eq_mul, ← sum_const]
              exact sum_le_sum fun x hx => Nat.pow_le_pow_right hb (by have := hlt x hx; omega)
          _ < potentialBase * potentialBase ^ r :=
              Nat.mul_lt_mul_of_pos_right hcard (Nat.pow_pos hb)
          _ = potentialBase ^ C.cellRank d := by rw [hr, pow_succ']
    exact ⟨key.le, fun _ => key⟩

/-- A map of the core darts of one stage to the core of the stage before, under which a cell comes
from a cell, no cell gains rank, one that keeps it is alone and the children of a cell are few. -/
structure IsDescent : Prop where
  /-- Core darts come from core darts. -/
  core : ∀ e, C'.IsCore e → C.IsCore (φ e)
  /-- No rank rises. -/
  rank : ∀ e, C'.IsCore e → C'.cellRank e ≤ C.cellRank (φ e)
  /-- A cell that keeps its rank is the only child. -/
  unique : ∀ e e', C'.IsCore e → C'.IsCore e' → C.cellSetoid (φ e) (φ e') →
    C'.cellRank e = C.cellRank (φ e) → C'.cellSetoid e e'
  /-- The children of a cell are few. -/
  few : ∀ d, (C'.coreCells.filter fun e => C.cellSetoid d (φ e)).card < potentialBase

variable {φ}

/-- **The potential does not rise along a descent and falls unless every core cell keeps its
rank.** -/
theorem IsDescent.stagePotential_le_and (h : C.IsDescent φ) :
    C'.stagePotential ≤ C.stagePotential ∧
      ((∃ d, C.IsCore d ∧ ∀ e, C'.IsCore e → C.cellSetoid d (φ e) →
        C'.cellRank e < C.cellRank d) → C'.stagePotential < C.stagePotential) := by
  let s : Fin C.size → Finset (Fin C'.size) := fun d =>
    C'.coreCells.filter fun e => C.cellSetoid d (φ e)
  have hd : Set.PairwiseDisjoint (↑C.coreCells : Set (Fin C.size)) s := fun a ha b hb hab =>
    disjoint_left.2 fun e he he' => hab (eq_of_mem_coreCells ha hb
      (Setoid.trans' _ (mem_filter.1 he).2 (Setoid.symm' _ (mem_filter.1 he').2)))
  have hu : C.coreCells.biUnion s = C'.coreCells := by
    ext e
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain ⟨d, -, he⟩ := mem_biUnion.1 he
      exact (mem_filter.1 he).1
    · obtain ⟨d, hd, hde⟩ := exists_mem_coreCells (h.core e (mem_filter.1 he).2.1)
      exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨he, Setoid.symm' _ hde⟩⟩
  have hs : ∀ d, ∑ e ∈ s d, potentialBase ^ C'.cellRank e ≤ potentialBase ^ C.cellRank d ∧
      ((∀ e ∈ s d, C'.cellRank e < C.cellRank d) →
        ∑ e ∈ s d, potentialBase ^ C'.cellRank e < potentialBase ^ C.cellRank d) := fun d => by
    refine sum_children_le (h.few d) (fun e he => ?_) fun e he heq e' he' => ?_
    · obtain ⟨hec, hde⟩ := mem_filter.1 he
      rw [cellRank_eq_of_cellSetoid hde]
      exact h.rank e (mem_filter.1 hec).2.1
    · obtain ⟨hec, hde⟩ := mem_filter.1 he
      obtain ⟨hec', hde'⟩ := mem_filter.1 he'
      exact (eq_of_mem_coreCells hec hec' (h.unique e e' (mem_filter.1 hec).2.1
        (mem_filter.1 hec').2.1 (Setoid.trans' _ (Setoid.symm' _ hde) hde')
        (by rw [heq, cellRank_eq_of_cellSetoid hde]))).symm
  rw [stagePotential, ← hu, sum_biUnion hd]
  refine ⟨sum_le_sum fun d _ => (hs d).1, fun ⟨d, hd, hlt⟩ => ?_⟩
  obtain ⟨d', hd', hdd'⟩ := exists_mem_coreCells hd
  refine sum_lt_sum (fun d _ => (hs d).1) ⟨d', hd', (hs d').2 fun e he => ?_⟩
  obtain ⟨hec, hde⟩ := mem_filter.1 he
  rw [← cellRank_eq_of_cellSetoid hdd']
  exact hlt e (mem_filter.1 hec).2.1 (Setoid.trans' _ hdd' hde)

/-- Small core cells have few darts beside the potential. -/
theorem card_coreDarts_le (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120) :
    ({d | C.IsCore d} : Finset (Fin C.size)).card ≤ 120 * C.stagePotential := by
  have hsub : ({d | C.IsCore d} : Finset (Fin C.size)) ⊆ C.coreCells.biUnion cellDarts :=
    fun d hd => by
      obtain ⟨e, he, hde⟩ := exists_mem_coreCells (mem_filter.1 hd).2
      exact mem_biUnion.2 ⟨e, he, mem_cellDarts.2 (Setoid.symm' _ hde)⟩
  refine (card_le_card hsub).trans ?_
  rw [stagePotential, mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun d hd => ?_)
  exact ((card_le_weight _).1.trans (hw d (mem_filter.1 hd).2.1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos ((Nat.le_succ 1).trans two_le_potentialBase)))

end NormalSurfaces.Knottedness.PatternedComplex
