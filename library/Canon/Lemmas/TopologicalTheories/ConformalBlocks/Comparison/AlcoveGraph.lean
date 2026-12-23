/-
The labels of level K of sl(N) as alcove diagrams, and the box between them.
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxTop
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.LabelDiagram
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux
import Mathlib.Data.Nat.ModEq

/-!
# Alcove diagrams as labels

An alcove diagram with `m` cells gives the label whose coordinates are the differences of its
rows.  Diagrams with one number of cells give different labels, every label occurs, and a cell is
added exactly when the label moves by a weight of the vector representation.

## Main definitions

* `FarTopology.ConformalBlocks.alcLabel`: the label of an alcove diagram.

## Main results

* `FarTopology.ConformalBlocks.alcLabel_injective`, `exists_alcLabel_eq`,
  `modEq_of_alcLabel_eq`: the diagrams of a label.
* `FarTopology.ConformalBlocks.alcLabel_root`: the root is the trivial label.
* `FarTopology.ConformalBlocks.edge_iff_exists_boxShift`, `exists_edge_of_weight`: the edges.
-/

noncomputable section

open KazhdanWenzl YoungDiagram QuantumGroup
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {N K : ℕ} (hN : 2 ≤ N) {m : ℕ}

/-- The difference of neighbouring rows telescopes. -/
theorem sum_sub_succ_range (r : ℕ → ℤ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (r i - r (i + 1)) = r 0 - r M :=
  Finset.sum_range_sub' r M

/-- **The label of an alcove diagram**: the differences of its rows. -/
def alcLabel (μ : Alc N (N + K) m) : LevelLabel hN K :=
  ⟨fun i => (μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen ((i : ℕ) + 1),
    (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
      ⟨fun i => by
        have := μ.1.1.rowLen_anti (i : ℕ) ((i : ℕ) + 1) (Nat.le_succ _)
        omega,
      by
        rw [Fin.sum_univ_eq_sum_range fun i =>
            (μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen (i + 1),
          sum_sub_succ_range fun i => (μ.1.1.rowLen i : ℤ)]
        have h := μ.2
        omega⟩⟩

/-- The coordinates of the label of a diagram. -/
theorem alcLabel_weight (μ : Alc N (N + K) m) (i : Fin (N - 1)) :
    (alcLabel hN μ).weight.1 i = (μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen ((i : ℕ) + 1) :=
  rfl

/-- Diagrams whose labels agree have rows which differ by one number. -/
theorem exists_rowLen_eq_add {m' : ℕ} {μ : Alc N (N + K) m} {μ' : Alc N (N + K) m'}
    (h : alcLabel hN μ = alcLabel hN μ') :
    ∃ c : ℤ, (∀ i < N, (μ.1.1.rowLen i : ℤ) = μ'.1.1.rowLen i + c) ∧
      (m : ℤ) = m' + N * c := by
  have hrow : ∀ i < N, (μ.1.1.rowLen i : ℤ) =
      μ'.1.1.rowLen i + ((μ.1.1.rowLen 0 : ℤ) - μ'.1.1.rowLen 0) := by
    intro i hi
    induction i with
    | zero => ring
    | succ i ih =>
      have hw := congrFun (congrArg (fun a => a.weight.1) h) ⟨i, by omega⟩
      simp only [alcLabel_weight] at hw
      have := ih (by omega)
      linarith
  refine ⟨_, hrow, ?_⟩
  have h1 : ∑ i ∈ Finset.range N, μ.1.1.rowLen i = m := by rw [sum_rowLen μ.1.2.2, μ.1.2.1]
  have h2 : ∑ i ∈ Finset.range N, μ'.1.1.rowLen i = m' := by rw [sum_rowLen μ'.1.2.2, μ'.1.2.1]
  have h3 : ((∑ i ∈ Finset.range N, μ.1.1.rowLen i : ℕ) : ℤ) =
      ((∑ i ∈ Finset.range N, μ'.1.1.rowLen i : ℕ) : ℤ) +
        N * ((μ.1.1.rowLen 0 : ℤ) - μ'.1.1.rowLen 0) := by
    push_cast
    rw [Finset.sum_congr rfl fun i hi => hrow i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [h1, h2] at h3

/-- **One label is carried by numbers of cells which agree modulo `N`.** -/
theorem modEq_of_alcLabel_eq {m' : ℕ} {μ : Alc N (N + K) m} {μ' : Alc N (N + K) m'}
    (h : alcLabel hN μ = alcLabel hN μ') : m ≡ m' [MOD N] := by
  obtain ⟨c, -, hc⟩ := exists_rowLen_eq_add hN h
  refine (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 ⟨-c, ?_⟩)
  linarith

/-- **The diagrams with `m` cells give different labels.** -/
theorem alcLabel_injective (m : ℕ) :
    Function.Injective (alcLabel hN : Alc N (N + K) m → LevelLabel hN K) := fun μ μ' h => by
  obtain ⟨c, hrow, hc⟩ := exists_rowLen_eq_add hN h
  obtain rfl : c = 0 := by
    have : (N : ℤ) * c = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by omega)
  refine Alc.ext (eq_of_forall_rowLen fun i => ?_)
  by_cases hi : i < N
  · exact_mod_cast (hrow i hi).trans (add_zero _)
  · rw [μ.isAlcove.rowLen_eq_zero (not_lt.1 hi), μ'.isAlcove.rowLen_eq_zero (not_lt.1 hi)]

/-- **Every label is the label of a diagram.** -/
theorem exists_alcLabel_eq (a : LevelLabel hN K) :
    ∃ (m : ℕ) (μ : Alc N (N + K) m), alcLabel hN μ = a := by
  obtain ⟨h0, hcol⟩ := a.diagram_admissible
  refine ⟨a.diagram.card, ⟨⟨a.diagram, rfl, by omega⟩, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
  · show a.diagram.rowLen 0 ≤ a.diagram.rowLen (N - 1) + (N + K - N)
    omega
  · show (a.diagram.rowLen i : ℤ) - a.diagram.rowLen ((i : ℕ) + 1) = a.weight.1 i
    rw [LevelLabel.diagram_rowLen, LevelLabel.diagram_rowLen, a.rowLength_eq_weight_add i]
    have := a.nonneg_and_sum_le.1 i
    push_cast
    omega

/-- There is one diagram without cells. -/
theorem subsingleton_alc_zero : Subsingleton (Alc N (N + K) 0) :=
  ⟨fun μ μ' => Alc.ext
    ((eq_bot_of_card_eq_zero μ.1.2.1).trans (eq_bot_of_card_eq_zero μ'.1.2.1).symm)⟩

/-- **The label of the root is the trivial one.** -/
theorem alcLabel_root (μ : Alc N (N + K) 0) : alcLabel hN μ = LabelSet.one := by
  refine Subtype.ext (funext fun i => ?_)
  have h : ∀ j, μ.1.1.rowLen j = 0 := fun j => by
    rw [eq_bot_of_card_eq_zero μ.1.2.1]
    by_contra h0
    exact notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0))
  show (μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen ((i : ℕ) + 1) = 0
  rw [h, h, sub_self]

/-- There is a diagram without cells. -/
theorem nonempty_alc_zero : Nonempty (Alc N (N + K) 0) :=
  ⟨⟨⟨⊥, rfl, (isAlcove_bot N K).1⟩, by
    simpa using (isAlcove_bot N K).2⟩⟩

/-- The rows of a diagram with one cell more: one of the first `N` is longer by one. -/
theorem exists_rowLen_eq_of_edge {μ : Alc N (N + K) m} {ν : Alc N (N + K) (m + 1)}
    (h : Alc.edge N (N + K) m μ ν) :
    ∃ k < N, ∀ i, ν.1.1.rowLen i = μ.1.1.rowLen i + if i = k then 1 else 0 := by
  classical
  have hsub : μ.1.1.cells ⊆ ν.1.1.cells := cells_subset_iff.2 h
  obtain ⟨x, hx⟩ : ∃ x, ν.1.1.cells \ μ.1.1.cells = {x} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hsub, show ν.1.1.cells.card = _ from ν.1.2.1,
      show μ.1.1.cells.card = _ from μ.1.2.1]
    omega)
  have hx' : x ∈ ν.1.1.cells ∧ x ∉ μ.1.1.cells := by
    rw [← Finset.mem_sdiff, hx]
    exact Finset.mem_singleton_self x
  have hins : ν.1.1.cells = insert x μ.1.1.cells := by
    rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset hsub]
  have hnot : x ∉ μ.1.1 := fun e => hx'.2 ((mem_cells _).2 e)
  refine ⟨x.1, ν.fst_lt ((mem_cells _).1 hx'.1), fun i => ?_⟩
  rw [rowLen_of_cells_eq_insert (isAddable_of_cells_eq_insert hnot hins) hins]
  split_ifs <;> rfl

/-- Along an edge the label moves by a weight of the vector representation. -/
theorem weight_eq_of_rowLen_eq {m' : ℕ} {μ : Alc N (N + K) m} {ν : Alc N (N + K) m'} {k : Fin N}
    (h : ∀ i, ν.1.1.rowLen i = μ.1.1.rowLen i + if i = (k : ℕ) then 1 else 0) (i : Fin (N - 1)) :
    (alcLabel hN ν).weight.1 i = (alcLabel hN μ).weight.1 i + boxShift N k i := by
  rw [alcLabel_weight, alcLabel_weight, h, h, boxShift]
  split_ifs <;> push_cast <;> ring

/-- **A label moved by a weight of the vector representation is one cell more.** -/
theorem exists_edge_of_weight {μ : Alc N (N + K) m} {c : LevelLabel hN K} {k : Fin N}
    (h : c.weight.1 = (alcLabel hN μ).weight.1 + boxShift N k) :
    ∃ ν : Alc N (N + K) (m + 1), Alc.edge N (N + K) m μ ν ∧ alcLabel hN ν = c := by
  classical
  let f : ℕ → ℕ := fun i => μ.1.1.rowLen i + if i = (k : ℕ) then 1 else 0
  have hstep : ∀ i, i + 1 < N → f (i + 1) ≤ f i := fun i hi => by
    have h1 := c.nonneg_and_sum_le.1 ⟨i, by omega⟩
    rw [congrFun h ⟨i, by omega⟩, Pi.add_apply, alcLabel_weight, boxShift] at h1
    simp only [f]
    simp only at h1
    split_ifs at h1 ⊢ <;> omega
  let g : ℕ → ℕ := fun i => if i < N then f i else 0
  have hg : ∀ i j, i ≤ j → g j ≤ g i := by
    refine fun i j hij => Nat.le_induction le_rfl (fun j _ ih => le_trans ?_ ih) j hij
    simp only [g]
    split_ifs with h1 h2
    · exact hstep j h1
    · omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hrow : ∀ i, (ofRowFun N g hg).rowLen i =
      μ.1.1.rowLen i + if i = (k : ℕ) then 1 else 0 := fun i => by
    rw [rowLen_ofRowFun]
    by_cases hi : i < N
    · simp only [g, if_pos hi, f]
    · rw [if_neg hi, μ.isAlcove.rowLen_eq_zero (not_lt.1 hi),
        if_neg (show i ≠ (k : ℕ) by have := k.2; omega)]
  have hcard : (ofRowFun N g hg).card = m + 1 := by
    rw [← sum_rowLen (colLen_ofRowFun_le N g hg), Finset.sum_congr rfl fun i _ => hrow i,
      Finset.sum_add_distrib, sum_rowLen μ.1.2.2, μ.1.2.1, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.2 k.2)]
  have halc : (ofRowFun N g hg).rowLen 0 ≤ (ofRowFun N g hg).rowLen (N - 1) + (N + K - N) := by
    have h1 := c.nonneg_and_sum_le.2
    rw [h] at h1
    simp only [Pi.add_apply, alcLabel_weight, boxShift] at h1
    rw [Fin.sum_univ_eq_sum_range fun i : ℕ =>
        (μ.1.1.rowLen i : ℤ) - μ.1.1.rowLen (i + 1) +
          ((if i = (k : ℕ) then (1 : ℤ) else 0) - if i + 1 = (k : ℕ) then 1 else 0),
      Finset.sum_add_distrib, sum_sub_succ_range fun i => (μ.1.1.rowLen i : ℤ),
      sum_sub_succ_range fun i => if i = (k : ℕ) then (1 : ℤ) else 0] at h1
    rw [hrow, hrow]
    split_ifs at h1 ⊢ <;> omega
  let ν : Alc N (N + K) (m + 1) := ⟨⟨_, hcard, colLen_ofRowFun_le N g hg⟩, halc⟩
  refine ⟨ν, le_of_forall_rowLen fun i => (Nat.le_add_right _ _).trans (hrow i).ge, ?_⟩
  exact Subtype.ext (funext fun i => (weight_eq_of_rowLen_eq hN hrow i).trans
    (congrFun h i).symm)

/-- **The edges**: the label moves by a weight of the vector representation. -/
theorem edge_iff_exists_boxShift {μ : Alc N (N + K) m} {ν : Alc N (N + K) (m + 1)} :
    Alc.edge N (N + K) m μ ν ↔
      ∃ k : Fin N, (alcLabel hN ν).weight.1 = (alcLabel hN μ).weight.1 + boxShift N k := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk, hrow⟩ := exists_rowLen_eq_of_edge h
    exact ⟨⟨k, hk⟩, funext fun i => weight_eq_of_rowLen_eq hN (k := ⟨k, hk⟩) hrow i⟩
  · obtain ⟨ν', hν', he⟩ := exists_edge_of_weight hN hk
    exact alcLabel_injective hN _ he ▸ hν'

end FarTopology.ConformalBlocks

end
