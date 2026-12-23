/-
Truncating the bridges that reach the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateTable

/-!
# Truncating the bridges in the boundary

An unmarked edge between glued regions may still be an edge in the boundary: somewhere round it
a region is not glued. These bridges are listed from a table and truncated, and the new seams at
their ends are marked.

## Main definitions

* `DartTable.boundaryBridgeList`, `DartTable.truncateBoundary`: the list of the bridges given by
  `PatternedComplex.openBridge` and the truncated table, with `DartTable.markSeams` for its seams.

## Main results

* `PatternedComplex.isTruncatable_openBridge`, `PatternedComplex.table_truncateBoundary`.
* `DartTable.polyTime_truncateBoundary`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity Complexity.PCode

namespace PatternedComplex

variable {C : PatternedComplex}

/-- The condition for truncation of a bridge. -/
theorem openBridge_iff {d : Fin C.size} :
    C.openBridge d = true ↔ C.kind d = .glued ∧ C.kind (C.flip d) = .glued ∧
      C.mark d = false ∧ ∃ e, circleSetoid C.flip C.glue d e ∧ C.kind e ≠ .glued := by
  simp [openBridge, and_assoc]

/-- In a complex with capped corners these bridges may be truncated. -/
theorem isTruncatable_openBridge (hC : C.IsVertexCapped) :
    C.IsTruncatable C.openBridge := by
  have key : ∀ d, C.openBridge d = true → C.openBridge (C.flip d) = true := by
    intro d hd
    rw [openBridge_iff] at hd ⊢
    obtain ⟨h₁, h₂, h₃, e, he, hk⟩ := hd
    exact ⟨h₂, by rw [C.flip_flip]; exact h₁, by rw [C.mark_flip]; exact h₃, e,
      Setoid.trans' _ (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))) he, hk⟩
  refine ⟨fun d => Bool.eq_iff_iff.2 ⟨fun h => by simpa [C.flip_flip] using key _ h, key d⟩,
    fun d hd => (openBridge_iff.1 hd).2.2.1, fun d hd => (openBridge_iff.1 hd).1,
    fun d hd h₃ => ?_⟩
  obtain ⟨h₁, h₂, -⟩ := openBridge_iff.1 hd
  have hrot : C.kind (C.rot d) = .glued := by
    rw [← C.next_flip d, next_apply, C.kind_next, h₂]
  rcases hC d with h | h | h
  · exact h h₁
  · exact h hrot
  · exact h h₃

end PatternedComplex

namespace DartTable

variable (t : DartTable)

/-- For each dart, whether it is an unmarked bridge that reaches the boundary. -/
def boundaryBridgeList : List Bool :=
  (List.range t.length).map fun d =>
    decide (t.kindAt d = 0) && (decide (t.kindAt (t.flipAt d) = 0) && (!t.markAt d &&
      !(List.range t.length).all fun e =>
        !decide (t.edgeLabels.getD e 0 = t.edgeLabels.getD d 0) || decide (t.kindAt e = 0)))

/-- The table in which, from a given dart on, the edges between two lakes are marked. -/
def markSeams (n : ℕ) : DartTable :=
  (List.range t.length).map fun d => (t.rotAt d, t.flipAt d, t.kindAt d, t.glueAt d,
    t.markAt d || (!decide (d < n) && (decide (t.kindAt d = 1) &&
      decide (t.kindAt (t.flipAt d) = 1))))

/-- The table with these bridges truncated and the new seams marked. -/
def truncateBoundary : DartTable := (t.truncate t.boundaryBridgeList).markSeams t.length

end DartTable

namespace PatternedComplex

variable {C : PatternedComplex}

/-- The list of bridges is that of the complex. -/
theorem boundaryBridgeList_table :
    C.table.boundaryBridgeList = List.ofFn C.openBridge := by
  classical
  refine List.ext_getElem (by simp [DartTable.boundaryBridgeList]) fun m h₁ h₂ => ?_
  have hm : m < C.size := by simpa using h₂
  obtain ⟨d, rfl⟩ : ∃ d : Fin C.size, m = d := ⟨⟨m, hm⟩, rfl⟩
  have hdec : ∀ x : RegionKind, decide (x.code = 0) = decide (x = .glued) := fun x => by
    cases x <;> decide
  simp only [DartTable.boundaryBridgeList, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, kindAt_table, flipAt_table, markAt_table, hdec, Fin.eta]
  rw [Bool.eq_iff_iff, openBridge_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
    List.all_eq_true, Bool.or_eq_true, List.mem_range, length_table, not_forall, not_or]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨e, he, h, hk⟩
    rw [show e = ((⟨e, he⟩ : Fin C.size) : ℕ) from rfl, kindAt_table] at hk
    refine ⟨⟨e, he⟩, (C.edgeLabels_table_eq_iff d _).1 ?_, fun h' => hk (by rw [h']; rfl)⟩
    simpa using Eq.symm (of_not_not h)
  · rintro ⟨e, he, hk⟩
    refine ⟨e, e.2, ?_, ?_⟩
    · simpa using ((C.edgeLabels_table_eq_iff d e).2 he).symm
    · rw [kindAt_table]
      exact fun h => hk (RegionKind.code_injective h)

/-- Marking the seams of the table of a truncation gives that of the seamed one. -/
theorem table_truncateSeamed {E : Fin C.size → Bool} (hE : C.IsTruncatable E) :
    (C.truncateSeamed hE).table = (C.truncate hE).table.markSeams C.size := by
  have key : ∀ d : Fin (C.truncate hE).size, (C.truncateSeamed hE).mark d =
      ((C.truncate hE).mark d || (!decide (d.1 < C.size) &&
        (decide ((C.truncate hE).kind d = .lake) &&
          decide ((C.truncate hE).kind ((C.truncate hE).flip d) = .lake)))) := fun d => by
    obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
    rw [truncateSeamed_mark, truncate_mark, truncate_flip, truncate_kind, truncate_kind]
    rcases u with x | e | e | e
    · simp [truncEquiv, truncSumEquiv, finSumFinEquiv, truncSeamMark, truncMark]
    · simp [truncSeamMark, truncMark, truncFlip, truncKind, hE.kind e.1 e.2]
    all_goals
      simp [truncEquiv, truncSumEquiv, finSumFinEquiv, finProdFinEquiv, truncSeamMark, truncMark,
        truncFlip, truncKind]
      rfl
  have hdec : ∀ x : RegionKind, decide (x.code = 1) = decide (x = .lake) := fun x => by
    cases x <;> decide
  have hsize : (C.truncateSeamed hE).size = (C.truncate hE).size := rfl
  refine List.ext_getElem (by simp [DartTable.markSeams, table, hsize]) fun m h₁ h₂ => ?_
  have hm : m < (C.truncate hE).size := by simpa [DartTable.markSeams] using h₂
  obtain ⟨d, rfl⟩ : ∃ d : Fin (C.truncate hE).size, (d : ℕ) = m := ⟨⟨m, hm⟩, rfl⟩
  simp only [DartTable.markSeams, List.getElem_map, List.getElem_range, rotAt_table, flipAt_table,
    kindAt_table, glueAt_table, markAt_table, hdec, ← key]
  simp [table]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The table of the truncation at the boundary bridges.** -/
theorem table_truncateBoundary (hE : C.IsTruncatable C.openBridge) :
    C.table.truncateBoundary = (C.truncateSeamed hE).table := by
  rw [DartTable.truncateBoundary, boundaryBridgeList_table, ← table_truncate hE, length_table,
    table_truncateSeamed]

end PatternedComplex

namespace DartTable

variable {γ : Type} [PCode γ] {t : γ → DartTable}

/-- The bridges are listed in polynomial time. -/
theorem polyTime_boundaryBridgeList (ht : PolyTime t) :
    PolyTime fun c => (t c).boundaryBridgeList := by
  have hlab : PolyTime fun c => (t c).edgeLabels := polyTime_edgeLabels ht
  have ht₁ : PolyTime fun p : γ × ℕ => t p.1 := ht.comp PolyTime.fst'
  have hd : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have hk : ∀ {f : γ × ℕ → ℕ}, PolyTime f →
      PolyTime fun p => decide ((t p.1).kindAt (f p) = 0) := fun hf =>
    (PolyTime.of_finite fun k : Fin 3 => decide (k = 0)).comp (polyTime_kindAt ht₁ hf)
  exact PolyTime.map
    (g := fun c d => decide ((t c).kindAt d = 0) && (decide ((t c).kindAt ((t c).flipAt d) = 0) &&
      (!(t c).markAt d && !(List.range (t c).length).all fun e =>
        !decide ((t c).edgeLabels.getD e 0 = (t c).edgeLabels.getD d 0) ||
          decide ((t c).kindAt e = 0))))
    ((hk hd).band ((hk (polyTime_flipAt ht₁ hd)).band ((polyTime_markAt ht₁ hd).bnot.band
      (PolyTime.all
        (p := fun (p : γ × ℕ) e =>
          !decide ((t p.1).edgeLabels.getD e 0 = (t p.1).edgeLabels.getD p.2 0) ||
            decide ((t p.1).kindAt e = 0))
        ((PolyTime.of_finite fun x : Bool × Bool => !x.1 || x.2).comp
          ((PolyTime.natEq
            (PolyTime.listGetD_nat (hlab.comp PolyTime.fst'.fst) PolyTime.snd' (polyTime_const 0))
            (PolyTime.listGetD_nat (hlab.comp PolyTime.fst'.fst) PolyTime.fst'.snd
              (polyTime_const 0))).prodMk
            ((PolyTime.of_finite fun k : Fin 3 => decide (k = 0)).comp
              (polyTime_kindAt (ht.comp PolyTime.fst'.fst) PolyTime.snd'))))
        (PolyTime.listRange ht₁.length)).bnot)))
    (PolyTime.listRange ht.length)

/-- The seams are marked in polynomial time. -/
theorem polyTime_markSeams {n : γ → ℕ} (ht : PolyTime t) (hn : PolyTime n) :
    PolyTime fun c => (t c).markSeams (n c) := by
  have ht' : PolyTime fun p : γ × ℕ => t p.1 := ht.comp PolyTime.fst'
  have hd : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have hk : ∀ {f : γ × ℕ → ℕ}, PolyTime f →
      PolyTime fun p => decide ((t p.1).kindAt (f p) = 1) := fun hf =>
    (PolyTime.of_finite fun k : Fin 3 => decide (k = 1)).comp (polyTime_kindAt ht' hf)
  exact PolyTime.map
    (g := fun c d => ((t c).rotAt d, (t c).flipAt d, (t c).kindAt d, (t c).glueAt d,
      (t c).markAt d || (!decide (d < n c) && (decide ((t c).kindAt d = 1) &&
        decide ((t c).kindAt ((t c).flipAt d) = 1)))))
    ((polyTime_rotAt ht' hd).prodMk ((polyTime_flipAt ht' hd).prodMk
      ((polyTime_kindAt ht' hd).prodMk ((polyTime_glueAt ht' hd).prodMk
        ((PolyTime.of_finite fun x : Bool × Bool => x.1 || x.2).comp
          ((polyTime_markAt ht' hd).prodMk ((PolyTime.natLT hd (hn.comp PolyTime.fst')).bnot.band
            ((hk hd).band (hk (polyTime_flipAt ht' hd))))))))))
    (PolyTime.listRange ht.length)

/-- **The truncation at the boundary bridges is computed in polynomial time.** -/
theorem polyTime_truncateBoundary (ht : PolyTime t) :
    PolyTime fun c => (t c).truncateBoundary :=
  polyTime_markSeams (polyTime_truncate ht (polyTime_boundaryBridgeList ht)) ht.natLength

end DartTable

end NormalSurfaces.Knottedness
