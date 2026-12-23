/-
Truncation of bridges on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Truncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Table
import Canon.Lemmas.NormalSurfaces.Knottedness.TableProgram
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.NatSub

/-!
# Truncating bridges of a table

A list of truth values, one for each dart, names the edges of a table to be truncated.  They must
be edges that may be truncated in a complex, so no two of them may have a common end.

## Main definitions

* `DartTable.truncate`: the table after the truncation.

## Main results

* `PatternedComplex.table_truncate`, `DartTable.polyTime_truncate`.
-/

namespace NormalSurfaces.Knottedness

open Equiv Complexity Complexity.PCode

namespace DartTable

variable (t : DartTable) (E : List Bool)

/-- The truncated darts of a table in their order. -/
def truncated : List ℕ := (List.range t.length).filter fun d => E.getD d false

/-- The number of the new dart of the given sort at a truncated dart. -/
def newNumber (j e : ℕ) : ℕ := t.length + (j + 3 * (t.truncated E).idxOf e)

/-- The row of an old dart. -/
def oldRow (d : ℕ) : ℕ × ℕ × Fin 3 × ℕ × Bool :=
  (bif E.getD d false then t.newNumber E 1 d
    else bif E.getD (t.rotAt (t.rotAt d)) false then t.newNumber E 2 (t.rotAt (t.rotAt d))
    else t.rotAt d,
    bif E.getD d false then t.newNumber E 0 d else t.flipAt d,
    t.kindAt d, t.glueAt d, t.markAt d)

/-- The rows of the three new darts at a truncated dart, by their places. -/
def newRow (j e m : ℕ) : ℕ × ℕ × Fin 3 × ℕ × Bool :=
  if j = 0 then
    (bif E.getD (t.rotAt (t.nextAt e)) false then t.newNumber E 2 (t.rotAt (t.nextAt e))
      else t.nextAt e, e, 1, m, false)
  else if j = 1 then (t.rotAt (t.rotAt e), t.newNumber E 2 e, 1, m, false)
  else (t.newNumber E 0 (t.flipAt e), t.newNumber E 1 e, t.kindAt (t.rotAt (t.rotAt e)), m, false)

/-- The table with the named edges truncated, when they satisfy
`PatternedComplex.IsTruncatable`: then no two of them have a common end, and this is the table of
the truncated complex by `PatternedComplex.table_truncate`.  For two edges with a common end the
rows are not those of a complex, see `exists_isComplex_truncate_eq_false`. -/
def truncate : DartTable :=
  (List.range (t.length + (t.truncated E).length * 3)).map fun m =>
    if m < t.length then t.oldRow E m
    else t.newRow E ((m - t.length) % 3) ((t.truncated E).getD ((m - t.length) / 3) 0) m

/-- **Two edges with a common end are not truncated**: of the three edges between two vertices two
are named, and the rows obtained are not those of a complex. -/
theorem exists_isComplex_truncate_eq_false :
    ∃ (t : DartTable) (E : List Bool), t.isComplex = true ∧ (t.truncate E).isComplex = false :=
  ⟨[(1, 3, 1, 0, false), (2, 4, 1, 1, false), (0, 5, 1, 2, false), (5, 0, 1, 3, false),
    (3, 1, 1, 4, false), (4, 2, 1, 5, false)], [true, true, false, true, true, false], by decide⟩

end DartTable

namespace PatternedComplex

variable {C : PatternedComplex} {E : Fin C.size → Bool}

/-- The truncated darts of the table. -/
theorem truncated_table :
    C.table.truncated (List.ofFn E) = (truncList E).map Fin.val := by
  rw [DartTable.truncated, length_table, ← List.map_coe_finRange_eq_range, List.filter_map]
  exact congrArg _ (List.filter_congr fun d _ => by simp [List.getD_eq_getElem?_getD])

/-- A new dart has the number that the table gives it. -/
theorem newNumber_table (j : Fin 3) (e : {d // E d = true}) :
    C.table.newNumber (List.ofFn E) j e.1 =
      C.size + (j.val + 3 * ((truncatedEquiv E).symm e : ℕ)) := by
  have hi : ((truncatedEquiv E).symm e : ℕ) = (truncList E).idxOf e.1 := rfl
  rw [DartTable.newNumber, truncated_table, length_table, hi]
  congr 3
  induction truncList E with
  | nil => rfl
  | cons x l ih => by_cases h : x = e.1 <;> simp [ih, h, Fin.val_inj]

/-- **The table of a truncation is the truncated table.** -/
theorem table_truncate (hE : C.IsTruncatable E) :
    (C.truncate hE).table = C.table.truncate (List.ofFn E) := by
  have hget : ∀ d : Fin C.size, (List.ofFn E).getD d false = E d := fun d => by
    simp [List.getD_eq_getElem?_getD]
  have hv : ∀ e : {d // E d = true}, ∀ u : C.TruncDart E, ∀ j : Fin 3,
      (truncSumEquiv E) u = .inr (e, j) →
        (truncEquiv E u : ℕ) = C.table.newNumber (List.ofFn E) j e.1 := fun e u j hu => by
    rw [newNumber_table]
    simp [truncEquiv, hu, finProdFinEquiv, finSumFinEquiv]
  have hold : ∀ d : Fin C.size, (truncEquiv E (.old d) : ℕ) = d := fun d => by
    simp [truncEquiv, truncSumEquiv, finSumFinEquiv]
  refine List.ext_getElem (by simp [DartTable.truncate, PatternedComplex.truncate,
    truncated_table]) fun m h₁ h₂ => ?_
  have hm : m < (C.truncate hE).size := by simpa [table] using h₁
  obtain ⟨u, hu⟩ := (truncEquiv E).surjective ⟨m, hm⟩
  have hum : (truncEquiv E u : ℕ) = m := by rw [hu]
  subst hum
  have hrow : (C.truncate hE).table[(truncEquiv E u : ℕ)] =
      ((truncEquiv E (truncNext hE (truncFlip u)) : ℕ), (truncEquiv E (truncFlip u) : ℕ),
        (truncKind u).code, (truncEquiv E (truncGlue u) : ℕ), truncMark u) := by
    simp only [table, List.getElem_ofFn]
    rw [← truncate_rot hE u, ← truncate_flip hE u, ← truncate_glue hE u, ← truncate_kind hE u,
      ← truncate_mark hE u]
    rfl
  rw [hrow]
  simp only [DartTable.truncate, List.getElem_map, List.getElem_range, length_table]
  have hnew : ∀ e : {d // E d = true}, ∀ u : C.TruncDart E, ∀ j : Fin 3,
      (truncSumEquiv E) u = .inr (e, j) → ¬ (truncEquiv E u : ℕ) < C.size ∧
        ((truncEquiv E u : ℕ) - C.size) % 3 = j ∧
        (C.table.truncated (List.ofFn E)).getD (((truncEquiv E u : ℕ) - C.size) / 3) 0 = e.1 :=
    fun e u j hu => by
      have hlt : ((truncatedEquiv E).symm e : ℕ) < (truncList E).length := Fin.isLt _
      have := j.isLt
      have hdiv : ((truncEquiv E u : ℕ) - C.size) / 3 = ((truncatedEquiv E).symm e : ℕ) := by
        rw [hv e u j hu, newNumber_table]; omega
      refine ⟨by rw [hv e u j hu, newNumber_table]; omega,
        by rw [hv e u j hu, newNumber_table]; omega, ?_⟩
      rw [hdiv, truncated_table, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
      exact congrArg Fin.val (congrArg Subtype.val ((truncatedEquiv E).apply_symm_apply e))
  rcases u with d | e | e | e
  · rw [if_pos (by rw [hold]; exact d.isLt), hold]
    simp only [DartTable.oldRow, rotAt_table, flipAt_table, kindAt_table, glueAt_table,
      markAt_table, hget]
    by_cases h : E d = true
    · simp [h, truncFlip, truncNext, truncKind, truncGlue, truncMark, hold,
        hv ⟨d, h⟩ (.side _) 0 rfl, hv ⟨d, h⟩ (.across _) 1 rfl]
    · rw [truncNext_truncFlip_old hE h]
      by_cases h₂ : E (C.rot (C.rot d)) = true
      · simp [h, h₂, truncFlip, truncKind, truncGlue, truncMark, hold,
          hv ⟨_, h₂⟩ (.back _) 2 rfl]
      · simp [h, h₂, truncFlip, truncKind, truncGlue, truncMark, hold]
  · obtain ⟨h₁, h₂, h₃⟩ := hnew e (.side e) 0 rfl
    rw [if_neg h₁, h₂, h₃]
    simp only [DartTable.newRow, Fin.val_zero, if_true, rotAt_table, nextAt_table, hget]
    by_cases h : E (C.rot (C.rot (C.flip e.1))) = true
    · simp [truncFlip, truncNext, h, truncKind, truncGlue, truncMark, hold,
        next_apply, hv ⟨_, h⟩ (.back _) 2 rfl, RegionKind.code]
    · simp [truncFlip, truncNext, h, truncKind, truncGlue, truncMark, hold, next_apply,
        RegionKind.code]
  · obtain ⟨h₁, h₂, h₃⟩ := hnew e (.across e) 1 rfl
    rw [if_neg h₁, h₂, h₃]
    simp [DartTable.newRow, truncFlip, truncNext, truncKind, truncGlue, truncMark, hold,
      hv e (.back e) 2 rfl, RegionKind.code]
  · obtain ⟨h₁, h₂, h₃⟩ := hnew e (.back e) 2 rfl
    rw [if_neg h₁, h₂, h₃]
    simp [DartTable.newRow, truncFlip, truncNext, truncKind, truncGlue, truncMark,
      hv e (.across e) 1 rfl, hv ⟨C.flip e.1, (hE.flip _).trans e.2⟩ (.side _) 0 rfl]

end PatternedComplex

namespace DartTable

variable {γ : Type} [PCode γ] {t : γ → DartTable} {E : γ → List Bool} {d : γ → ℕ}

/-- A truth value of a list is read in polynomial time. -/
theorem polyTime_getD_false (hE : PolyTime E) (hd : PolyTime d) :
    PolyTime fun c => (E c).getD (d c) false :=
  PolyTime.listGetD_nat hE hd (polyTime_const false)

/-- The truncated darts are listed in polynomial time. -/
theorem polyTime_truncated (ht : PolyTime t) (hE : PolyTime E) :
    PolyTime fun c => (t c).truncated (E c) :=
  PolyTime.filter (p := fun c d => (E c).getD d false)
    (polyTime_getD_false (hE.comp PolyTime.fst') PolyTime.snd') (PolyTime.listRange ht.length)

/-- The number of a new dart is computed in polynomial time. -/
theorem polyTime_newNumber {j : γ → ℕ} (ht : PolyTime t) (hE : PolyTime E) (hj : PolyTime j)
    (hd : PolyTime d) : PolyTime fun c => (t c).newNumber (E c) (j c) (d c) :=
  ht.natLength.add (hj.add ((polyTime_const 3).mul
    (polyTime_idxOf (PolyTime.natEq PolyTime.fst' PolyTime.snd') (polyTime_truncated ht hE) hd)))

/-- The row of an old dart is written in polynomial time. -/
theorem polyTime_oldRow (ht : PolyTime t) (hE : PolyTime E) (hd : PolyTime d) :
    PolyTime fun c => (t c).oldRow (E c) (d c) := by
  have hh := polyTime_rotAt ht (polyTime_rotAt ht hd)
  exact (PolyTime.bif (polyTime_getD_false hE hd)
      (polyTime_newNumber ht hE (polyTime_const 1) hd)
      (PolyTime.bif (polyTime_getD_false hE hh) (polyTime_newNumber ht hE (polyTime_const 2) hh)
        (polyTime_rotAt ht hd))).prodMk
    ((PolyTime.bif (polyTime_getD_false hE hd) (polyTime_newNumber ht hE (polyTime_const 0) hd)
      (polyTime_flipAt ht hd)).prodMk
    ((polyTime_kindAt ht hd).prodMk ((polyTime_glueAt ht hd).prodMk (polyTime_markAt ht hd))))

/-- The row of a new dart is written in polynomial time. -/
theorem polyTime_newRow {j m : γ → ℕ} (ht : PolyTime t) (hE : PolyTime E) (hj : PolyTime j)
    (hd : PolyTime d) (hm : PolyTime m) :
    PolyTime fun c => (t c).newRow (E c) (j c) (d c) (m c) := by
  have hn := polyTime_nextAt ht hd
  have hr := polyTime_rotAt ht hn
  exact PolyTime.ite (PolyTime.natEq hj (polyTime_const 0))
    ((PolyTime.bif (polyTime_getD_false hE hr) (polyTime_newNumber ht hE (polyTime_const 2) hr)
      hn).prodMk (hd.prodMk ((polyTime_const 1).prodMk (hm.prodMk (polyTime_const false)))))
    (PolyTime.ite (PolyTime.natEq hj (polyTime_const 1))
      ((polyTime_rotAt ht (polyTime_rotAt ht hd)).prodMk
        ((polyTime_newNumber ht hE (polyTime_const 2) hd).prodMk
          ((polyTime_const 1).prodMk (hm.prodMk (polyTime_const false)))))
      ((polyTime_newNumber ht hE (polyTime_const 0) (polyTime_flipAt ht hd)).prodMk
        ((polyTime_newNumber ht hE (polyTime_const 1) hd).prodMk
          ((polyTime_kindAt ht (polyTime_rotAt ht (polyTime_rotAt ht hd))).prodMk
            (hm.prodMk (polyTime_const false))))))

/-- **Truncation is computed in polynomial time.** -/
theorem polyTime_truncate (ht : PolyTime t) (hE : PolyTime E) :
    PolyTime fun c => (t c).truncate (E c) := by
  have ht' : PolyTime fun p : γ × ℕ => t p.1 := ht.comp PolyTime.fst'
  have hE' : PolyTime fun p : γ × ℕ => E p.1 := hE.comp PolyTime.fst'
  have hm : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have hj : PolyTime fun p : γ × ℕ => p.2 - (t p.1).length :=
    PolyTime.natSub hm ht'.natLength
  refine PolyTime.map
    (g := fun c m => if m < (t c).length then (t c).oldRow (E c) m
      else (t c).newRow (E c) ((m - (t c).length) % 3)
        (((t c).truncated (E c)).getD ((m - (t c).length) / 3) 0) m)
    (PolyTime.ite (PolyTime.natLT hm ht'.natLength) (polyTime_oldRow ht' hE' hm)
      (polyTime_newRow ht' hE' (hj.natMod (polyTime_const 3))
        (PolyTime.listGetD_nat (polyTime_truncated ht' hE') (hj.natDiv (polyTime_const 3))
          (polyTime_const 0)) hm))
    (PolyTime.listRange ((ht.length.append ((PolyTime.flatMap
      (g := fun (_ : γ) (_ : ℕ) => List.replicate 3 ()) (polyTime_const _)
      (polyTime_truncated ht hE)))).congr fun c => ?_))
  have h3 : ∀ l : List ℕ,
      l.flatMap (fun _ => List.replicate 3 ()) = List.replicate (l.length * 3) () := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, ih, List.replicate_append_replicate, List.length_cons]
      congr 1
      omega
  rw [h3, List.replicate_append_replicate]

end DartTable

end NormalSurfaces.Knottedness
