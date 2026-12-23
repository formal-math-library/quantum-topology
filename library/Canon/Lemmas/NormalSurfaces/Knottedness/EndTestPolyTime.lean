/-
The test at the end of a hierarchy runs in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTestTable
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedProgram
import Canon.Lemmas.NormalSurfaces.Knottedness.StageTable

/-!
# The final test in polynomial time

The labels of edges, turns, boundary components and parts are computed in polynomial time, and the
test is a bounded number of nested searches over the darts.

## Main results

* `DartTable.polyTime_mateAt`, `DartTable.polyTime_turnLabels`, `DartTable.polyTime_lineLabels`.
* `DartTable.polyTime_endTest`.
-/

namespace NormalSurfaces.Knottedness.DartTable

open Complexity Complexity.PCode

variable {γ : Type} [PCode γ] {t : γ → DartTable} {d e : γ → ℕ} {X : γ → List ℕ}

/-- The different numbers in a list are counted in polynomial time. -/
theorem polyTime_length_dedup {l : γ → List ℕ} (hl : PolyTime l) :
    PolyTime fun c => (l c).dedup.length :=
  (polyTime_dedup_of_eq (PolyTime.natEq PolyTime.fst' PolyTime.snd') hl).natLength

/-- Equality of two members of a list is tested in polynomial time. -/
theorem polyTime_decide_getD {l : γ → List ℕ} (hl : PolyTime l) (hd : PolyTime d)
    (he : PolyTime e) : PolyTime fun c => decide ((l c).getD (d c) 0 = (l c).getD (e c) 0) :=
  PolyTime.natEq (PolyTime.listGetD_nat hl hd (polyTime_const 0))
    (PolyTime.listGetD_nat hl he (polyTime_const 0))

/-- The other dart of an edge is found in polynomial time. -/
theorem polyTime_mateAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).mateAt (d c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hd' : PolyTime fun x : γ × ℕ => d x.1 := hd.comp PolyTime.fst'
  exact PolyTime.bif (polyTime_decide_kindAt 0 ht hd) hd
    (PolyTime.getD (PolyTime.head? (PolyTime.filter
      (p := fun c e => !decide ((t c).kindAt e = 0) && !decide (e = d c) &&
        decide ((t c).edgeLabels.getD e 0 = (t c).edgeLabels.getD (d c) 0))
      (((polyTime_decide_kindAt 0 ht' PolyTime.snd').bnot.band
        (PolyTime.natEq PolyTime.snd' hd').bnot).band
        (polyTime_decide_getD (polyTime_edgeLabels ht') PolyTime.snd' hd'))
      (PolyTime.listRange ht.length))) hd)

/-- The next corner round a vertex is found in polynomial time. -/
theorem polyTime_turnAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).turnAt (d c) :=
  polyTime_nextAt ht (polyTime_mateAt ht hd)

/-- The labels of turns are computed in polynomial time. -/
theorem polyTime_turnLabels (ht : PolyTime t) : PolyTime fun c => (t c).turnLabels :=
  PolyTime.orbitLabels ((polyTime_valueList ht
    (polyTime_turnAt PolyTime.fst' PolyTime.snd')).cons (polyTime_const [])) ht.length

/-- The labels of boundary components are computed in polynomial time. -/
theorem polyTime_boundaryLabels (ht : PolyTime t) : PolyTime fun c => (t c).boundaryLabels :=
  PolyTime.orbitLabels ((polyTime_valueList ht
    (polyTime_nextAt PolyTime.fst' PolyTime.snd')).cons ((polyTime_valueList ht
    (polyTime_mateAt PolyTime.fst' PolyTime.snd')).cons (polyTime_const []))) ht.length

/-- A marked dart of a lake is recognised in polynomial time. -/
theorem polyTime_isLineAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).isLineAt (d c) :=
  (polyTime_markAt ht hd).band (polyTime_decide_kindAt 1 ht hd)

/-- A cut edge is recognised in polynomial time. -/
theorem polyTime_isCutAt (ht : PolyTime t) (hX : PolyTime X) (hd : PolyTime d) :
    PolyTime fun c => (t c).isCutAt (X c) (d c) :=
  (PolyTime.all (p := fun c a => !(decide (d c = a) || decide (d c = (t c).mateAt a)))
    (PolyTime.bor (PolyTime.natEq (hd.comp PolyTime.fst') PolyTime.snd')
      (PolyTime.natEq (hd.comp PolyTime.fst')
        (polyTime_mateAt (ht.comp PolyTime.fst') PolyTime.snd'))).bnot hX).bnot

/-- The labels of parts are computed in polynomial time. -/
theorem polyTime_lineLabels (ht : PolyTime t) (hX : PolyTime X) :
    PolyTime fun c => (t c).lineLabels (X c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hcut : PolyTime fun x : γ × ℕ => (t x.1).cutMateAt (X x.1) x.2 :=
    PolyTime.bif ((polyTime_isLineAt ht' PolyTime.snd').band
      (polyTime_isCutAt ht' (hX.comp PolyTime.fst') PolyTime.snd').bnot)
      (polyTime_mateAt ht' PolyTime.snd') PolyTime.snd'
  exact PolyTime.orbitLabels ((polyTime_valueList ht
    (polyTime_turnAt PolyTime.fst' PolyTime.snd')).cons
    ((PolyTime.map (g := fun c d => (t c).cutMateAt (X c) d) hcut
      (PolyTime.listRange ht.length)).cons (polyTime_const []))) ht.length

/-- A branching dart is recognised in polynomial time. -/
theorem polyTime_isBranchAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).isBranchAt (d c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  exact PolyTime.natLE (polyTime_const 3) (PolyTime.filter
    (p := fun c e => (t c).isLineAt e &&
      decide ((t c).turnLabels.getD e 0 = (t c).turnLabels.getD (d c) 0))
    ((polyTime_isLineAt ht' PolyTime.snd').band (polyTime_decide_getD (polyTime_turnLabels ht')
      PolyTime.snd' (hd.comp PolyTime.fst'))) (PolyTime.listRange ht.length)).natLength

/-- Loose ends are found in polynomial time. -/
theorem polyTime_hasClosedMarks (ht : PolyTime t) : PolyTime fun c => (t c).hasClosedMarks := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have ht'' : PolyTime fun x : (γ × ℕ) × ℕ => t x.1.1 := ht'.comp PolyTime.fst'
  exact PolyTime.all (p := fun c d => !(t c).isLineAt d ||
      !(List.range (t c).length).all fun e => decide (e = d) || !(t c).isLineAt e ||
        !decide ((t c).turnLabels.getD e 0 = (t c).turnLabels.getD d 0))
    (PolyTime.bor (polyTime_isLineAt ht' PolyTime.snd').bnot (PolyTime.all
      (p := fun (x : γ × ℕ) e => decide (e = x.2) || !(t x.1).isLineAt e ||
        !decide ((t x.1).turnLabels.getD e 0 = (t x.1).turnLabels.getD x.2 0))
      (PolyTime.bor (PolyTime.bor (PolyTime.natEq PolyTime.snd' PolyTime.fst'.snd)
        (polyTime_isLineAt ht'' PolyTime.snd').bnot)
        (polyTime_decide_getD (polyTime_turnLabels ht'') PolyTime.snd'
          PolyTime.fst'.snd).bnot)
      (PolyTime.listRange ht'.length)).bnot)
    (PolyTime.listRange ht.length)

/-- A sphere is recognised in polynomial time. -/
theorem polyTime_isSphereAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).isSphereAt (d c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hl : PolyTime fun c => (List.range (t c).length).filter fun e =>
      decide ((t c).boundaryLabels.getD e 0 = (t c).boundaryLabels.getD (d c) 0) :=
    PolyTime.filter
      (p := fun c e =>
        decide ((t c).boundaryLabels.getD e 0 = (t c).boundaryLabels.getD (d c) 0))
      (polyTime_decide_getD (polyTime_boundaryLabels ht') PolyTime.snd' (hd.comp PolyTime.fst'))
      (PolyTime.listRange ht.length)
  exact PolyTime.natEq ((polyTime_const 2).mul
    ((polyTime_length_dedup (PolyTime.map (g := fun c e => (t c).turnLabels.getD e 0)
      (PolyTime.listGetD_nat (polyTime_turnLabels ht') PolyTime.snd' (polyTime_const 0)) hl)).add
    (polyTime_length_dedup (PolyTime.map (g := fun c e => (t c).regionLabels.getD e 0)
      (PolyTime.listGetD_nat (polyTime_regionLabels ht') PolyTime.snd' (polyTime_const 0)) hl))))
    ((polyTime_const 4).add hl.natLength)

/-- A pair of joined darts is recognised in polynomial time. -/
theorem polyTime_isJoinedAt (ht : PolyTime t) (hd : PolyTime d) (he : PolyTime e) :
    PolyTime fun c => (t c).isJoinedAt (d c) (e c) :=
  PolyTime.bor (PolyTime.bor (PolyTime.bor (polyTime_isLineAt ht hd).bnot
    (polyTime_isLineAt ht he).bnot) (polyTime_decide_getD (polyTime_boundaryLabels ht) hd he).bnot)
    (polyTime_decide_getD (polyTime_lineLabels ht (polyTime_const [])) hd he)

/-- A small part is recognised in polynomial time. -/
theorem polyTime_isSmallAt (ht : PolyTime t) (hX : PolyTime X) (hd : PolyTime d) :
    PolyTime fun c => (t c).isSmallAt (X c) (d c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have ht'' : PolyTime fun x : (γ × ℕ) × ℕ => t x.1.1 := ht'.comp PolyTime.fst'
  have hX' : PolyTime fun x : γ × ℕ => X x.1 := hX.comp PolyTime.fst'
  have hl : PolyTime fun c => (t c).partList (X c) (d c) :=
    PolyTime.filter (p := fun c e => (t c).isLineAt e &&
        decide (((t c).lineLabels (X c)).getD e 0 = ((t c).lineLabels (X c)).getD (d c) 0))
      ((polyTime_isLineAt ht' PolyTime.snd').band (polyTime_decide_getD
        (polyTime_lineLabels ht' hX') PolyTime.snd' (hd.comp PolyTime.fst')))
      (PolyTime.listRange ht.length)
  exact (PolyTime.natLT
    (PolyTime.filter (p := fun c e => !(t c).isCutAt (X c) e)
      (polyTime_isCutAt ht' hX' PolyTime.snd').bnot hl).natLength
    ((polyTime_const 2).mul (polyTime_length_dedup
      (PolyTime.map (g := fun c e => (t c).turnLabels.getD e 0)
        (PolyTime.listGetD_nat (polyTime_turnLabels ht') PolyTime.snd' (polyTime_const 0))
        hl)))).band
    (PolyTime.all (p := fun c e => ((t c).partList (X c) (d c)).all fun f =>
        !(t c).isBranchAt e || !(t c).isBranchAt f ||
          decide ((t c).turnLabels.getD e 0 = (t c).turnLabels.getD f 0))
      (PolyTime.all
        (p := fun (x : γ × ℕ) f => !(t x.1).isBranchAt x.2 || !(t x.1).isBranchAt f ||
          decide ((t x.1).turnLabels.getD x.2 0 = (t x.1).turnLabels.getD f 0))
        (PolyTime.bor (PolyTime.bor (polyTime_isBranchAt ht'' PolyTime.fst'.snd).bnot
          (polyTime_isBranchAt ht'' PolyTime.snd').bnot)
          (polyTime_decide_getD (polyTime_turnLabels ht'') PolyTime.fst'.snd PolyTime.snd'))
        (hl.comp PolyTime.fst')) hl)

/-- A parallel edge is recognised in polynomial time. -/
theorem polyTime_isParallelAt (ht : PolyTime t) (hX : PolyTime X) (hd : PolyTime d)
    (he : PolyTime e) : PolyTime fun c => (t c).isParallelAt (X c) (d c) (e c) :=
  have hl := polyTime_lineLabels ht hX
  have hdm := polyTime_mateAt ht hd
  have hem := polyTime_mateAt ht he
  PolyTime.bor ((polyTime_decide_getD hl he hd).band (polyTime_decide_getD hl hem hdm))
    ((polyTime_decide_getD hl he hdm).band (polyTime_decide_getD hl hem hd))

/-- A good cut is recognised in polynomial time. -/
theorem polyTime_isGoodCut {a b f : γ → ℕ} (ht : PolyTime t) (ha : PolyTime a) (hb : PolyTime b)
    (hf : PolyTime f) : PolyTime fun c => (t c).isGoodCut (a c) (b c) (f c) :=
  have hX : PolyTime fun c => [a c, b c, f c] :=
    ha.cons (hb.cons (hf.cons (polyTime_const [])))
  have hm := polyTime_mateAt ht ha
  PolyTime.bor (PolyTime.bor (PolyTime.bor (PolyTime.bor (PolyTime.bor (PolyTime.bor (PolyTime.bor
    (polyTime_isLineAt ht ha).bnot (polyTime_isLineAt ht hb).bnot)
    (polyTime_isLineAt ht hf).bnot) (polyTime_decide_getD (polyTime_lineLabels ht hX) ha hm))
    (polyTime_isParallelAt ht hX ha hb).bnot) (polyTime_isParallelAt ht hX ha hf).bnot)
    (polyTime_isSmallAt ht hX ha)) (polyTime_isSmallAt ht hX hm)

/-- **The final test runs in polynomial time.** -/
theorem polyTime_endTest : PolyTime endTest := by
  have h₁ : PolyTime fun x : DartTable × ℕ => x.1 := PolyTime.fst'
  have h₂ : PolyTime fun x : (DartTable × ℕ) × ℕ => x.1.1 := h₁.comp PolyTime.fst'
  have h₃ : PolyTime fun x : ((DartTable × ℕ) × ℕ) × ℕ => x.1.1.1 := h₂.comp PolyTime.fst'
  have hr := PolyTime.listRange (γ := DartTable) polyTime_id.length
  refine (((polyTime_hasClosedMarks polyTime_id).band ?_).band ?_).band ?_
  · exact PolyTime.all (p := fun (t : DartTable) d => !decide (t.kindAt d = 1) || t.isSphereAt d)
      (PolyTime.bor (polyTime_decide_kindAt 1 h₁ PolyTime.snd').bnot
        (polyTime_isSphereAt h₁ PolyTime.snd')) hr
  · exact PolyTime.all
      (p := fun (t : DartTable) d => (List.range t.length).all fun e => t.isJoinedAt d e)
      (PolyTime.all (p := fun (x : DartTable × ℕ) e => x.1.isJoinedAt x.2 e)
        (polyTime_isJoinedAt h₂ PolyTime.fst'.snd PolyTime.snd')
        (PolyTime.listRange h₁.length)) hr
  · exact PolyTime.all (p := fun (t : DartTable) a => (List.range t.length).all fun b =>
        (List.range t.length).all fun c => t.isGoodCut a b c)
      (PolyTime.all (p := fun (x : DartTable × ℕ) b =>
          (List.range x.1.length).all fun c => x.1.isGoodCut x.2 b c)
        (PolyTime.all (p := fun (x : (DartTable × ℕ) × ℕ) c => x.1.1.isGoodCut x.1.2 x.2 c)
          (polyTime_isGoodCut h₃ PolyTime.fst'.fst.snd PolyTime.fst'.snd PolyTime.snd')
          (PolyTime.listRange h₂.length))
        (PolyTime.listRange h₁.length)) hr

end NormalSurfaces.Knottedness.DartTable
