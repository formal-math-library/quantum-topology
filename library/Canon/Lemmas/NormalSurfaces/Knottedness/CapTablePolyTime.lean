/-
The test of caps runs in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapTable

/-!
# Caps in polynomial time

The labels of faces, vertices and flags are computed in polynomial time, and the test of a cap is
a bounded number of searches over the darts and the listed regions.

## Main results

* `DartTable.polyTime_isOuterChain`, `DartTable.polyTime_isCap`.
-/

namespace NormalSurfaces.Knottedness.DartTable

open Complexity Complexity.PCode

variable {γ : Type} [PCode γ] {t : γ → DartTable} {d a z : γ → ℕ} {out : γ → List ℕ}
  {lakes : γ → Fin 3}

/-- The dart before a dart along its rim is found in polynomial time. -/
theorem polyTime_prevAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).prevAt (d c) :=
  polyTime_flipAt ht (polyTime_rotAt ht (polyTime_rotAt ht hd))

/-- The first of the listed darts is found in polynomial time. -/
theorem polyTime_first (hout : PolyTime out) : PolyTime fun c => (out c).head?.getD 0 :=
  PolyTime.getD hout.head? (polyTime_const 0)

/-- The last of the listed darts is found in polynomial time. -/
theorem polyTime_last (hout : PolyTime out) : PolyTime fun c => (out c).getLast?.getD 0 :=
  (PolyTime.getD (PolyTime.reverse hout).head? (polyTime_const 0)).congr fun c => by
    rw [List.head?_reverse]

/-- Outer chains are recognised in polynomial time. -/
theorem polyTime_isOuterChain {closed : γ → Bool} (ht : PolyTime t) (hout : PolyTime out)
    (hclosed : PolyTime closed) : PolyTime fun c => (t c).isOuterChain (out c) (closed c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have ho : PolyTime fun x : γ × ℕ => x.2 := PolyTime.snd'
  have hn := polyTime_nextAt ht' ho
  have hnn := polyTime_nextAt ht' hn
  have hquads : PolyTime fun c => (out c).flatMap (t c).quadAt :=
    PolyTime.flatMap (g := fun c o => (t c).quadAt o)
      (ho.cons (hn.cons (hnn.cons ((polyTime_nextAt ht' hnn).cons (polyTime_const []))))) hout
  have ht'' : PolyTime fun x : γ × ℕ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hp : PolyTime fun x : γ × ℕ × ℕ => x.2.1 := PolyTime.snd'.fst
  have hq := polyTime_nextAt ht'' (d := fun x => x.2.2) PolyTime.snd'.snd
  have ha := polyTime_nextAt ht (polyTime_first hout)
  have hz := polyTime_nextAt ht (polyTime_nextAt ht (polyTime_nextAt ht (polyTime_last hout)))
  have h₁ : PolyTime fun c => !(out c).isEmpty := hout.isEmpty.bnot
  have h₂ : PolyTime fun c => decide (((out c).flatMap (t c).quadAt).dedup.length =
      ((out c).flatMap (t c).quadAt).length) :=
    PolyTime.natEq (polyTime_length_dedup hquads) hquads.natLength
  have h₃ : PolyTime fun c => (out c).all fun o => decide ((t c).kindAt o = 1) &&
      decide ((t c).nextAt ((t c).nextAt ((t c).nextAt ((t c).nextAt o))) = o) &&
        (t c).markAt o && (t c).markAt ((t c).nextAt ((t c).nextAt o)) :=
    PolyTime.all
      (p := fun c o => decide ((t c).kindAt o = 1) &&
        decide ((t c).nextAt ((t c).nextAt ((t c).nextAt ((t c).nextAt o))) = o) &&
          (t c).markAt o && (t c).markAt ((t c).nextAt ((t c).nextAt o)))
      ((((polyTime_decide_kindAt 1 ht' ho).band
        (PolyTime.natEq (polyTime_nextAt ht' (polyTime_nextAt ht' hnn)) ho)).band
        (polyTime_markAt ht' ho)).band (polyTime_markAt ht' hnn)) hout
  have hq' : PolyTime fun x : γ × ℕ × ℕ => !(t x.1).markAt ((t x.1).nextAt x.2.2) &&
      decide ((t x.1).mateAt ((t x.1).nextAt ((t x.1).nextAt ((t x.1).nextAt x.2.1))) =
        (t x.1).nextAt x.2.2) :=
    (polyTime_markAt ht'' hq).bnot.band (PolyTime.natEq (polyTime_mateAt ht''
      (polyTime_nextAt ht'' (polyTime_nextAt ht'' (polyTime_nextAt ht'' hp)))) hq)
  have h₄ := PolyTime.all (p := fun c (p : ℕ × ℕ) => !(t c).markAt ((t c).nextAt p.2) &&
      decide ((t c).mateAt ((t c).nextAt ((t c).nextAt ((t c).nextAt p.1))) = (t c).nextAt p.2))
    hq' (PolyTime.zip hout hout.tail)
  have h₅ := PolyTime.bif hclosed ((polyTime_markAt ht ha).bnot.band
    (PolyTime.natEq (polyTime_mateAt ht hz) ha))
    ((polyTime_markAt ht ha).band (polyTime_markAt ht hz))
  exact ((((h₁.band h₂).band h₃).band h₄).band h₅).congr fun c => by
    simp only [isOuterChain]

/-- An unmarked edge between lakes is recognised in polynomial time. -/
theorem polyTime_isSlitOpenAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).isSlitOpenAt (d c) :=
  ((polyTime_decide_kindAt 1 ht hd).band (polyTime_markAt ht hd).bnot).band
    (polyTime_decide_kindAt 1 ht (polyTime_mateAt ht hd))

/-- The key of a face is computed in polynomial time. -/
theorem polyTime_faceKeyAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).faceKeyAt (d c) := by
  have hslit : PolyTime fun p : DartTable × ℕ => p.1.slitMateAt p.2 :=
    PolyTime.bif (polyTime_isSlitOpenAt PolyTime.fst' PolyTime.snd')
      (polyTime_mateAt PolyTime.fst' PolyTime.snd') PolyTime.snd'
  have hlab : PolyTime fun c => (t c).faceLabels :=
    PolyTime.orbitLabels ((polyTime_valueList ht
      (polyTime_nextAt PolyTime.fst' PolyTime.snd')).cons
      ((polyTime_valueList ht hslit).cons (polyTime_const []))) ht.length
  exact PolyTime.bif (polyTime_decide_kindAt 1 ht hd)
    (((polyTime_const 2).mul (PolyTime.listGetD_nat hlab hd (polyTime_const 0))).add
      (polyTime_const 1)) ((polyTime_const 2).mul hd)

/-- The number of marks at a vertex is computed in polynomial time. -/
theorem polyTime_markDegreeAt (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).markDegreeAt (d c) := by
  have hstep : PolyTime fun p : DartTable × ℕ => p.1.vertexStepAt p.2 :=
    PolyTime.bif (polyTime_decide_kindAt 0 PolyTime.fst' PolyTime.snd')
      (polyTime_nextAt PolyTime.fst' (polyTime_glueAt PolyTime.fst' PolyTime.snd')) PolyTime.snd'
  have hlab : PolyTime fun c => (t c).vertexLabels :=
    PolyTime.orbitLabels ((polyTime_valueList ht
      (polyTime_rotAt PolyTime.fst' PolyTime.snd')).cons
      ((polyTime_valueList ht hstep).cons (polyTime_const []))) ht.length
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  exact (PolyTime.filter
    (p := fun c e => decide ((t c).kindAt e = 1) && (t c).markAt e &&
      decide ((t c).vertexLabels.getD (d c) 0 = (t c).vertexLabels.getD e 0))
    (((polyTime_decide_kindAt 1 ht' PolyTime.snd').band (polyTime_markAt ht' PolyTime.snd')).band
      (polyTime_decide_getD (hlab.comp PolyTime.fst') (hd.comp PolyTime.fst') PolyTime.snd'))
    (PolyTime.listRange ht.length)).natLength

/-- The changes of ends of flags are listed in polynomial time. -/
theorem polyTime_flagEndList (ht : PolyTime t) : PolyTime fun c => (t c).flagEndList :=
  have hr := PolyTime.listRange ht.length
  (PolyTime.map (g := fun c d => (t c).length + d)
    ((ht.natLength.comp PolyTime.fst').add PolyTime.snd') hr).append
    (PolyTime.map (g := fun _ d => d) PolyTime.snd' hr)

/-- The turns at corners of flags are listed in polynomial time. -/
theorem polyTime_flagCornerList (ht : PolyTime t) : PolyTime fun c => (t c).flagCornerList :=
  have hr := PolyTime.listRange ht.length
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  (PolyTime.map (g := fun c d => (t c).length + (t c).prevAt d)
    ((ht.natLength.comp PolyTime.fst').add (polyTime_prevAt ht' PolyTime.snd')) hr).append
    (PolyTime.map (g := fun c d => (t c).nextAt d) (polyTime_nextAt ht' PolyTime.snd') hr)

/-- The changes of lakes of flags are listed in polynomial time. -/
theorem polyTime_flagSlitList (ht : PolyTime t) : PolyTime fun c => (t c).flagSlitList :=
  have hr := PolyTime.listRange ht.length
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hn : PolyTime fun x : γ × ℕ => (t x.1).length := ht.natLength.comp PolyTime.fst'
  have ho := polyTime_isSlitOpenAt ht' PolyTime.snd'
  have hm := polyTime_mateAt ht' PolyTime.snd'
  (PolyTime.map
    (g := fun c d => bif (t c).isSlitOpenAt d then (t c).length + (t c).mateAt d else d)
    (PolyTime.bif ho (hn.add hm) PolyTime.snd') hr).append
    (PolyTime.map
      (g := fun c d => bif (t c).isSlitOpenAt d then (t c).mateAt d else (t c).length + d)
      (PolyTime.bif ho hm (hn.add PolyTime.snd')) hr)

/-- Circles on the flags of lakes are counted in polynomial time. -/
theorem polyTime_flagCount {f g : γ → List ℕ} (ht : PolyTime t) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun c => (t c).flagCount (f c) (g c) := by
  have hl : PolyTime fun c =>
      (List.range (t c).length).filter fun d => decide ((t c).kindAt d = 1) :=
    PolyTime.filter (p := fun c d => decide ((t c).kindAt d = 1))
      (polyTime_decide_kindAt 1 (ht.comp PolyTime.fst') PolyTime.snd')
      (PolyTime.listRange ht.length)
  have hflags : PolyTime fun c => (t c).lakeFlagList :=
    hl.append (PolyTime.map (g := fun c d => (t c).length + d)
      ((ht.natLength.comp PolyTime.fst').add PolyTime.snd') hl)
  have hn : PolyTime fun c => List.replicate ((t c).length + (t c).length) () :=
    (ht.length.append ht.length).congr fun c => List.replicate_append_replicate
  exact polyTime_length_dedup (PolyTime.map
    (g := fun c k =>
      (orbitLabels [f c, g c] ((t c).length + (t c).length)).getD k 0)
    (PolyTime.listGetD_nat ((PolyTime.orbitLabels (hf.cons (hg.cons (polyTime_const [])))
      hn).comp PolyTime.fst') PolyTime.snd' (polyTime_const 0)) hflags)

/-- The darts naming the faces of a plate are listed in polynomial time. -/
theorem polyTime_capFaceList (ht : PolyTime t) (ha : PolyTime a) (hz : PolyTime z)
    (hlakes : PolyTime lakes) : PolyTime fun c => (t c).capFaceList (a c) (z c) (lakes c) :=
  have hna := polyTime_nextAt ht ha
  have hs := polyTime_mateAt ht hna
  have hnil : PolyTime fun _ : γ => ([] : List ℕ) := polyTime_const []
  (ha.cons ((polyTime_mateAt ht ha).cons
    ((polyTime_mateAt ht (polyTime_nextAt ht hna)).cons hnil))).append
    (PolyTime.bif ((PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp hlakes) hnil
      (PolyTime.bif ((PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp hlakes)
        (hs.cons hnil) (hs.cons ((polyTime_mateAt ht
          (polyTime_nextAt ht (polyTime_nextAt ht (polyTime_nextAt ht hz)))).cons hnil))))

/-- The test of the ends runs in polynomial time. -/
theorem polyTime_hasCapEnds (ht : PolyTime t) (hout : PolyTime out) :
    PolyTime fun c => (t c).hasCapEnds (out c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have ha : PolyTime fun x : γ × ℕ => (out x.1).head?.getD 0 :=
    (polyTime_first hout).comp PolyTime.fst'
  have hkey := fun {f : γ × ℕ → ℕ} (hf : PolyTime f) =>
    polyTime_faceKeyAt ht' (polyTime_mateAt ht' hf)
  have hnn := fun {f : γ × ℕ → ℕ} (hf : PolyTime f) =>
    polyTime_nextAt ht' (polyTime_nextAt ht' hf)
  exact PolyTime.all
    (p := fun c o => decide ((t c).faceKeyAt ((t c).mateAt ((out c).head?.getD 0)) =
        (t c).faceKeyAt ((t c).mateAt o)) &&
      decide ((t c).faceKeyAt ((t c).mateAt ((t c).nextAt ((t c).nextAt ((out c).head?.getD 0)))) =
        (t c).faceKeyAt ((t c).mateAt ((t c).nextAt ((t c).nextAt o)))))
    ((PolyTime.natEq (hkey ha) (hkey PolyTime.snd')).band
      (PolyTime.natEq (hkey (hnn ha)) (hkey (hnn PolyTime.snd')))) hout

/-- The test of the faces runs in polynomial time. -/
theorem polyTime_hasCapFaces (ht : PolyTime t) (ha : PolyTime a) (hz : PolyTime z)
    (hlakes : PolyTime lakes) : PolyTime fun c => (t c).hasCapFaces (a c) (z c) (lakes c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have ht'' : PolyTime fun x : (γ × ℕ) × ℕ => t x.1.1 := ht'.comp PolyTime.fst'
  have hL := polyTime_capFaceList ht ha hz hlakes
  have hkeys := PolyTime.map (g := fun c x => (t c).faceKeyAt x)
    (polyTime_faceKeyAt ht' PolyTime.snd') hL
  have hna := polyTime_nextAt ht ha
  exact ((PolyTime.natEq (polyTime_length_dedup hkeys) hkeys.natLength).band (PolyTime.all
    (p := fun c d => !decide ((t c).kindAt d = 1) ||
      !((t c).capFaceList (a c) (z c) (lakes c)).all fun x =>
        !decide ((t c).faceKeyAt x = (t c).faceKeyAt d))
    (PolyTime.bor (polyTime_decide_kindAt 1 ht' PolyTime.snd').bnot (PolyTime.all
      (p := fun (x : γ × ℕ) e => !decide ((t x.1).faceKeyAt e = (t x.1).faceKeyAt x.2))
      (PolyTime.natEq (polyTime_faceKeyAt ht'' PolyTime.snd')
        (polyTime_faceKeyAt ht'' PolyTime.fst'.snd)).bnot (hL.comp PolyTime.fst')).bnot)
    (PolyTime.listRange ht.length))).band
    (PolyTime.bor ((PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp hlakes).bnot
      (PolyTime.natEq (polyTime_faceKeyAt ht (polyTime_mateAt ht hna))
        (polyTime_faceKeyAt ht (polyTime_mateAt ht
          (polyTime_nextAt ht (polyTime_nextAt ht (polyTime_nextAt ht hz)))))))

/-- The test that the ends are apart runs in polynomial time. -/
theorem polyTime_hasApartEnds (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun c => (t c).hasApartEnds (a c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have ha' : PolyTime fun x : γ × ℕ => a x.1 := ha.comp PolyTime.fst'
  exact PolyTime.all
    (p := fun c d => !(t c).markAt d ||
      !decide ((t c).faceKeyAt ((t c).mateAt (a c)) = (t c).faceKeyAt d) ||
      !decide ((t c).faceKeyAt ((t c).mateAt ((t c).nextAt ((t c).nextAt (a c)))) =
        (t c).faceKeyAt ((t c).mateAt d)))
    (PolyTime.bor (PolyTime.bor (polyTime_markAt ht' PolyTime.snd').bnot
      (PolyTime.natEq (polyTime_faceKeyAt ht' (polyTime_mateAt ht' ha'))
        (polyTime_faceKeyAt ht' PolyTime.snd')).bnot)
      (PolyTime.natEq (polyTime_faceKeyAt ht' (polyTime_mateAt ht'
        (polyTime_nextAt ht' (polyTime_nextAt ht' ha'))))
        (polyTime_faceKeyAt ht' (polyTime_mateAt ht' PolyTime.snd'))).bnot)
    (PolyTime.listRange ht.length)

/-- The test of the counts runs in polynomial time. -/
theorem polyTime_hasCapCounts (ht : PolyTime t) (hlakes : PolyTime lakes) :
    PolyTime fun c => (t c).hasCapCounts (lakes c) := by
  have hC := polyTime_flagCornerList ht
  have hE := polyTime_flagEndList ht
  have hS := polyTime_flagSlitList ht
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hd : PolyTime fun x : γ × ℕ => x.2 := PolyTime.snd'
  have hdeg := fun k : ℕ => PolyTime.natEq (polyTime_markDegreeAt ht' hd) (polyTime_const k)
  exact ((PolyTime.natEq ((polyTime_flagCount ht hC hS).add (polyTime_flagCount ht hE hC))
    ((polyTime_flagCount ht hE hS).add
      ((PolyTime.of_fin (![2, 4, 5] : Fin 3 → ℕ)).comp hlakes))).band
    (PolyTime.all
      (p := fun c d => !decide ((t c).kindAt d = 1) || (decide ((t c).markDegreeAt d = 0) ||
        decide ((t c).markDegreeAt d = 2) || decide ((t c).markDegreeAt d = 3)))
      (PolyTime.bor (polyTime_decide_kindAt 1 ht' hd).bnot
        (PolyTime.bor (PolyTime.bor (hdeg 0) (hdeg 2)) (hdeg 3)))
      (PolyTime.listRange ht.length))).band
    (PolyTime.natEq (PolyTime.filter
      (p := fun c d => decide ((t c).kindAt d = 1) && (t c).markAt d &&
        decide ((t c).markDegreeAt d = 3))
      (((polyTime_decide_kindAt 1 ht' hd).band (polyTime_markAt ht' hd)).band (hdeg 3))
      (PolyTime.listRange ht.length)).natLength
      ((PolyTime.of_fin (![0, 12, 18] : Fin 3 → ℕ)).comp hlakes))

/-- **The test of caps runs in polynomial time.** -/
theorem polyTime_isCap (ht : PolyTime t) (hout : PolyTime out) (hlakes : PolyTime lakes) :
    PolyTime fun c => (t c).isCap (out c) (lakes c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  exact (((((polyTime_isOuterChain ht hout
    ((PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp hlakes)).band
    (PolyTime.all
      (p := fun c d => !decide ((t c).kindAt d = 1) || decide ((t c).kindAt ((t c).mateAt d) = 1))
      (PolyTime.bor (polyTime_decide_kindAt 1 ht' PolyTime.snd').bnot
        (polyTime_decide_kindAt 1 ht' (polyTime_mateAt ht' PolyTime.snd')))
      (PolyTime.listRange ht.length))).band (polyTime_hasCapEnds ht hout)).band
    (polyTime_hasCapFaces ht (polyTime_first hout) (polyTime_last hout) hlakes)).band
    (polyTime_hasApartEnds ht (polyTime_first hout))).band (polyTime_hasCapCounts ht hlakes)

end NormalSurfaces.Knottedness.DartTable
