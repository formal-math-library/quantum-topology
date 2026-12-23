/-
Reading surfaces from vectors in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierVector
import Canon.Lemmas.NormalSurfaces.OrbitCount.StepPolyTime

/-!
# The decoder of carrier vectors is polynomial time

The numbers of carrier points are read cut off at the length of the vector, so all loops are
bounded in unary by the table and the vector; only the numbers of copies are large, and they are
just compared, added and listed.

## Main results

* `Knottedness.CarrierVector.polyTime_decode`.
* `Knottedness.CarrierVector.polyTime_entryPlace`: where further data begin.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.CarrierVector

open Complexity Complexity.PCode OrbitCount

variable {γ : Type} [PCode γ] {t : γ → DartTable} {v : γ → List ℕ} {d i b : γ → ℕ} {p q : γ → ℕ × ℕ}

/-- The number of points on a dart is read in polynomial time. -/
theorem polyTime_count (hv : PolyTime v) (hd : PolyTime d) :
    PolyTime fun c => count (v c) (d c) :=
  PolyTime.natMin (PolyTime.listGetD_nat hv hd (polyTime_const 0)) hv.natLength

/-- The number of points on a dart is read in unary in polynomial time. -/
theorem polyTime_replicate_count (hv : PolyTime v) (hd : PolyTime d) :
    PolyTime fun c => List.replicate (count (v c) (d c)) () :=
  (PolyTime.listGetD_nat hv hd (polyTime_const 0)).unaryMin hv.length

/-- The place of the entries of a point is found in polynomial time. -/
theorem polyTime_entryPlace (ht : PolyTime t) (hv : PolyTime v) (hd : PolyTime d)
    (hi : PolyTime i) : PolyTime fun c => entryPlace (t c) (v c) (d c) (i c) := by
  have hoff : PolyTime fun c => offset (t c) (v c) (d c) :=
    polyTime_listSum (PolyTime.map (g := fun c e => count (v c) e)
      (polyTime_count (hv.comp PolyTime.fst') PolyTime.snd')
      (PolyTime.listRange (hd.unaryMin ht.length)))
  exact ht.natLength.add ((polyTime_const 3).mul (hoff.add hi))

/-- The other end of an arc is read in polynomial time. -/
theorem polyTime_arcEnd (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) :
    PolyTime fun c => arcEnd (t c) (v c) (p c) := by
  have he := polyTime_entryPlace ht hv hp.fst hp.snd
  exact (PolyTime.listGetD_nat hv he (polyTime_const 0)).prodMk
    (PolyTime.listGetD_nat hv (he.add (polyTime_const 1)) (polyTime_const 0))

/-- The number of copies of a point is read in polynomial time. -/
theorem polyTime_weightAt (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) :
    PolyTime fun c => weightAt (t c) (v c) (p c) :=
  (polyTime_const 2).mul (PolyTime.listGetD_nat hv
    ((polyTime_entryPlace ht hv hp.fst hp.snd).add (polyTime_const 2)) (polyTime_const 0))

/-- The points are listed in polynomial time. -/
theorem polyTime_points (ht : PolyTime t) (hv : PolyTime v) :
    PolyTime fun c => points (t c) (v c) :=
  PolyTime.flatMap (g := fun c d => (List.range (count (v c) d)).map (Prod.mk d))
    (PolyTime.map (g := fun (x : γ × ℕ) i => (x.2, i))
      ((PolyTime.snd'.comp PolyTime.fst').prodMk PolyTime.snd')
      (PolyTime.listRange (polyTime_replicate_count (hv.comp PolyTime.fst') PolyTime.snd')))
    (PolyTime.listRange ht.length)

/-- An entry of a row of a table is no longer than the table. -/
theorem size_rotAt_le (t : DartTable) (d : ℕ) : size (t.rotAt d) ≤ size t := by
  rw [DartTable.rotAt, DartTable.row]
  rcases lt_or_ge d t.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact (Nat.le_add_right _ _).trans
      ((size_prod _).ge.trans (size_le_of_mem (List.getElem_mem h)))
  · rw [List.getD_eq_default _ _ h]
    simp [size_nat]

/-- The position of a point along a rim is found in polynomial time. -/
theorem polyTime_rimPosition (ht : PolyTime t) (hv : PolyTime v) (hb : PolyTime b)
    (hp : PolyTime p) : PolyTime fun c => rimPosition (t c) (v c) (b c) (p c) := by
  have hit : PolyTime fun c => (rimStep (t c) (v c) (p c).1)^[(t c).length] (b c, 0) := by
    have hs : PolyTime fun x : γ × ℕ × ℕ => x.2.1 := PolyTime.snd'.fst
    have hstep : PolyTime fun x : γ × ℕ × ℕ => rimStep (t x.1) (v x.1) (p x.1).1 x.2 :=
      PolyTime.ite (PolyTime.natEq hs (hp.fst.comp PolyTime.fst')) PolyTime.snd'
        ((DartTable.polyTime_nextAt (ht.comp PolyTime.fst') hs).prodMk
          (PolyTime.snd'.snd.add
            ((polyTime_count (hv.comp PolyTime.fst') hs).add (polyTime_const 1))))
    obtain ⟨qt, hqt⟩ := ht.size_le
    obtain ⟨qv, hqv⟩ := hv.size_le
    obtain ⟨qb, hqb⟩ := hb.size_le
    refine polyTime_iterate_of_invariant (f := fun c => rimStep (t c) (v c) (p c).1)
      (init := fun c => (b c, 0)) (n := fun c => (t c).length) hstep
      (hb.prodMk (polyTime_const 0)) ht.length
      (fun c k s => (size s.1 ≤ size (t c) + size (b c)) ∧ s.2 ≤ k * ((v c).length + 1))
      (qt + qb + qt * (qv + 1)) (fun c => ⟨Nat.le_add_left _ _, by simp⟩)
      (fun c k s _ hk => ?_) fun c k s hk hI => ?_
    · unfold rimStep
      split_ifs
      · exact ⟨hk.1, hk.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩
      · refine ⟨(size_rotAt_le (t c) _).trans (Nat.le_add_right _ _), ?_⟩
        have : count (v c) s.1 ≤ (v c).length := min_le_right _ _
        rw [Nat.succ_mul]
        omega
    · have h₁ : Nat.size s.2 ≤ s.2 := Nat.size_le.2 Nat.lt_two_pow_self
      have h₂ := Nat.mul_le_mul (hk.trans ((length_le_size (t c)).trans (hqt c)))
        (Nat.add_le_add_right ((length_le_size (v c)).trans (hqv c)) 1)
      have h₃ := hI.2.trans (le_rfl : k * ((v c).length + 1) ≤ _)
      have h₄ := hI.1
      have h₅ := hqt c
      have h₆ := hqb c
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, size_prod,
        size_nat] at h₂ h₄ ⊢
      rw [size_nat] at h₆
      omega
  exact hit.snd.add (hp.snd.add (polyTime_const 1))

/-- Two pairs of numbers are compared in polynomial time. -/
theorem polyTime_decide_pair_eq (hp : PolyTime p) (hq : PolyTime q) :
    PolyTime fun c => decide (p c = q c) :=
  ((PolyTime.natEq hp.fst hq.fst).band (PolyTime.natEq hp.snd hq.snd)).congr fun c => by
    simp [Prod.ext_iff]

/-- The laws at darts are checked in polynomial time. -/
theorem polyTime_isDartAt (ht : PolyTime t) (hv : PolyTime v) (hd : PolyTime d) :
    PolyTime fun c => isDartAt (t c) (v c) (d c) :=
  (PolyTime.natEq (polyTime_count hv (DartTable.polyTime_flipAt ht hd))
    (polyTime_count hv hd)).band (PolyTime.bor (DartTable.polyTime_decide_kindAt 2 ht hd).bnot
      (PolyTime.natEq (polyTime_count hv hd) (polyTime_const 0)))

/-- The arcs are checked in polynomial time. -/
theorem polyTime_isArcAt (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) :
    PolyTime fun c => isArcAt (t c) (v c) (p c) := by
  have he := polyTime_arcEnd ht hv hp
  have hl := DartTable.polyTime_regionLabels ht
  exact ((((PolyTime.natLT he.fst ht.natLength).band
    (PolyTime.natLT he.snd (polyTime_count hv he.fst))).band
      (polyTime_decide_pair_eq (polyTime_arcEnd ht hv he) hp)).band
      (PolyTime.natEq he.fst hp.fst).bnot).band
      (PolyTime.natEq (PolyTime.listGetD_nat hl hp.fst (polyTime_const 0))
        (PolyTime.listGetD_nat hl he.fst (polyTime_const 0)))

/-- The numbers of copies are checked in polynomial time. -/
theorem polyTime_isWeightAtPoint (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) :
    PolyTime fun c => isWeightAtPoint (t c) (v c) (p c) := by
  have hw := polyTime_weightAt ht hv hp
  exact (PolyTime.natEq (polyTime_weightAt ht hv (polyTime_arcEnd ht hv hp)) hw).band
    (PolyTime.natEq (polyTime_weightAt ht hv ((DartTable.polyTime_flipAt ht hp.fst).prodMk
      (((polyTime_count hv hp.fst).natSub (polyTime_const 1)).natSub hp.snd))) hw)

/-- The cyclic order of positions is tested in polynomial time. -/
theorem polyTime_isBetween {a e f : γ → ℕ} (ha : PolyTime a) (he : PolyTime e) (hf : PolyTime f) :
    PolyTime fun c => isBetween (a c) (e c) (f c) :=
  PolyTime.bor ((PolyTime.natLT ha hf).band (PolyTime.natLT hf he))
    ((PolyTime.natLT he ha).band (PolyTime.bor (PolyTime.natLT ha hf) (PolyTime.natLT hf he)))

/-- Disjointness of two arcs is tested in polynomial time. -/
theorem polyTime_isDisjointAt (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p)
    (hq : PolyTime q) : PolyTime fun c => isDisjointAt (t c) (v c) (p c) (q c) := by
  have hl := DartTable.polyTime_regionLabels ht
  have hpos := fun {r : γ → ℕ × ℕ} (hr : PolyTime r) => polyTime_rimPosition ht hv hp.fst hr
  have h₁ := hpos hp
  have h₂ := hpos (polyTime_arcEnd ht hv hp)
  exact PolyTime.bor (PolyTime.bor
    (PolyTime.natEq (PolyTime.listGetD_nat hl hp.fst (polyTime_const 0))
      (PolyTime.listGetD_nat hl hq.fst (polyTime_const 0))).bnot
    (polyTime_isBetween h₁ h₂ (hpos hq)).bnot)
    (polyTime_isBetween h₁ h₂ (hpos (polyTime_arcEnd ht hv hq)))

/-- The weight between two darts is computed in polynomial time. -/
theorem polyTime_pairWeightAt {e : γ → ℕ} (ht : PolyTime t) (hv : PolyTime v) (hd : PolyTime d)
    (he : PolyTime e) : PolyTime fun c => pairWeightAt (t c) (v c) (d c) (e c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hv' : PolyTime fun x : γ × ℕ => v x.1 := hv.comp PolyTime.fst'
  have hp' : PolyTime fun x : γ × ℕ => (d x.1, x.2) :=
    (hd.comp PolyTime.fst').prodMk PolyTime.snd'
  exact polyTime_listSum (PolyTime.map
    (g := fun c i => if (arcEnd (t c) (v c) (d c, i)).1 = e c then
      weightAt (t c) (v c) (d c, i) else 0)
    (PolyTime.ite (PolyTime.natEq (polyTime_arcEnd ht' hv' hp').fst (he.comp PolyTime.fst'))
      (polyTime_weightAt ht' hv' hp') (polyTime_const 0))
    (PolyTime.listRange (polyTime_replicate_count hv hd)))

/-- The matching equations are checked in polynomial time. -/
theorem polyTime_isMatchedAt (ht : PolyTime t) (hv : PolyTime v) (hd : PolyTime d) :
    PolyTime fun c => isMatchedAt (t c) (v c) (d c) := by
  have ht' : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hd' : PolyTime fun x : γ × ℕ => d x.1 := hd.comp PolyTime.fst'
  exact PolyTime.bor (DartTable.polyTime_decide_kindAt 0 ht hd).bnot
    (PolyTime.all (p := fun c e => decide (pairWeightAt (t c) (v c) (d c) e =
        pairWeightAt (t c) (v c) ((t c).glueAt (d c)) ((t c).glueAt e)))
      (PolyTime.natEq (polyTime_pairWeightAt ht' (hv.comp PolyTime.fst') hd' PolyTime.snd')
        (polyTime_pairWeightAt ht' (hv.comp PolyTime.fst') (DartTable.polyTime_glueAt ht' hd')
          (DartTable.polyTime_glueAt ht' PolyTime.snd')))
      (PolyTime.listRange ht.length))

/-- The number of a point is found in polynomial time. -/
theorem polyTime_pointIndex (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) :
    PolyTime fun c => pointIndex (t c) (v c) (p c) :=
  (polyTime_listSum (PolyTime.map (g := fun c e => count (v c) e)
    (polyTime_count (hv.comp PolyTime.fst') PolyTime.snd')
    (PolyTime.listRange (hp.fst.unaryMin ht.length)))).add hp.snd

/-- The curves of the carrier are labelled in polynomial time. -/
theorem polyTime_curveLabels (ht : PolyTime t) (hv : PolyTime v) :
    PolyTime fun c => curveLabels (t c) (v c) := by
  have ht' : PolyTime fun x : γ × ℕ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hv' : PolyTime fun x : γ × ℕ × ℕ => v x.1 := hv.comp PolyTime.fst'
  have hp : PolyTime fun x : γ × ℕ × ℕ => x.2 := PolyTime.snd'
  have hpts := polyTime_points ht hv
  have harc : PolyTime fun x : γ × ℕ × ℕ =>
      pointIndex (t x.1) (v x.1) (arcEnd (t x.1) (v x.1) x.2) :=
    polyTime_pointIndex (p := fun x : γ × ℕ × ℕ => arcEnd (t x.1) (v x.1) x.2) ht' hv'
      (polyTime_arcEnd (p := fun x : γ × ℕ × ℕ => x.2) ht' hv' hp)
  have hi : PolyTime fun x : γ × ℕ × ℕ => count (v x.1) x.2.1 - 1 - x.2.2 :=
    ((polyTime_count (d := fun x : γ × ℕ × ℕ => x.2.1) hv' hp.fst).natSub
      (polyTime_const 1)).natSub hp.snd
  have hd : PolyTime fun x : γ × ℕ × ℕ => (t x.1).flipAt x.2.1 :=
    DartTable.polyTime_flipAt ht' hp.fst
  have hflip : PolyTime fun x : γ × ℕ × ℕ =>
      pointIndex (t x.1) (v x.1) ((t x.1).flipAt x.2.1, count (v x.1) x.2.1 - 1 - x.2.2) :=
    polyTime_pointIndex (p := fun x : γ × ℕ × ℕ =>
      ((t x.1).flipAt x.2.1, count (v x.1) x.2.1 - 1 - x.2.2)) ht' hv' (hd.prodMk hi)
  have harcs : PolyTime fun c =>
      (points (t c) (v c)).map fun a => pointIndex (t c) (v c) (arcEnd (t c) (v c) a) :=
    PolyTime.map (γ := γ) (α := ℕ × ℕ) (β := ℕ)
      (g := fun c a => pointIndex (t c) (v c) (arcEnd (t c) (v c) a))
      (l := fun c => points (t c) (v c)) harc hpts
  have hflips : PolyTime fun c => (points (t c) (v c)).map fun a =>
      pointIndex (t c) (v c) ((t c).flipAt a.1, count (v c) a.1 - 1 - a.2) :=
    PolyTime.map (γ := γ) (α := ℕ × ℕ) (β := ℕ)
      (g := fun c a => pointIndex (t c) (v c) ((t c).flipAt a.1, count (v c) a.1 - 1 - a.2))
      (l := fun c => points (t c) (v c)) hflip hpts
  have hnil : PolyTime fun _ : γ => ([] : List (List ℕ)) := polyTime_const _
  exact (PolyTime.orbitLabels (harcs.cons (hflips.cons hnil)) hpts.length).congr fun _ => rfl

/-- Whether two points are on one curve and dart is tested in polynomial time. -/
theorem polyTime_isOnceAt (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) (hq : PolyTime q) :
    PolyTime fun c => isOnceAt (t c) (v c) (p c) (q c) := by
  have hl := polyTime_curveLabels ht hv
  exact PolyTime.bor
    (PolyTime.bor (PolyTime.natEq hp.fst hq.fst).bnot (PolyTime.natEq hp.snd hq.snd))
    (PolyTime.natEq (PolyTime.listGetD_nat hl (polyTime_pointIndex ht hv hp) (polyTime_const 0))
      (PolyTime.listGetD_nat hl (polyTime_pointIndex ht hv hq) (polyTime_const 0))).bnot

/-- The copies before a point are counted in polynomial time. -/
theorem polyTime_startAt (ht : PolyTime t) (hv : PolyTime v) (hp : PolyTime p) :
    PolyTime fun c => startAt (t c) (v c) (p c) :=
  polyTime_listSum (PolyTime.map (g := fun c j => weightAt (t c) (v c) ((p c).1, j))
    (polyTime_weightAt (ht.comp PolyTime.fst') (hv.comp PolyTime.fst')
      ((hp.fst.comp PolyTime.fst').prodMk PolyTime.snd'))
    (PolyTime.listRange (hp.snd.unaryMin hv.length)))

/-- **The decoder runs in polynomial time.** -/
theorem polyTime_decode (ht : PolyTime t) (hv : PolyTime v) :
    PolyTime fun c => decode (t c) (v c) := by
  have ht' : PolyTime fun x : γ × ℕ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hv' : PolyTime fun x : γ × ℕ × ℕ => v x.1 := hv.comp PolyTime.fst'
  have hp : PolyTime fun x : γ × ℕ × ℕ => x.2 := PolyTime.snd'
  have ht₁ : PolyTime fun x : γ × ℕ => t x.1 := ht.comp PolyTime.fst'
  have hv₁ : PolyTime fun x : γ × ℕ => v x.1 := hv.comp PolyTime.fst'
  have hrange := PolyTime.listRange ht.length
  have hpts := polyTime_points ht hv
  have hvalid : PolyTime fun c => isValid (t c) (v c) :=
    ((((PolyTime.all (p := fun c e => isDartAt (t c) (v c) e)
        (polyTime_isDartAt ht₁ hv₁ PolyTime.snd') hrange).band
      (PolyTime.all (p := fun c a => isArcAt (t c) (v c) a && isWeightAtPoint (t c) (v c) a)
        ((polyTime_isArcAt ht' hv' hp).band (polyTime_isWeightAtPoint ht' hv' hp)) hpts)).band
      (PolyTime.all (p := fun c a => (points (t c) (v c)).all (isDisjointAt (t c) (v c) a))
        (PolyTime.all (p := fun (x : γ × ℕ × ℕ) a => isDisjointAt (t x.1) (v x.1) x.2 a)
          (polyTime_isDisjointAt (ht'.comp PolyTime.fst') (hv'.comp PolyTime.fst')
            (hp.comp PolyTime.fst') PolyTime.snd')
          (polyTime_points ht' hv')) hpts)).band
      (PolyTime.all (p := fun c e => isMatchedAt (t c) (v c) e)
        (polyTime_isMatchedAt ht₁ hv₁ PolyTime.snd') hrange)).band
      (PolyTime.all (p := fun c a => (points (t c) (v c)).all (isOnceAt (t c) (v c) a))
        (PolyTime.all (p := fun (x : γ × ℕ × ℕ) a => isOnceAt (t x.1) (v x.1) x.2 a)
          (polyTime_isOnceAt (ht'.comp PolyTime.fst') (hv'.comp PolyTime.fst')
            (hp.comp PolyTime.fst') PolyTime.snd')
          (polyTime_points ht' hv')) hpts)
  have hcounts : PolyTime fun c => blownCounts (t c) (v c) :=
    PolyTime.map (g := fun c e =>
        ((List.range (count (v c) e)).map fun i => weightAt (t c) (v c) (e, i)).sum)
      (polyTime_listSum (PolyTime.map (g := fun (x : γ × ℕ) i => weightAt (t x.1) (v x.1) (x.2, i))
        (polyTime_weightAt (ht₁.comp PolyTime.fst') (hv₁.comp PolyTime.fst')
          ((PolyTime.snd'.comp PolyTime.fst').prodMk PolyTime.snd'))
        (PolyTime.listRange (polyTime_replicate_count hv₁ PolyTime.snd')))) hrange
  have hbundle : PolyTime fun x : γ × ℕ × ℕ => bundleAt (t x.1) (v x.1) x.2 := by
    have he := polyTime_arcEnd ht' hv' hp
    exact hp.fst.prodMk ((polyTime_startAt ht' hv' hp).prodMk (he.fst.prodMk
      ((polyTime_startAt ht' hv' he).prodMk (polyTime_weightAt ht' hv' hp))))
  have hm : PolyTime fun c => some (t c, blownCounts (t c) (v c),
      (points (t c) (v c)).map (bundleAt (t c) (v c))) :=
    polyTime_optionSome
      (ht.prodMk (hcounts.prodMk (PolyTime.map (g := fun c a => bundleAt (t c) (v c) a)
        hbundle hpts)))
  exact (PolyTime.bif hvalid hm (polyTime_const none)).congr fun c => by
    cases h : isValid (t c) (v c) <;> simp [decode, h]

end NormalSurfaces.Knottedness.CarrierVector
