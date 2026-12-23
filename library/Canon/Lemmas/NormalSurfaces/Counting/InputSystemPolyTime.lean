/-
The system of orbit counting is computed from lists in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Counting.InputSystem
import Canon.Lemmas.NormalSurfaces.OrbitCount.StepPolyTime
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests

/-!
# The cost of setting up orbit counting

The padded list of a gluing, the coordinates with three octagon entries added, the pairings and
the jumps of the Euler weight are computed in polynomial time.  Throughout, the number of
tetrahedra of a list is assumed to be at most its length, as it is for the lists of gluings.

## Main results

* `NormalSurfaces.polyTime_paddedList`, `NormalSurfaces.polyTime_extendList`.
* `NormalSurfaces.polyTime_systemTuples`, `NormalSurfaces.polyTime_weightTuples`.
* `NormalSurfaces.extendList_eq`: the extended list is the list of the extended coordinates.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode NormalSurface

/-- Seven coordinates for each of `n` tetrahedra, with three zeros added in each. -/
def extendList (n : ℕ) (C : List ℕ) : List ℕ :=
  (List.range n).flatMap fun t =>
    (List.range 10).map fun k => if k < 7 then C.getD (7 * t + k) 0 else 0

/-- The extended list is the list of coordinates that agree with the given ones on the seven disc
types and vanish on the octagons. -/
theorem extendList_eq {n : ℕ} (x : Fin n × Fin 7 → ℕ) (y : Fin n × Fin 10 → ℕ)
    (h : ∀ t (k : Fin 7), y (t, k.castLE (by norm_num)) = x (t, k))
    (h₀ : ∀ t (k : Fin 10), 7 ≤ k.val → y (t, k) = 0) :
    extendList n ((List.finRange n).flatMap fun t => List.ofFn fun k => x (t, k)) =
      coordinateList y := by
  unfold extendList NormalSurface.coordinateList
  refine (flatMap_finRange_eq fun t => ?_).symm
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  by_cases hk : k.val < 7
  · rw [if_pos hk, getD_flatMap_block _ 7 (fun a => by simp) _ _ (by simp) _ hk,
      List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
    rw [show y (t, k) = y (t, (⟨k.val, hk⟩ : Fin 7).castLE (by norm_num)) from rfl, h]
    simp
  · rw [if_neg hk, h₀ t k (by omega)]

variable {α : Type} [PCode α]

/-- The entry of a face padded to seven numbers is computed in polynomial time. -/
theorem polyTime_padEntry {i : α → ℕ} {e : α → List ℕ} (hi : PolyTime i) (he : PolyTime e) :
    PolyTime fun a => padEntry (i a) (e a) := by
  have hfree : PolyTime fun p : α × ℕ =>
      ([0, i p.1 / 4, i p.1 % 4, 0, 1, 2, 3] : List ℕ).getD p.2 0 := by
    have hi' : PolyTime fun p : α × ℕ => i p.1 := hi.comp PolyTime.fst'
    exact polyTime_getD_nat (by fun_prop) PolyTime.snd'
  exact PolyTime.map (g := fun a j =>
      if (e a).getD 0 0 = 0 then ([0, i a / 4, i a % 4, 0, 1, 2, 3] : List ℕ).getD j 0
      else (e a).getD j 0)
    ((PolyTime.bif (PolyTime.natEq (polyTime_getD_nat (he.comp PolyTime.fst') (polyTime_const 0))
      (polyTime_const 0)) hfree (polyTime_getD_nat (he.comp PolyTime.fst') PolyTime.snd')).congr
        fun p => Bool.cond_decide ..) (polyTime_const (List.range 7))

/-- The padded list is computed in polynomial time. -/
theorem polyTime_paddedList {n : α → ℕ} {E : α → List (List ℕ)} (hn : PolyTime n)
    (hu : PolyTime fun a => List.replicate (n a) ()) (hE : PolyTime E) :
    PolyTime fun a => paddedList (n a) (E a) := by
  have hu' : PolyTime fun a => List.replicate (4 * n a) () :=
    ((hu.append hu).append (hu.append hu)).congr fun a => by
      rw [List.replicate_append_replicate, List.replicate_append_replicate]
      congr 1
      omega
  exact hn.cons (PolyTime.flatMap (g := fun a i => padEntry i ((E a).getD i []))
    (polyTime_padEntry PolyTime.snd' (polyTime_getD_nat (hE.comp PolyTime.fst') PolyTime.snd'))
    (PolyTime.listRange hu'))

/-- The extended coordinates are computed in polynomial time. -/
theorem polyTime_extendList {n : α → ℕ} {C : α → List ℕ}
    (hu : PolyTime fun a => List.replicate (n a) ()) (hC : PolyTime C) :
    PolyTime fun a => extendList (n a) (C a) := by
  have hget : PolyTime fun q : (α × ℕ) × ℕ => (C q.1.1).getD (7 * q.1.2 + q.2) 0 :=
    polyTime_getD_nat (hC.comp (PolyTime.fst'.comp PolyTime.fst'))
      (((polyTime_const 7).mul (PolyTime.snd'.comp PolyTime.fst')).add PolyTime.snd')
  exact PolyTime.flatMap (g := fun a t => (List.range 10).map fun k =>
      if k < 7 then (C a).getD (7 * t + k) 0 else 0)
    (PolyTime.map (g := fun (p : α × ℕ) k => if k < 7 then (C p.1).getD (7 * p.2 + k) 0 else 0)
      ((PolyTime.bif (PolyTime.natLT PolyTime.snd' (polyTime_const 7)) hget
        (polyTime_const 0)).congr fun q => Bool.cond_decide ..) (polyTime_const (List.range 10)))
    (PolyTime.listRange hu)

variable {c xs : α → List ℕ} {t a b k i : α → ℕ}

/-- The first number of a block is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_startAt (hxs : PolyTime xs) (ht : PolyTime t) (hk : PolyTime k) :
    PolyTime fun x => startAt (xs x) (t x) (k x) := by
  have hu : PolyTime fun x => List.replicate (min (10 * t x + k x) (xs x).length) () :=
    PolyTime.unaryMin (((polyTime_const 10).mul ht).add hk) hxs.length
  refine (polyTime_listSum (PolyTime.take hu hxs)).congr fun x => ?_
  rw [startAt]
  rcases le_total (10 * t x + k x) (xs x).length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le le_rfl, List.take_of_length_le h]

/-- The marked sides are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_offNat (hk : PolyTime k) (hb : PolyTime b) :
    PolyTime fun x => offNat (k x) (b x) := by
  have h4 : PolyTime fun x => decide (4 ≤ k x) := (polyTime_const 4).natLE hk
  have h7 : PolyTime fun x => decide (k x < 7) := PolyTime.natLT hk (polyTime_const 7)
  have h7' : PolyTime fun x => decide (7 ≤ k x) := (polyTime_const 7).natLE hk
  exact (((polyTime_natBeq hk hb).bor (h4.band (polyTime_natBeq hb (polyTime_const 0)))).bor
    ((h4.band h7).band (polyTime_natBeq hb (hk.natSub (polyTime_const 3))))).bor
    (h7'.band (polyTime_natBeq hb (hk.natSub (polyTime_const 6)))) |>.bnot

/-- A run of arcs is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_runAt (hxs : PolyTime xs) (ht : PolyTime t) (hk : PolyTime k) (hb : PolyTime b) :
    PolyTime fun x => runAt (xs x) (t x) (k x) (b x) := by
  have hcoord : PolyTime fun x => if k x = b x then 0 else coordAt (xs x) (t x) (b x) :=
    (PolyTime.bif (PolyTime.natEq hk hb) (polyTime_const 0) (polyTime_coordAt hxs ht hb)).congr
      fun x => Bool.cond_decide ..
  exact (polyTime_startAt hxs ht hk).prodMk (hcoord.prodMk ((polyTime_coordAt hxs ht hk).prodMk
    (((polyTime_natBeq hk hb).bnot.band (PolyTime.natLT hk (polyTime_const 7))).band
      ((polyTime_natBeq hb (polyTime_const 0)).bor
        (polyTime_natBeq hb (hk.natSub (polyTime_const 3)))).bnot)))

/-- The pairing of two runs is computed in polynomial time. -/
theorem polyTime_pairTuple {r s : α → ℕ × ℕ × ℕ × Bool} {odd : α → Bool} (hr : PolyTime r)
    (hs : PolyTime s) (ho : PolyTime odd) :
    PolyTime fun x => pairTuple (r x) (s x) (odd x) := by
  have r1 : PolyTime fun x => (r x).1 := hr.fst
  have r2 : PolyTime fun x => (r x).2.1 := hr.snd.fst
  have r3 : PolyTime fun x => (r x).2.2.1 := hr.snd.snd.fst
  have r4 : PolyTime fun x => (r x).2.2.2 := hr.snd.snd.snd
  have s1 : PolyTime fun x => (s x).1 := hs.fst
  have s2 : PolyTime fun x => (s x).2.1 := hs.snd.fst
  have s3 : PolyTime fun x => (s x).2.2.1 := hs.snd.snd.fst
  have s4 : PolyTime fun x => (s x).2.2.2 := hs.snd.snd.snd
  have hlo := polyTime_natMax r2 s2
  have hhi := (r2.add r3).natMin (s2.add s3)
  have hl := PolyTime.bif r4 (r1.add ((r2.add r3).natSub hhi)) (r1.add (hlo.natSub r2))
  have hh := PolyTime.bif s4 (s1.add ((s2.add s3).natSub hhi)) (s1.add (hlo.natSub s2))
  refine (hl.prodMk (hh.prodMk ((hhi.natSub hlo).prodMk
    ((OrbitCount.polyTime_boolXor r4 s4).prodMk ho)))).congr fun x => ?_
  simp only [pairTuple, Bool.cond_eq_ite]

/-- The parity of a gluing map is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_evenAt (hc : PolyTime c) (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun x => evenAt (c x) (t x) (a x) := by
  have h : ∀ u v : ℕ, PolyTime fun x =>
      decide (imageAt (c x) (t x) (a x) u < imageAt (c x) (t x) (a x) v) := fun u v =>
    PolyTime.natLT (polyTime_imageAt hc ht ha (polyTime_const u))
      (polyTime_imageAt hc ht ha (polyTime_const v))
  exact (OrbitCount.polyTime_boolXor (OrbitCount.polyTime_boolXor
    (OrbitCount.polyTime_boolXor (h 1 0) (h 2 0)) (OrbitCount.polyTime_boolXor (h 3 0) (h 2 1)))
    (OrbitCount.polyTime_boolXor (h 3 1) (h 3 2))).bnot

/-- The pairings at a corner are computed in polynomial time. -/
theorem polyTime_cornerTuples (hc : PolyTime c) (hxs : PolyTime xs) (ht : PolyTime t)
    (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => cornerTuples (c x) (xs x) (t x) (a x) (b x) := by
  have hfirst : PolyTime fun x => (List.range 10).filter fun k => arcNat k (a x) (b x) == 1 :=
    PolyTime.filter (p := fun x k => arcNat k (a x) (b x) == 1)
      (polyTime_natBeq (polyTime_arcNat PolyTime.snd' (ha.comp PolyTime.fst')
        (hb.comp PolyTime.fst')) (polyTime_const 1)) (polyTime_const _)
  -- the variables are `x, k` and `(x, k), l`
  have hc' := hc.comp (PolyTime.fst' (α := α) (β := ℕ))
  have ht' := ht.comp (PolyTime.fst' (α := α) (β := ℕ))
  have ha' := ha.comp (PolyTime.fst' (α := α) (β := ℕ))
  have hb' := hb.comp (PolyTime.fst' (α := α) (β := ℕ))
  have himg := polyTime_imageAt hc' ht' ha' hb'
  have hsecond : PolyTime fun p : α × ℕ => (List.range 10).filter fun l =>
      arcNat l (partnerFaceAt (c p.1) (t p.1) (a p.1))
        (imageAt (c p.1) (t p.1) (a p.1) (b p.1)) == 1 :=
    PolyTime.filter (p := fun (p : α × ℕ) l =>
        arcNat l (partnerFaceAt (c p.1) (t p.1) (a p.1))
          (imageAt (c p.1) (t p.1) (a p.1) (b p.1)) == 1)
      (polyTime_natBeq (polyTime_arcNat PolyTime.snd'
        ((polyTime_partnerFaceAt hc' ht' ha').comp PolyTime.fst') (himg.comp PolyTime.fst'))
        (polyTime_const 1)) (polyTime_const _)
  have hk : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have hpair := polyTime_pairTuple
    (polyTime_runAt (hxs.comp (PolyTime.fst'.comp (PolyTime.fst' (β := ℕ))))
      (ht'.comp (PolyTime.fst' (β := ℕ))) hk (hb'.comp PolyTime.fst'))
    (polyTime_runAt (hxs.comp (PolyTime.fst'.comp (PolyTime.fst' (β := ℕ))))
      ((polyTime_partnerAt hc' ht' ha').comp PolyTime.fst') PolyTime.snd'
      (himg.comp PolyTime.fst'))
    (OrbitCount.polyTime_boolXor
      (OrbitCount.polyTime_boolXor ((polyTime_evenAt hc' ht' ha').comp PolyTime.fst')
      (polyTime_offNat hk (hb'.comp PolyTime.fst')))
      (polyTime_offNat PolyTime.snd' (himg.comp PolyTime.fst')))
  exact PolyTime.flatMap (PolyTime.map hpair hsecond) hfirst

/-- The mark of a face is read in polynomial time. -/
@[fun_prop]
theorem polyTime_faceMarkAt (hc : PolyTime c) (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun x => markAt (c x) (t x) (a x) :=
  polyTime_getD_nat hc ((polyTime_const 1).add ((polyTime_const 7).mul
    (((polyTime_const 4).mul ht).add ha)))

/-- **The pairings are computed in polynomial time.** -/
theorem polyTime_systemTuples (hc : PolyTime c) (hxs : PolyTime xs)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => systemTuples (c x) (xs x) := by
  have hn := polyTime_unary_headI hc hle
  -- the variables are `(x, t), a` and `((x, t), a), b`
  have ht : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have ha : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hface : PolyTime fun q : (α × ℕ) × ℕ =>
      if markAt (c q.1.1) q.1.2 q.2 = 0 then [] else
        (List.range 4).flatMap fun b => cornerTuples (c q.1.1) (xs q.1.1) q.1.2 q.2 b := by
    refine (PolyTime.bif (PolyTime.natEq (polyTime_faceMarkAt (hc.comp (PolyTime.fst'.comp
      PolyTime.fst')) ht ha) (polyTime_const 0)) (polyTime_const [])
      (PolyTime.flatMap (g := fun (q : (α × ℕ) × ℕ) b =>
          cornerTuples (c q.1.1) (xs q.1.1) q.1.2 q.2 b)
        (polyTime_cornerTuples (hc.comp (PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.fst')))
          (hxs.comp (PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.fst')))
          (ht.comp PolyTime.fst') (ha.comp PolyTime.fst') PolyTime.snd')
        (polyTime_const (List.range 4)))).congr fun q => Bool.cond_decide ..
  exact PolyTime.flatMap (PolyTime.flatMap hface (polyTime_const (List.range 4)))
    (PolyTime.listRange hn)

/-- A least edge is recognised in polynomial time. -/
theorem polyTime_isLeastEdge (hc : PolyTime c) (hi : PolyTime i)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => if i x < 16 * (c x).headI then isLeastEdge (c x) (i x) else false := by
  have hlim : PolyTime fun x => List.replicate (min (i x) (16 * (c x).headI)) () :=
    PolyTime.unaryMin hi (polyTime_unary_numCodes hc hle)
  -- the variables are `x, j`
  have hc' := hc.comp (PolyTime.fst' (α := α) (β := ℕ))
  have hi' := hi.comp (PolyTime.fst' (α := α) (β := ℕ))
  have hj : PolyTime fun q : α × ℕ => q.2 := PolyTime.snd'
  have hd := PolyTime.natMod (PolyTime.natDiv hj (polyTime_const 4)) (polyTime_const 4)
  have hm := PolyTime.natMod hj (polyTime_const 4)
  have hrev : PolyTime fun q : α × ℕ => pairCode (q.2 / 16) (q.2 % 4) (q.2 / 4 % 4) :=
    (((polyTime_const 16).mul (PolyTime.natDiv hj (polyTime_const 16))).add
      ((polyTime_const 4).mul hm)).add hd
  have htest := ((PolyTime.natLT hd hm).band
    ((polyTime_isSameClass hc' hi' hj fun q => hle q.1).bor
      (polyTime_isSameClass hc' hi' hrev fun q => hle q.1))).bnot
  have hall := polyTime_allBelow (p := fun x j => !(decide (j / 4 % 4 < j % 4) &&
    (isSameClass (c x) (i x) j || isSameClass (c x) (i x) (pairCode (j / 16) (j % 4) (j / 4 % 4)))))
    hlim htest
  have hlt := PolyTime.natLT
    (PolyTime.natMod (PolyTime.natDiv hi (polyTime_const 4)) (polyTime_const 4))
    (PolyTime.natMod hi (polyTime_const 4))
  refine (PolyTime.bif (PolyTime.natLT hi ((polyTime_const 16).mul (polyTime_headI hc)))
    (hlt.band hall) (polyTime_const false)).congr fun x => ?_
  by_cases h : i x < 16 * (c x).headI
  · rw [decide_eq_true h, cond_true, if_pos h, min_eq_left h.le]
    rfl
  · rw [decide_eq_false h, cond_false, if_neg h]

/-- The positive part of the Euler weight, at a tetrahedron of the list, is computed in polynomial
time. -/
theorem polyTime_weightPlus (hc : PolyTime c) (ht : PolyTime t) (hk : PolyTime k)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => if t x < (c x).headI then weightPlus (c x) (t x) (k x) else 0 := by
  have hr : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd'
  have hd := PolyTime.natDiv hr (polyTime_const 4)
  have hm := PolyTime.natMod hr (polyTime_const 4)
  have hthird : PolyTime fun p : α × ℕ => thirdNat (p.2 / 4) (p.2 % 4) :=
    (PolyTime.bif ((polyTime_natBeq hd (polyTime_const 0)).bnot.band
        (polyTime_natBeq hm (polyTime_const 0)).bnot) (polyTime_const 0)
      (PolyTime.bif ((polyTime_natBeq hd (polyTime_const 1)).bnot.band
        (polyTime_natBeq hm (polyTime_const 1)).bnot) (polyTime_const 1)
        (polyTime_const 2))).congr fun p => by simp [thirdNat, Bool.cond_eq_ite]
  have hterm := PolyTime.bif (polyTime_isLeastEdge (hc.comp PolyTime.fst')
      (((polyTime_const 16).mul (ht.comp PolyTime.fst')).add hr) fun p => hle p.1)
    ((polyTime_arcNat (hk.comp PolyTime.fst') hthird hd).add
      (polyTime_arcNat (hk.comp PolyTime.fst') hthird hm)) (polyTime_const 0)
  have hsum := (polyTime_const 1).add (polyTime_sumBelow (f := fun x r =>
    bif (if 16 * t x + r < 16 * (c x).headI then isLeastEdge (c x) (16 * t x + r) else false) then
      arcNat (k x) (thirdNat (r / 4) (r % 4)) (r / 4) +
        arcNat (k x) (thirdNat (r / 4) (r % 4)) (r % 4)
    else 0) (polyTime_const (List.replicate 16 ())) hterm)
  refine (PolyTime.bif (PolyTime.natLT ht (polyTime_headI hc)) hsum (polyTime_const 0)).congr
    fun x => ?_
  rw [Bool.cond_decide]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  rw [weightPlus, sumBelow_eq, sumBelow_eq]
  refine congrArg _ (Finset.sum_congr rfl fun r hr => ?_)
  have h' := Finset.mem_range.1 hr
  rw [if_pos (show 16 * t x + r < 16 * (c x).headI by omega), Bool.cond_eq_ite]

/-- The negative part of the Euler weight is computed in polynomial time. -/
theorem polyTime_weightMinus (hc : PolyTime c) (ht : PolyTime t) (hk : PolyTime k) :
    PolyTime fun x => weightMinus (c x) (t x) (k x) := by
  have ha : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd'
  have hc' := hc.comp (PolyTime.fst' (α := α) (β := ℕ))
  have ht' := ht.comp (PolyTime.fst' (α := α) (β := ℕ))
  refine polyTime_sumBelow (polyTime_const (List.replicate 4 ())) ?_
  exact (PolyTime.bif ((polyTime_natBeq (polyTime_faceMarkAt hc' ht' ha) (polyTime_const 0)).bor
      (PolyTime.natLT (((polyTime_const 4).mul ht').add ha)
        (((polyTime_const 4).mul (polyTime_partnerAt hc' ht' ha)).add
          (polyTime_partnerFaceAt hc' ht' ha))))
    (polyTime_sumBelow (polyTime_const (List.replicate 4 ()))
      (polyTime_arcNat ((hk.comp PolyTime.fst').comp PolyTime.fst') (ha.comp PolyTime.fst')
        PolyTime.snd')) (polyTime_const 0)).congr fun p => Bool.cond_eq_ite ..

/-- **The jumps of the Euler weight are computed in polynomial time.** -/
theorem polyTime_weightTuples (hc : PolyTime c) (hxs : PolyTime xs)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => weightTuples (c x) (xs x) := by
  have hn := polyTime_unary_headI hc hle
  -- the variables are `x, t` and `(x, t), k`
  have hc' : PolyTime fun q : (α × ℕ) × ℕ => c q.1.1 :=
    hc.comp (PolyTime.fst'.comp PolyTime.fst')
  have hxs' : PolyTime fun q : (α × ℕ) × ℕ => xs q.1.1 :=
    hxs.comp (PolyTime.fst'.comp PolyTime.fst')
  have ht : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have hk : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hp := polyTime_weightPlus hc' ht hk fun q => hle q.1.1
  have hm := polyTime_weightMinus hc' ht hk
  have hs := polyTime_startAt hxs' ht hk
  have hpair := (hs.prodMk (hp.prodMk hm)).cons
    (((hs.add (polyTime_coordAt hxs' ht hk)).prodMk (hm.prodMk hp)).cons (polyTime_const []))
  have hinner := PolyTime.flatMap (g := fun (p : α × ℕ) k =>
      [(startAt (xs p.1) p.2 k,
          (if p.2 < (c p.1).headI then weightPlus (c p.1) p.2 k else 0),
          weightMinus (c p.1) p.2 k),
        (startAt (xs p.1) p.2 k + coordAt (xs p.1) p.2 k, weightMinus (c p.1) p.2 k,
          if p.2 < (c p.1).headI then weightPlus (c p.1) p.2 k else 0)])
    hpair (polyTime_const (List.range 10))
  refine (PolyTime.flatMap (g := fun x t => (List.range 10).flatMap fun k =>
      [(startAt (xs x) t k,
          (if t < (c x).headI then weightPlus (c x) t k else 0), weightMinus (c x) t k),
        (startAt (xs x) t k + coordAt (xs x) t k, weightMinus (c x) t k,
          if t < (c x).headI then weightPlus (c x) t k else 0)])
    hinner (PolyTime.listRange hn)).congr fun x => ?_
  rw [weightTuples]
  refine List.flatMap_congr fun t ht' => ?_
  simp only [if_pos (List.mem_range.1 ht')]

end NormalSurfaces
