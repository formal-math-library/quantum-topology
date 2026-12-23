/-
The program that lists the cells of a complex of tetrahedra cut along flat discs.
-/
import Canon.Lemmas.NormalSurfaces.Decide.ListedComplex
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.ChainList

/-!
# The program of the cut complex

The cells left by the bands about flat discs are listed position by position.  Four times the
value of a cutting function at a corner is an integer, given as a difference of two numbers, so
the corners of a cell are decided on numbers.  The key of a corner is its point in lowest terms.

## Main definitions and results

* `NormalSurfaces.Retriangulate.cutList`, with `primrec_cutCells` and `primrec_cutList`.
* `NormalSurfaces.Retriangulate.reduceKey_eq_of_keyPoint_eq`: equal points have equal keys.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

/-- `NormalSurface.TetrahedralGluing.thirdCorner` on numbers. -/
def thirdNat (a b : ℕ) : ℕ := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- `NormalSurfaces.edgeGaps` on a list of coordinates. -/
def gapsNat (l : List ℕ) (t a b : ℕ) : ℕ :=
  if a = b then 0 else arcListSum l t (thirdNat a b) a + arcListSum l t (thirdNat a b) b + 1

/-- The weight of a disc type at a corner, as a difference of two numbers. -/
def weightNat (l : List ℕ) (t k b : ℕ) : ℕ × ℕ :=
  if k < 4 then (gapsNat l t k b, 0)
  else if b = 0 ∨ b + 3 = k then (0, coordAt l t b)
  else (coordAt l t b + coordAt l t k + 1, 0)

/-- Four times the value of a cutting function at a corner, as a difference of two numbers.  The
function `2 k` is that below the next disc of the type `k` and `2 k + 1` that above the last. -/
def cutNat (l : List ℕ) (t : ℕ) (p : List ℕ) (i b : ℕ) : ℕ × ℕ :=
  if i % 2 = 1 then (4 * (weightNat l t (i / 2) b).1,
    4 * (weightNat l t (i / 2) b).2 + (4 * p.getD (i / 2) 0 + 1))
  else (4 * (weightNat l t (i / 2) b).2 + (4 * p.getD (i / 2) 0 + 3),
    4 * (weightNat l t (i / 2) b).1)

/-- The cutting functions of a position. -/
def cutsOf (l : List ℕ) (t : ℕ) (p : List ℕ) : List ℕ :=
  (List.range 14).filter fun i =>
    bif i % 2 == 1 then decide (0 < p.getD (i / 2) 0)
    else decide (p.getD (i / 2) 0 < coordAt l t (i / 2))

/-- The positions in a tetrahedron. -/
def positionList (l : List ℕ) (t : ℕ) : List (List ℕ) :=
  (boxList 7 (sumBelow 7 fun k => coordAt l t k)).filter fun p =>
    allBelow 7 fun k => decide (p.getD k 0 ≤ coordAt l t k)

/-- The corners of the tetrahedron in a cell, with their weights and sides. -/
def vertexCorners (l : List ℕ) (t : ℕ) (p : List ℕ) : List (List ℕ × List ℕ) :=
  ((List.range 4).filter fun a =>
    (cutsOf l t p).all fun i => decide ((cutNat l t p i a).2 < (cutNat l t p i a).1)).map fun a =>
      ((List.range 4).map fun b => if b = a then 1 else 0,
        (List.range 4).filter fun b => !(b == a))

/-- The weights of the zero of a cutting function on an edge. -/
def crossWeights (l : List ℕ) (t : ℕ) (p : List ℕ) (i a b : ℕ) : List ℕ :=
  (List.range 4).map fun c =>
    if c = a then (cutNat l t p i b).1 - (cutNat l t p i b).2
    else if c = b then (cutNat l t p i a).2 - (cutNat l t p i a).1 else 0

/-- A cutting function has a zero on an edge which is a corner of the cell. -/
def isCrossing (l : List ℕ) (t : ℕ) (p : List ℕ) (i a b : ℕ) : Bool :=
  decide ((cutNat l t p i a).1 < (cutNat l t p i a).2) &&
    (decide ((cutNat l t p i b).2 < (cutNat l t p i b).1) &&
      (cutsOf l t p).all fun k => decide (k = i) ||
        decide (sumBelow 4 (fun c => (crossWeights l t p i a b).getD c 0 * (cutNat l t p k c).2) <
          sumBelow 4 (fun c => (crossWeights l t p i a b).getD c 0 * (cutNat l t p k c).1)))

/-- The corners of a cell on edges, with their weights and sides. -/
def edgeCorners (l : List ℕ) (t : ℕ) (p : List ℕ) : List (List ℕ × List ℕ) :=
  (cutsOf l t p).flatMap fun i => (List.range 4).flatMap fun a =>
    ((List.range 4).filter (isCrossing l t p i a)).map fun b =>
      (crossWeights l t p i a b,
        (4 + i) :: (List.range 4).filter fun c => !(c == a) && !(c == b))

/-- Weights in lowest terms: the least total that keeps them whole, and the weights for it. -/
def reduceKey (num : List ℕ) (D : ℕ) : List ℕ :=
  let d := (List.range (D + 1)).findIdx fun e =>
    decide (0 < e) && num.all fun z => decide (z * e % D = 0)
  d :: num.map fun z => z * d / D

/-- The key of the point with given weights at the corners of a tetrahedron. -/
def weightKey (ts : List (List ℕ)) (n t : ℕ) (w : List ℕ) : List ℕ :=
  reduceKey
    ((List.range n).map fun v =>
      sumBelow 4 fun b => if cornerLabel ts t b = v then w.getD b 0 else 0)
    (sumBelow 4 fun b => w.getD b 0)

/-- The corners of a cell. -/
def cellCorners (ts : List (List ℕ)) (n : ℕ) (l : List ℕ) (t : ℕ) (p : List ℕ) :
    List (List ℕ × List ℕ) :=
  (vertexCorners l t p ++ edgeCorners l t p).map fun c => (weightKey ts n t c.1, c.2)

/-- All cells of the listed tetrahedra cut along the discs of a list of coordinates. -/
def cutCells (d : ℕ × List (List ℕ)) (l : List ℕ) : List (List (List ℕ × List ℕ)) :=
  (List.range (tetraList d).length).flatMap fun t =>
    (positionList l t).map (cellCorners (tetraList d) (d.1 + 1) l t)

/-- **The listed complex cut along the discs of a list of coordinates.** -/
def cutList (d : ℕ × List (List ℕ)) (l : List ℕ) : ℕ × List (List ℕ) :=
  chainList (cutCells d l)

/-- The point of a key. -/
noncomputable def keyPoint (N : ℕ) (key : List ℕ) (v : Fin N) : ℝ :=
  (key.getD (v + 1) 0 : ℝ) / key.headI

section Computability

open Primrec

variable {α : Type*} [Primcodable α] {l p w : α → List ℕ} {t i a b : α → ℕ}

/-- The third corner on numbers is primitive recursive. -/
theorem primrec_thirdNat (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => thirdNat (a x) (b x) :=
  Primrec.ite ((Primrec.eq.comp ha (const 0)).not.and (Primrec.eq.comp hb (const 0)).not) (const 0)
    (Primrec.ite ((Primrec.eq.comp ha (const 1)).not.and (Primrec.eq.comp hb (const 1)).not)
      (const 1) (const 2))

/-- The intervals on an edge are primitive recursive. -/
theorem primrec_gapsNat (hl : Primrec l) (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => gapsNat (l x) (t x) (a x) (b x) :=
  Primrec.ite (Primrec.eq.comp ha hb) (const 0)
    (succ.comp (nat_add.comp (primrec_arcListSum hl ht (primrec_thirdNat ha hb) ha)
      (primrec_arcListSum hl ht (primrec_thirdNat ha hb) hb)))

/-- The values of the cutting functions are primitive recursive. -/
theorem primrec_cutNat (hl : Primrec l) (ht : Primrec t) (hp : Primrec p) (hi : Primrec i)
    (hb : Primrec b) : Primrec fun x => cutNat (l x) (t x) (p x) (i x) (b x) := by
  have hk : Primrec fun x => i x / 2 := nat_div.comp hi (const 2)
  have hq : Primrec fun x => 4 * (p x).getD (i x / 2) 0 :=
    nat_mul.comp (const 4) ((list_getD 0).comp hp hk)
  have hw : Primrec fun x => weightNat (l x) (t x) (i x / 2) (b x) :=
    Primrec.ite (nat_lt.comp hk (const 4)) (Primrec.pair (primrec_gapsNat hl ht hk hb) (const 0))
      (Primrec.ite ((Primrec.eq.comp hb (const 0)).or
          (Primrec.eq.comp (nat_add.comp hb (const 3)) hk))
        (Primrec.pair (const 0) (primrec_coordAt hl ht hb))
        (Primrec.pair (succ.comp (nat_add.comp (primrec_coordAt hl ht hb)
          (primrec_coordAt hl ht hk))) (const 0)))
  have h1 : Primrec fun x => 4 * (weightNat (l x) (t x) (i x / 2) (b x)).1 :=
    nat_mul.comp (const 4) (fst.comp hw)
  have h2 : Primrec fun x => 4 * (weightNat (l x) (t x) (i x / 2) (b x)).2 :=
    nat_mul.comp (const 4) (snd.comp hw)
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp hi (const 2)) (const 1))
    (Primrec.pair h1 (nat_add.comp h2 (nat_add.comp hq (const 1))))
    (Primrec.pair (nat_add.comp h2 (nat_add.comp hq (const 3))) h1)

/-- The cutting functions of a position are primitive recursive. -/
theorem primrec_cutsOf (hl : Primrec l) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => cutsOf (l x) (t x) (p x) := by
  have hk : Primrec fun q : α × ℕ => q.2 / 2 := nat_div.comp snd (const 2)
  have hq : Primrec fun q : α × ℕ => (p q.1).getD (q.2 / 2) 0 :=
    (list_getD 0).comp (hp.comp fst) hk
  exact primrec_list_filter (const (List.range 14)) (Primrec.cond
    (Primrec.beq.comp (nat_mod.comp snd (const 2)) (const 1))
    (nat_lt.comp (const 0) hq).decide
    (nat_lt.comp hq (primrec_coordAt (hl.comp fst) (ht.comp fst) hk)).decide).to₂

/-- The positions are primitive recursive. -/
theorem primrec_positionList (hl : Primrec l) (ht : Primrec t) :
    Primrec fun x => positionList (l x) (t x) :=
  primrec_list_filter (primrec_boxList.comp (const 7) (primrec_sumBelow (const 7)
      (primrec_coordAt (hl.comp fst) (ht.comp fst) snd).to₂))
    (primrec_allBelow (const 7) (nat_le.comp ((list_getD 0).comp (snd.comp fst) snd)
      (primrec_coordAt (hl.comp (fst.comp fst)) (ht.comp (fst.comp fst)) snd)).decide.to₂).to₂

/-- The weights of a zero on an edge are primitive recursive. -/
theorem primrec_crossWeights (hl : Primrec l) (ht : Primrec t) (hp : Primrec p) (hi : Primrec i)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => crossWeights (l x) (t x) (p x) (i x) (a x) (b x) := by
  have hA := primrec_cutNat (hl.comp fst) (ht.comp fst) (hp.comp fst) (hi.comp fst)
    (ha.comp fst) (α := α × ℕ)
  have hB := primrec_cutNat (hl.comp fst) (ht.comp fst) (hp.comp fst) (hi.comp fst)
    (hb.comp fst) (α := α × ℕ)
  exact list_map (const (List.range 4)) (Primrec.ite (Primrec.eq.comp snd (ha.comp fst))
    (nat_sub.comp (fst.comp hB) (snd.comp hB))
    (Primrec.ite (Primrec.eq.comp snd (hb.comp fst)) (nat_sub.comp (snd.comp hA) (fst.comp hA))
      (const 0))).to₂

/-- The test of a crossing is primitive recursive. -/
theorem primrec_isCrossing (hl : Primrec l) (ht : Primrec t) (hp : Primrec p) (hi : Primrec i)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => isCrossing (l x) (t x) (p x) (i x) (a x) (b x) := by
  have hA := primrec_cutNat hl ht hp hi ha
  have hB := primrec_cutNat hl ht hp hi hb
  have hw : Primrec fun q : (α × ℕ) × ℕ => (crossWeights (l q.1.1) (t q.1.1) (p q.1.1) (i q.1.1)
      (a q.1.1) (b q.1.1)).getD q.2 0 :=
    (list_getD 0).comp ((primrec_crossWeights hl ht hp hi ha hb).comp (fst.comp fst)) snd
  have hK := primrec_cutNat (hl.comp (fst.comp fst)) (ht.comp (fst.comp fst))
    (hp.comp (fst.comp fst)) (snd.comp fst) snd (α := (α × ℕ) × ℕ)
  exact Primrec.and.comp (nat_lt.comp (fst.comp hA) (snd.comp hA)).decide
    (Primrec.and.comp (nat_lt.comp (snd.comp hB) (fst.comp hB)).decide
      (primrec_list_all (primrec_cutsOf hl ht hp)
        (Primrec.or.comp (Primrec.eq.comp snd (hi.comp fst)).decide
          (nat_lt.comp
            (primrec_sumBelow (const 4) (nat_mul.comp hw (snd.comp hK)).to₂)
            (primrec_sumBelow (const 4) (nat_mul.comp hw (fst.comp hK)).to₂)).decide).to₂))

/-- The corners of the tetrahedron in a cell are primitive recursive. -/
theorem primrec_vertexCorners (hl : Primrec l) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => vertexCorners (l x) (t x) (p x) := by
  have hK := primrec_cutNat (hl.comp (fst.comp fst)) (ht.comp (fst.comp fst))
    (hp.comp (fst.comp fst)) snd (snd.comp fst) (α := (α × ℕ) × ℕ)
  exact list_map (primrec_list_filter (const (List.range 4))
      (primrec_list_all ((primrec_cutsOf hl ht hp).comp fst)
        (nat_lt.comp (snd.comp hK) (fst.comp hK)).decide.to₂).to₂)
    (Primrec.pair (list_map (const (List.range 4))
        (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) (const 1) (const 0)).to₂)
      (primrec_list_filter (const (List.range 4))
        (Primrec.not.comp (Primrec.beq.comp snd (snd.comp fst))).to₂)).to₂

/-- The corners on edges are primitive recursive. -/
theorem primrec_edgeCorners (hl : Primrec l) (ht : Primrec t) (hp : Primrec p) :
    Primrec fun x => edgeCorners (l x) (t x) (p x) := by
  have h3 : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 := fst.comp (fst.comp fst)
  exact list_flatMap (primrec_cutsOf hl ht hp) (list_flatMap (const (List.range 4))
    (list_map (primrec_list_filter (const (List.range 4))
        (primrec_isCrossing (hl.comp h3) (ht.comp h3) (hp.comp h3) (snd.comp (fst.comp fst))
          (snd.comp fst) snd).to₂)
      (Primrec.pair (primrec_crossWeights (hl.comp h3) (ht.comp h3) (hp.comp h3)
          (snd.comp (fst.comp fst)) (snd.comp fst) snd)
        (list_cons.comp (nat_add.comp (const 4) (snd.comp (fst.comp fst)))
          (primrec_list_filter (const (List.range 4))
            (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp snd (snd.comp (fst.comp fst))))
              (Primrec.not.comp (Primrec.beq.comp snd (snd.comp fst)))).to₂))).to₂).to₂).to₂

/-- Lowest terms are primitive recursive. -/
theorem primrec_reduceKey : Primrec₂ reduceKey := by
  have hd : Primrec fun q : List ℕ × ℕ => (List.range (q.2 + 1)).findIdx fun e =>
      decide (0 < e) && q.1.all fun z => decide (z * e % q.2 = 0) :=
    list_findIdx (list_range.comp (succ.comp snd))
      (Primrec.and.comp (nat_lt.comp (const 0) snd).decide
        (primrec_list_all (fst.comp fst) (Primrec.eq.comp (nat_mod.comp
          (nat_mul.comp snd (snd.comp fst)) (snd.comp (fst.comp fst))) (const 0)).decide.to₂)).to₂
  exact (list_cons.comp hd (list_map fst
    (nat_div.comp (nat_mul.comp snd (hd.comp fst)) (snd.comp fst)).to₂)).to₂

/-- The cells are primitive recursive. -/
theorem primrec_cutCells : Primrec₂ cutCells := by
  let β := (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × List ℕ
  have hts : Primrec fun x : β => tetraList x.1.1.1 :=
    primrec_tetraList.comp (fst.comp (fst.comp fst))
  have hl : Primrec fun x : β => x.1.1.2 := snd.comp (fst.comp fst)
  have ht : Primrec fun x : β => x.1.2 := snd.comp fst
  have hp : Primrec fun x : β => x.2 := snd
  have hn : Primrec fun x : β => x.1.1.1.1 + 1 := succ.comp (fst.comp (fst.comp (fst.comp fst)))
  have hlab : Primrec fun q : ((β × (List ℕ × List ℕ)) × ℕ) × ℕ =>
      cornerLabel (tetraList q.1.1.1.1.1.1) q.1.1.1.1.2 q.2 :=
    primrec_cornerLabel (hts.comp (fst.comp (fst.comp fst))) (ht.comp (fst.comp (fst.comp fst)))
      snd
  have hkey : Primrec₂ fun (x : β) (c : List ℕ × List ℕ) =>
      (weightKey (tetraList x.1.1.1) (x.1.1.1.1 + 1) x.1.2 c.1, c.2) :=
    (Primrec.pair (primrec_reduceKey.comp
      (list_map (list_range.comp (hn.comp fst)) (primrec_sumBelow (const 4)
        (Primrec.ite (Primrec.eq.comp hlab (snd.comp fst))
          ((list_getD 0).comp (fst.comp (snd.comp (fst.comp fst))) snd) (const 0)).to₂).to₂)
      (primrec_sumBelow (const 4) ((list_getD 0).comp (fst.comp (snd.comp fst)) snd).to₂))
      (snd.comp snd)).to₂
  exact (list_flatMap (list_range.comp (list_length.comp (primrec_tetraList.comp fst)))
    (list_map (primrec_positionList (snd.comp fst) snd)
      (list_map (list_append.comp (primrec_vertexCorners hl ht hp)
        (primrec_edgeCorners hl ht hp)) hkey).to₂).to₂).to₂

/-- **The cut complex is primitive recursive.** -/
theorem primrec_cutList : Primrec₂ cutList :=
  primrec_chainList.comp₂ primrec_cutCells

end Computability

section Keys

/-- Lowest terms: the total is positive and least, and keeps the weights whole. -/
theorem reduceKey_spec {num : List ℕ} {D : ℕ} (hD : 0 < D) :
    ∃ d, reduceKey num D = d :: num.map (fun z => z * d / D) ∧
      (0 < d ∧ ∀ z ∈ num, D ∣ z * d) ∧
        ∀ e, 0 < e → (∀ z ∈ num, D ∣ z * e) → d ≤ e := by
  set q : ℕ → Bool := fun e => decide (0 < e) && num.all fun z => decide (z * e % D = 0)
  have hq : ∀ e, q e = true ↔ 0 < e ∧ ∀ z ∈ num, D ∣ z * e := fun e => by
    simp [q, List.all_eq_true, Nat.dvd_iff_mod_eq_zero]
  have hex : (List.range (D + 1)).findIdx q < (List.range (D + 1)).length :=
    List.findIdx_lt_length.2 ⟨D, List.mem_range.2 D.lt_succ_self,
      (hq D).2 ⟨hD, fun z _ => Dvd.intro_left z rfl⟩⟩
  refine ⟨(List.range (D + 1)).findIdx q, rfl, ?_, fun e he hdiv => ?_⟩
  · have := List.findIdx_getElem (w := hex)
    simp only [List.getElem_range] at this
    exact (hq _).1 this
  · by_contra hlt
    have := List.not_of_lt_findIdx (not_le.1 hlt)
    simp only [List.getElem_range] at this
    simp [(hq e).2 ⟨he, hdiv⟩] at this

/-- The point of lowest terms is that of the weights. -/
theorem keyPoint_reduceKey {N D : ℕ} (hD : 0 < D) (f : ℕ → ℕ) (v : Fin N) :
    keyPoint N (reduceKey ((List.range N).map f) D) v = (f v : ℝ) / D := by
  obtain ⟨d, he, ⟨hd, hdiv⟩, -⟩ := reduceKey_spec (num := (List.range N).map f) hD
  rw [keyPoint, he, List.headI_cons, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  obtain ⟨q, hq⟩ := hdiv (f v) (List.mem_map.2 ⟨v, List.mem_range.2 v.isLt, rfl⟩)
  have hq' : (f v : ℝ) * d = D * q := by exact_mod_cast hq
  rw [hq, Nat.mul_div_cancel_left _ hD, div_eq_div_iff (by positivity) (by positivity)]
  linarith

/-- Equal points have equal lowest terms. -/
theorem reduceKey_eq_of_keyPoint_eq {N D D' : ℕ} (hD : 0 < D) (hD' : 0 < D') (f f' : ℕ → ℕ)
    (he : keyPoint N (reduceKey ((List.range N).map f) D) =
      keyPoint N (reduceKey ((List.range N).map f') D')) :
    reduceKey ((List.range N).map f) D = reduceKey ((List.range N).map f') D' := by
  have hcross : ∀ v < N, f v * D' = f' v * D := fun v hv => by
    have h := congrFun he ⟨v, hv⟩
    rw [keyPoint_reduceKey hD, keyPoint_reduceKey hD',
      div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  have hdiv : ∀ (g g' : ℕ → ℕ) (E E' : ℕ), 0 < E → (∀ v < N, g v * E' = g' v * E) → ∀ e,
      (∀ z ∈ (List.range N).map g, E ∣ z * e) → ∀ z ∈ (List.range N).map g', E' ∣ z * e := by
    intro g g' E E' hE hg e h z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
    obtain ⟨q, hq⟩ := h (g v) (List.mem_map.2 ⟨v, hv, rfl⟩)
    refine ⟨q, Nat.eq_of_mul_eq_mul_left hE ?_⟩
    calc E * (g' v * e) = g v * E' * e := by rw [hg v (List.mem_range.1 hv)]; ring
      _ = E' * (g v * e) := by ring
      _ = E * (E' * q) := by rw [hq]; ring
  obtain ⟨d, hk, ⟨hd, hdd⟩, hmin⟩ := reduceKey_spec (num := (List.range N).map f) hD
  obtain ⟨d', hk', ⟨hd', hdd'⟩, hmin'⟩ := reduceKey_spec (num := (List.range N).map f') hD'
  obtain rfl : d = d' := le_antisymm
    (hmin d' hd' (hdiv f' f D' D hD' (fun v hv => (hcross v hv).symm) d' hdd'))
    (hmin' d hd (hdiv f f' D D' hD hcross d hdd))
  rw [hk, hk']
  refine congrArg _ (List.map_map.trans (Eq.trans (List.map_congr_left fun v hv => ?_)
    List.map_map.symm))
  obtain ⟨q, hq⟩ := hdd (f v) (List.mem_map.2 ⟨v, hv, rfl⟩)
  simp only [Function.comp_apply]
  rw [hq, Nat.mul_div_cancel_left _ hD]
  refine (Nat.div_eq_of_eq_mul_right hD' (Nat.eq_of_mul_eq_mul_left hD ?_)).symm
  calc D * (f' v * d) = f v * D' * d := by rw [hcross v (List.mem_range.1 hv)]; ring
    _ = D' * (f v * d) := by ring
    _ = D * (D' * q) := by rw [hq]; ring

end Keys

end NormalSurfaces.Retriangulate
