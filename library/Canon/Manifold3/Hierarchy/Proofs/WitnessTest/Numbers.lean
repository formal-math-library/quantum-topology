/-
The tests of the numbers of discs: agreement on edges, connected discs and sides.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Lemmas.NormalSurfaces.Haken.SurfaceTest

/-!
# Tests on the numbers of discs of a list

A list of numbers lists numbers of discs that agree on common edges when it has ten entries for
each tetrahedron, no octagon, one kind of square at most and as many points on an edge from each
tetrahedron round it.  A flat disc crosses an edge at the point where its level takes its value,
so whether two discs meet there is read off the weights.  Colourings of the discs that agree at
these points, with or without a change at the corners cut off, decide connectedness and sides.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.isNumberList`, with `isNumberList_coordinateList_iff`.
* `NormalSurfaces.Haken.Hierarchy.meetsAt`, `hasEdgeSides`, `isConnectedFlat`.
* `NormalSurfaces.Haken.Hierarchy.primrec_isNumberList`, `primrec_hasEdgeSides`,
  `primrec_isConnectedFlat`.
-/

open NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- Two corners of two tetrahedra have the same labels. -/
def isSameEdge (d : ℕ × List (List ℕ)) (t u b c b' c' : ℕ) : Bool :=
  decide (cornerLabel (tetraList d) t b = cornerLabel (tetraList d) u b') &&
    decide (cornerLabel (tetraList d) t c = cornerLabel (tetraList d) u c')

/-- Ten numbers for each tetrahedron, no octagon, one square and agreement on edges. -/
def isNumberList (d : ℕ × List (List ℕ)) (l : List ℕ) : Bool :=
  decide (l.length = 10 * (tetraList d).length) &&
    allBelow (tetraList d).length fun t =>
      decide (coordAt l t 7 = 0 ∧ coordAt l t 8 = 0 ∧ coordAt l t 9 = 0) &&
        (decide ((coordAt l t 4 = 0 ∨ coordAt l t 5 = 0) ∧ (coordAt l t 4 = 0 ∨ coordAt l t 6 = 0)
          ∧ (coordAt l t 5 = 0 ∨ coordAt l t 6 = 0)) &&
        allBelow (tetraList d).length fun u => allBelow 4 fun b => allBelow 4 fun c =>
          allBelow 4 fun b' => allBelow 4 fun c' =>
            !isSameEdge d t u b c b' c' || decide (gapsNat l t b c = gapsNat l u b' c'))

/-- The type `k` cuts off the corner `b`. -/
def isCutOff (k b : ℕ) : Bool :=
  if k < 4 then decide (b = k) else decide (b = 0 ∨ b + 3 = k)

/-- The distance of two numbers. -/
def gapBetween (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Twice signed weights: the share of the first end of an edge in the point of a disc on it, as
a fraction. -/
def crossFraction (l : List ℕ) (p : ℕ × ℕ × ℕ) (b c : ℕ) : ℕ × ℕ :=
  (gapBetween (weightNat l p.1 p.2.1 c).1 ((weightNat l p.1 p.2.1 c).2 + (p.2.2 + 1)),
    gapBetween ((weightNat l p.1 p.2.1 c).1 + (weightNat l p.1 p.2.1 b).2)
      ((weightNat l p.1 p.2.1 c).2 + (weightNat l p.1 p.2.1 b).1))

/-- Two discs cross one edge at one point, with the ends `b` and `c`, `b'` and `c'`. -/
def meetsAt (d : ℕ × List (List ℕ)) (l : List ℕ) (p q : ℕ × ℕ × ℕ) (b c b' c' : ℕ) : Bool :=
  (!(isCutOff p.2.1 b == isCutOff p.2.1 c) && !(isCutOff q.2.1 b' == isCutOff q.2.1 c')) &&
    (isSameEdge d p.1 q.1 b c b' c' &&
      decide ((crossFraction l p b c).1 * (crossFraction l q b' c').2 =
        (crossFraction l q b' c').1 * (crossFraction l p b c).2))

/-- The discs of the numbers. -/
def discCodes (d : ℕ × List (List ℕ)) (l : List ℕ) : List (ℕ × ℕ × ℕ) :=
  pieceCodes [(tetraList d).length] l

/-- The colours agree where discs meet on edges, changed `w` times at a corner cut off. -/
def agreesOnEdges (d : ℕ × List (List ℕ)) (l ν : List ℕ) (w : ℕ) : Bool :=
  (discCodes d l).all fun p => (discCodes d l).all fun q =>
    allBelow 4 fun b => allBelow 4 fun c => allBelow 4 fun b' => allBelow 4 fun c' =>
      !meetsAt d l p q b c b' c' ||
        ((colourAt [(tetraList d).length] l ν p + (bif isCutOff p.2.1 b then w else 0)) % 2 ==
          (colourAt [(tetraList d).length] l ν q + (bif isCutOff q.2.1 b' then w else 0)) % 2)

/-- Some choice of sides agrees where discs meet on edges. -/
def hasEdgeSides (d : ℕ × List (List ℕ)) (l : List ℕ) : Bool :=
  (boxList (discCodes d l).length 1).any fun ν => agreesOnEdges d l ν 1

/-- There is a disc and every colouring that agrees on edges is constant. -/
def isConnectedFlat (d : ℕ × List (List ℕ)) (l : List ℕ) : Bool :=
  !((discCodes d l).length == 0) && (boxList (discCodes d l).length 1).all fun ν =>
    !agreesOnEdges d l ν 0 || (discCodes d l).all fun p => (discCodes d l).all fun q =>
      colourAt [(tetraList d).length] l ν p % 2 == colourAt [(tetraList d).length] l ν q % 2

/-- **The listed numbers are numbers that agree on edges.** -/
theorem isNumberList_coordinateList_iff {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} :
    isNumberList d (coordinateList x) = true ↔ IsLabelledNumbers V x := by
  have hat : ∀ (t : Fin (tetraList d).length) (k : ℕ) (hk : k < 10),
      coordAt (coordinateList x) t k = x (t, ⟨k, hk⟩) := fun t k hk =>
    coordAt_coordinateList x t ⟨k, hk⟩
  have hgap : ∀ (t : Fin (tetraList d).length) (a b : Fin 4),
      gapsNat (coordinateList x) t a b = edgeGaps x t a b := fun t a b => by
    have h := discWeight_eq_weightNat (x := x) (t := t) (a.castLE (by norm_num)) b
    simp only [discWeight, weightNat, Fin.val_castLE, dif_pos a.isLt, if_pos a.isLt, Nat.cast_zero,
      sub_zero] at h
    exact_mod_cast h.symm
  simp only [isNumberList, Bool.and_eq_true, decide_eq_true_iff, allBelow_iff_forall_fin,
    Bool.or_eq_true, Bool.not_eq_true', isSameEdge, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    length_coordinateList, true_and, hgap, hV, Fin.val_inj]
  constructor
  · intro h
    obtain ⟨V', hV', hinj, hrange, -⟩ := exists_cornerLabels hd
    obtain rfl : V' = V := funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hV t b))
    refine ⟨⟨fun t k k' hk hk' hne => ?_, fun t k hk => ?_⟩, hinj, hrange,
      fun t u b c b' c' hb hc => ?_⟩
    · obtain ⟨h7, h456, -⟩ := h t
      have hcases : ∀ i : Fin 10, IsMiddleType i →
          i = 4 ∨ i = 5 ∨ i = 6 ∨ x (t, i) = 0 := fun i hi => by
        unfold IsMiddleType at hi
        fin_cases i <;> simp_all
      rcases hcases k hk with rfl | rfl | rfl | e <;>
        rcases hcases k' hk' with rfl | rfl | rfl | e' <;> simp_all [or_comm]
    · obtain ⟨h7, -⟩ := h t
      rw [← coordAt_coordinateList x t k]
      rcases (by omega : (k : ℕ) = 7 ∨ (k : ℕ) = 8 ∨ (k : ℕ) = 9) with e | e | e <;>
        simp [e, h7.1, h7.2.1, h7.2.2]
    · rcases (h t).2.2 u b c b' c' with (h' | h') | h'
      exacts [absurd hb h', absurd hc h', h']
  · intro h t
    refine ⟨?_, ?_, fun u b c b' c' => ?_⟩
    · simp only [hat t 7 (by norm_num), hat t 8 (by norm_num), hat t 9 (by norm_num)]
      exact ⟨h.numbers.octagon t _ le_rfl, h.numbers.octagon t _ (by decide),
        h.numbers.octagon t _ (by decide)⟩
    · simp only [hat t 4 (by norm_num), hat t 5 (by norm_num), hat t 6 (by norm_num)]
      exact ⟨h.numbers.compatible t _ _ (Nat.le_refl 4) (Nat.le_succ 4) (by decide),
        h.numbers.compatible t _ _ (Nat.le_refl 4) (Nat.le_add_right 4 2) (by decide),
        h.numbers.compatible t _ _ (Nat.le_succ 4) (Nat.le_add_right 4 2) (by decide)⟩
    · by_cases h' : V t b = V u b' ∧ V t c = V u c'
      · exact .inr (h.edgeGaps_eq t u b c b' c' h'.1 h'.2)
      · exact .inl (not_and_or.1 h')

section Computability

open Primrec

variable {α : Type*} [Primcodable α] {d : α → ℕ × List (List ℕ)} {l ν : α → List ℕ}
  {p q : α → ℕ × ℕ × ℕ} {t u b c b' c' : α → ℕ}

/-- The test of one edge is primitive recursive. -/
theorem primrec_isSameEdge (hd : Primrec d) (ht : Primrec t) (hu : Primrec u) (hb : Primrec b)
    (hc : Primrec c) (hb' : Primrec b') (hc' : Primrec c') :
    Primrec fun x => isSameEdge (d x) (t x) (u x) (b x) (c x) (b' x) (c' x) := by
  have hts := primrec_tetraList.comp hd
  exact Primrec.and.comp
    (Primrec.eq.comp (primrec_cornerLabel hts ht hb) (primrec_cornerLabel hts hu hb')).decide
    (Primrec.eq.comp (primrec_cornerLabel hts ht hc) (primrec_cornerLabel hts hu hc')).decide

/-- The test of the numbers is primitive recursive. -/
theorem primrec_isNumberList : Primrec₂ isNumberList := by
  let β := (ℕ × List (List ℕ)) × List ℕ
  have hn : Primrec fun x : β => (tetraList x.1).length :=
    list_length.comp (primrec_tetraList.comp fst)
  have hk : ∀ k, Primrec fun z : β × ℕ => coordAt z.1.2 z.2 k := fun k =>
    primrec_coordAt (snd.comp fst) snd (const k)
  have hz : ∀ k, PrimrecPred fun z : β × ℕ => coordAt z.1.2 z.2 k = 0 := fun k =>
    Primrec.eq.comp (hk k) (const 0)
  have h4 : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have hl : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1.1.2 :=
    snd.comp (fst.comp h4)
  have ht : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1.2 := snd.comp h4
  have hu : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp (fst.comp fst)))
  have hb : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hc : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 :=
    snd.comp (fst.comp fst)
  have hb' : Primrec fun z : (((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
  exact (Primrec.and.comp (Primrec.eq.comp (list_length.comp snd)
      (nat_mul.comp (const 10) hn)).decide
    (primrec_allBelow hn (Primrec.and.comp ((hz 7).and ((hz 8).and (hz 9))).decide
      (Primrec.and.comp (((hz 4).or (hz 5)).and (((hz 4).or (hz 6)).and
          ((hz 5).or (hz 6)))).decide
        (primrec_allBelow (hn.comp fst) (primrec_allBelow (const 4) (primrec_allBelow (const 4)
          (primrec_allBelow (const 4) (primrec_allBelow (const 4) (Primrec.or.comp
            (Primrec.not.comp (primrec_isSameEdge (fst.comp (fst.comp h4)) ht hu hb hc hb' snd))
            (Primrec.eq.comp (primrec_gapsNat hl ht hb hc)
              (primrec_gapsNat hl hu hb' snd)).decide).to₂).to₂).to₂).to₂).to₂))).to₂)).to₂

/-- The corners cut off are primitive recursive. -/
theorem primrec_isCutOff : Primrec₂ isCutOff :=
  (Primrec.ite (nat_lt.comp fst (const 4)) (Primrec.eq.comp snd fst).decide
    ((Primrec.eq.comp snd (const 0)).or
      (Primrec.eq.comp (nat_add.comp snd (const 3)) fst)).decide).to₂

/-- The share at a crossing is primitive recursive. -/
theorem primrec_crossFraction (hl : Primrec l) (hp : Primrec p) (hb : Primrec b)
    (hc : Primrec c) : Primrec fun x => crossFraction (l x) (p x) (b x) (c x) := by
  have hgap : Primrec₂ gapBetween :=
    (nat_add.comp (nat_sub.comp fst snd) (nat_sub.comp snd fst)).to₂
  have hw : ∀ {e : α → ℕ}, Primrec e →
      Primrec fun x => weightNat (l x) (p x).1 (p x).2.1 (e x) := fun {e} he => by
    have hk : Primrec fun x => (p x).2.1 := fst.comp (snd.comp hp)
    have ht : Primrec fun x => (p x).1 := fst.comp hp
    exact Primrec.ite (nat_lt.comp hk (const 4))
      (Primrec.pair (primrec_gapsNat hl ht hk he) (const 0))
      (Primrec.ite ((Primrec.eq.comp he (const 0)).or
          (Primrec.eq.comp (nat_add.comp he (const 3)) hk))
        (Primrec.pair (const 0) (primrec_coordAt hl ht he))
        (Primrec.pair (succ.comp (nat_add.comp (primrec_coordAt hl ht he)
          (primrec_coordAt hl ht hk))) (const 0)))
  exact Primrec.pair
    (hgap.comp (fst.comp (hw hc))
      (nat_add.comp (snd.comp (hw hc)) (succ.comp (snd.comp (snd.comp hp)))))
    (hgap.comp (nat_add.comp (fst.comp (hw hc)) (snd.comp (hw hb)))
      (nat_add.comp (snd.comp (hw hc)) (fst.comp (hw hb))))

/-- The meeting of two discs on an edge is primitive recursive. -/
theorem primrec_meetsAt (hd : Primrec d) (hl : Primrec l) (hp : Primrec p) (hq : Primrec q)
    (hb : Primrec b) (hc : Primrec c) (hb' : Primrec b') (hc' : Primrec c') :
    Primrec fun x => meetsAt (d x) (l x) (p x) (q x) (b x) (c x) (b' x) (c' x) := by
  have hpk : Primrec fun x => (p x).2.1 := fst.comp (snd.comp hp)
  have hqk : Primrec fun x => (q x).2.1 := fst.comp (snd.comp hq)
  have hf := primrec_crossFraction hl hp hb hc
  have hg := primrec_crossFraction hl hq hb' hc'
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.not.comp
        (Primrec.beq.comp (primrec_isCutOff.comp hpk hb) (primrec_isCutOff.comp hpk hc)))
      (Primrec.not.comp
        (Primrec.beq.comp (primrec_isCutOff.comp hqk hb') (primrec_isCutOff.comp hqk hc'))))
    (Primrec.and.comp
      (primrec_isSameEdge hd (fst.comp hp) (fst.comp hq) hb hc hb' hc')
      (Primrec.eq.comp (nat_mul.comp (fst.comp hf) (snd.comp hg))
        (nat_mul.comp (fst.comp hg) (snd.comp hf))).decide)

/-- The discs are primitive recursive. -/
theorem primrec_discCodes : Primrec₂ discCodes :=
  (primrec_pieceCodes.comp (list_cons.comp (list_length.comp (primrec_tetraList.comp fst))
    (const [])) snd).to₂

/-- The colour of a disc is primitive recursive. -/
theorem primrec_discColour (hd : Primrec d) (hl : Primrec l) (hν : Primrec ν) (hp : Primrec p) :
    Primrec fun x => colourAt [(tetraList (d x)).length] (l x) (ν x) (p x) :=
  primrec_colourAt (list_cons.comp (list_length.comp (primrec_tetraList.comp hd)) (const []))
    hl hν hp

/-- Agreement on edges is primitive recursive. -/
theorem primrec_agreesOnEdges {w : α → ℕ} (hd : Primrec d) (hl : Primrec l) (hν : Primrec ν)
    (hw : Primrec w) : Primrec fun x => agreesOnEdges (d x) (l x) (ν x) (w x) := by
  have h4 : Primrec fun z : (((((α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      z.1.1.1.1.1 := fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have hx := fst.comp h4
  have hp := snd.comp h4
  have hq : Primrec fun z : (((((α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      z.1.1.1.1.2 := snd.comp (fst.comp (fst.comp (fst.comp fst)))
  have hb : Primrec fun z : (((((α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hc : Primrec fun z : (((((α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      z.1.1.2 := snd.comp (fst.comp fst)
  have hb' : Primrec fun z : (((((α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      z.1.2 := snd.comp fst
  exact primrec_list_all (primrec_discCodes.comp hd hl)
    (primrec_list_all (primrec_discCodes.comp (hd.comp fst) (hl.comp fst))
      (primrec_allBelow (const 4) (primrec_allBelow (const 4) (primrec_allBelow (const 4)
        (primrec_allBelow (const 4) (Primrec.or.comp
          (Primrec.not.comp (primrec_meetsAt (hd.comp hx) (hl.comp hx) hp hq hb hc hb' snd))
          (Primrec.beq.comp
            (nat_mod.comp (nat_add.comp
              (primrec_discColour (hd.comp hx) (hl.comp hx) (hν.comp hx) hp)
              (Primrec.cond (primrec_isCutOff.comp (fst.comp (snd.comp hp)) hb) (hw.comp hx)
                (const 0))) (const 2))
            (nat_mod.comp (nat_add.comp
              (primrec_discColour (hd.comp hx) (hl.comp hx) (hν.comp hx) hq)
              (Primrec.cond (primrec_isCutOff.comp (fst.comp (snd.comp hq)) hb') (hw.comp hx)
                (const 0))) (const 2)))).to₂).to₂).to₂).to₂).to₂).to₂

/-- The search for sides is primitive recursive. -/
theorem primrec_hasEdgeSides : Primrec₂ hasEdgeSides :=
  (primrec_list_any (primrec_boxList.comp (list_length.comp primrec_discCodes) (const 1))
    (primrec_agreesOnEdges (fst.comp fst) (snd.comp fst) snd (const 1)).to₂).to₂

/-- The test of connected discs is primitive recursive. -/
theorem primrec_isConnectedFlat : Primrec₂ isConnectedFlat := by
  have hN : Primrec fun x : (ℕ × List (List ℕ)) × List ℕ => discCodes x.1 x.2 := primrec_discCodes
  have h : Primrec fun y : ((((ℕ × List (List ℕ)) × List ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) ×
      (ℕ × ℕ × ℕ) => y.1.1 := fst.comp fst
  exact (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp (list_length.comp hN) (const 0)))
    (primrec_list_all (primrec_boxList.comp (list_length.comp hN) (const 1))
      (Primrec.or.comp (Primrec.not.comp
          (primrec_agreesOnEdges (fst.comp fst) (snd.comp fst) snd (const 0)))
        (primrec_list_all (hN.comp fst) (primrec_list_all (hN.comp (fst.comp fst))
          (Primrec.beq.comp
            (nat_mod.comp (primrec_discColour (fst.comp (fst.comp h)) (snd.comp (fst.comp h))
              (snd.comp h) (snd.comp fst)) (const 2))
            (nat_mod.comp (primrec_discColour (fst.comp (fst.comp h)) (snd.comp (fst.comp h))
              (snd.comp h) snd) (const 2))).to₂).to₂)).to₂)).to₂

end Computability

end NormalSurfaces.Haken.Hierarchy
