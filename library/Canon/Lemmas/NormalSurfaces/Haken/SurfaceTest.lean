/-
The computable tests of the surface of a candidate.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch

/-!
# Tests on the pieces of listed coordinates

Whether the pieces are connected and whether they have sides that agree across the arcs is read
off the finitely many colourings of the pieces by two colours.  Together with the comparison of
the Euler characteristic with two this decides whether the surface of a candidate is connected,
two-sided and no sphere.

## Main definitions and results

* `NormalSurfaces.Haken.isConnectedList`, `NormalSurfaces.Haken.isConnectedList_iff`.
* `NormalSurfaces.Haken.isCoorientableList`, `NormalSurfaces.Haken.isCoorientableList_iff`.
* `NormalSurfaces.Haken.isGenusList`, `NormalSurfaces.Haken.isGenusList_iff`, with
  `NormalSurfaces.Haken.primrec_isGenusList`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- `NormalSurface.layerReversal` on numbers, with value zero or one. -/
def reversalNat (k b : ℕ) : ℕ := if k ≠ b ∧ k < 7 ∧ ¬(b = 0 ∨ b = k - 3) then 1 else 0

/-- `NormalSurface.pieceLayer` on numbers. -/
def layerNat (l : List ℕ) (p : ℕ × ℕ × ℕ) (b : ℕ) : ℕ :=
  if p.2.1 = b then p.2.2
  else coordAt l p.1 b +
    if reversalNat p.2.1 b = 1 then coordAt l p.1 p.2.1 - 1 - p.2.2 else p.2.2

/-- The numbers of the pieces. -/
def pieceCodes (c l : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range c.headI).flatMap fun t => (List.range 10).flatMap fun k =>
    (List.range (coordAt l t k)).map fun j => (t, k, j)

/-- Two pieces share the arc at the corner `b` of the face `a`. -/
def sharesArc (c l : List ℕ) (p q : ℕ × ℕ × ℕ) (a b : ℕ) : Bool :=
  !(a == b) && (arcNat p.2.1 a b == 1 && (q.1 == partnerAt c p.1 a &&
    (arcNat q.2.1 (partnerFaceAt c p.1 a) (imageAt c p.1 a b) == 1 &&
      layerNat l q (imageAt c p.1 a b) == layerNat l p b)))

/-- The colour of a piece in a list of colours. -/
def colourAt (c l ν : List ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  ν.getD ((pieceCodes c l).findIdx fun q => decide (q = p)) 0

/-- The colours agree across every arc, reversed `w` times where the numbering is. -/
def agrees (c l ν : List ℕ) (w : ℕ) : Bool :=
  (pieceCodes c l).all fun p => (pieceCodes c l).all fun q =>
    allBelow 4 fun a => allBelow 4 fun b => !sharesArc c l p q a b ||
      ((colourAt c l ν p + w * reversalNat p.2.1 b) % 2 ==
        (colourAt c l ν q + w * reversalNat q.2.1 (imageAt c p.1 a b)) % 2)

/-- Every colouring that agrees across the arcs is constant, and there is a piece. -/
def isConnectedList (c l : List ℕ) : Bool :=
  !((pieceCodes c l).length == 0) && (boxList (pieceCodes c l).length 1).all fun ν =>
    !agrees c l ν 0 || (pieceCodes c l).all fun p => (pieceCodes c l).all fun q =>
      colourAt c l ν p % 2 == colourAt c l ν q % 2

/-- Some choice of sides agrees across the arcs. -/
def isCoorientableList (c l : List ℕ) : Bool :=
  (boxList (pieceCodes c l).length 1).any fun ν => agrees c l ν 1

/-- The pieces form a connected two-sided surface that is no sphere. -/
def isGenusList (c l : List ℕ) : Bool :=
  isConnectedList c l && (isCoorientableList c l && !isEulerTwoList c l)

section Primrec

variable {α : Type*} [Primcodable α]

/-- The number of a reversal is primitive recursive. -/
theorem primrec_reversalNat : Primrec₂ reversalNat :=
  (Primrec.ite ((Primrec.eq.comp Primrec.fst Primrec.snd).not.and
      ((Primrec.nat_lt.comp Primrec.fst (Primrec.const 7)).and
        ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).or
          (Primrec.eq.comp Primrec.snd (Primrec.nat_sub.comp Primrec.fst (Primrec.const 3)))).not))
    (Primrec.const 1) (Primrec.const 0)).to₂

/-- The layer of a piece at a corner is primitive recursive. -/
theorem primrec_layerNat {l : α → List ℕ} {p : α → ℕ × ℕ × ℕ} {b : α → ℕ} (hl : Primrec l)
    (hp : Primrec p) (hb : Primrec b) : Primrec fun x => layerNat (l x) (p x) (b x) := by
  have ht : Primrec fun x => (p x).1 := Primrec.fst.comp hp
  have hk : Primrec fun x => (p x).2.1 := Primrec.fst.comp (Primrec.snd.comp hp)
  have hj : Primrec fun x => (p x).2.2 := Primrec.snd.comp (Primrec.snd.comp hp)
  exact Primrec.ite (Primrec.eq.comp hk hb) hj (Primrec.nat_add.comp (primrec_coordAt hl ht hb)
    (Primrec.ite (Primrec.eq.comp (primrec_reversalNat.comp hk hb) (Primrec.const 1))
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp (primrec_coordAt hl ht hk) (Primrec.const 1)) hj)
      hj))

/-- The list of the pieces is primitive recursive. -/
theorem primrec_pieceCodes : Primrec₂ pieceCodes := by
  have hj : Primrec₂ fun (x : ((List ℕ × List ℕ) × ℕ) × ℕ) (j : ℕ) => (x.1.2, x.2, j) :=
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_headI.comp Primrec.fst))
    (Primrec.list_flatMap (Primrec.const (List.range 10))
      (Primrec.list_map (Primrec.list_range.comp (primrec_coordAt
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
        Primrec.snd)) hj).to₂).to₂).to₂

/-- The colour of a piece is primitive recursive. -/
theorem primrec_colourAt {c l ν : α → List ℕ} {p : α → ℕ × ℕ × ℕ} (hc : Primrec c)
    (hl : Primrec l) (hν : Primrec ν) (hp : Primrec p) :
    Primrec fun x => colourAt (c x) (l x) (ν x) (p x) :=
  (Primrec.list_getD 0).comp hν (Primrec.list_findIdx (primrec_pieceCodes.comp hc hl)
    ((Primrec.eq.comp Primrec.snd (hp.comp Primrec.fst)).decide).to₂)

/-- Whether two pieces share an arc is primitive recursive. -/
theorem primrec_sharesArc {c l : α → List ℕ} {p q : α → ℕ × ℕ × ℕ} {a b : α → ℕ}
    (hc : Primrec c) (hl : Primrec l) (hp : Primrec p) (hq : Primrec q) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => sharesArc (c x) (l x) (p x) (q x) (a x) (b x) := by
  have hpt : Primrec fun x => (p x).1 := Primrec.fst.comp hp
  have hpk : Primrec fun x => (p x).2.1 := Primrec.fst.comp (Primrec.snd.comp hp)
  have hqk : Primrec fun x => (q x).2.1 := Primrec.fst.comp (Primrec.snd.comp hq)
  have him : Primrec fun x => imageAt (c x) (p x).1 (a x) (b x) :=
    primrec_gluingEntry hc hpt ha (Primrec.nat_add.comp (Primrec.const 3) hb)
  have hpartner : Primrec fun x => partnerAt (c x) (p x).1 (a x) :=
    primrec_gluingEntry hc hpt ha (Primrec.const 1)
  have hface : Primrec fun x => partnerFaceAt (c x) (p x).1 (a x) :=
    primrec_gluingEntry hc hpt ha (Primrec.const 2)
  exact Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp ha hb)) (Primrec.and.comp
    (Primrec.beq.comp (primrec_arcNat.comp (hpk.pair (ha.pair hb))) (Primrec.const 1))
    (Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp hq) hpartner) (Primrec.and.comp
      (Primrec.beq.comp (primrec_arcNat.comp (hqk.pair (hface.pair him))) (Primrec.const 1))
      (Primrec.beq.comp (primrec_layerNat hl hq him) (primrec_layerNat hl hp hb)))))

/-- The comparison of two colours across an arc is primitive recursive. -/
theorem primrec_agreesAt {c l ν : α → List ℕ} {w : α → ℕ} {p q : α → ℕ × ℕ × ℕ} {a b : α → ℕ}
    (hc : Primrec c) (hl : Primrec l) (hν : Primrec ν) (hw : Primrec w) (hp : Primrec p)
    (hq : Primrec q) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => !sharesArc (c x) (l x) (p x) (q x) (a x) (b x) ||
      ((colourAt (c x) (l x) (ν x) (p x) + w x * reversalNat (p x).2.1 (b x)) % 2 ==
        (colourAt (c x) (l x) (ν x) (q x) +
          w x * reversalNat (q x).2.1 (imageAt (c x) (p x).1 (a x) (b x))) % 2) := by
  have hpk : Primrec fun x => (p x).2.1 := Primrec.fst.comp (Primrec.snd.comp hp)
  have hqk : Primrec fun x => (q x).2.1 := Primrec.fst.comp (Primrec.snd.comp hq)
  have him : Primrec fun x => imageAt (c x) (p x).1 (a x) (b x) :=
    primrec_gluingEntry hc (Primrec.fst.comp hp) ha (Primrec.nat_add.comp (Primrec.const 3) hb)
  exact Primrec.or.comp (Primrec.not.comp (primrec_sharesArc hc hl hp hq ha hb)) (Primrec.beq.comp
    (Primrec.nat_mod.comp (Primrec.nat_add.comp (primrec_colourAt hc hl hν hp)
      (Primrec.nat_mul.comp hw (primrec_reversalNat.comp hpk hb))) (Primrec.const 2))
    (Primrec.nat_mod.comp (Primrec.nat_add.comp (primrec_colourAt hc hl hν hq)
      (Primrec.nat_mul.comp hw (primrec_reversalNat.comp hqk him))) (Primrec.const 2)))

/-- Whether the colours agree across all arcs is primitive recursive. -/
theorem primrec_agrees {c l ν : α → List ℕ} {w : α → ℕ} (hc : Primrec c) (hl : Primrec l)
    (hν : Primrec ν) (hw : Primrec w) : Primrec fun x => agrees (c x) (l x) (ν x) (w x) := by
  have hx : Primrec fun y : (((α × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × ℕ) × ℕ => y.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact primrec_list_all (primrec_pieceCodes.comp hc hl) (primrec_list_all
    (primrec_pieceCodes.comp (hc.comp Primrec.fst) (hl.comp Primrec.fst))
    (primrec_allBelow (Primrec.const 4) (primrec_allBelow (Primrec.const 4)
      (primrec_agreesAt (hc.comp hx) (hl.comp hx) (hν.comp hx) (hw.comp hx)
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to₂

/-- The test of connectedness is primitive recursive. -/
theorem primrec_isConnectedList : Primrec₂ isConnectedList := by
  have hp : Primrec fun y : (((List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
      colourAt y.1.1.1.1 y.1.1.1.2 y.1.1.2 y.1.2 % 2 ==
        colourAt y.1.1.1.1 y.1.1.1.2 y.1.1.2 y.2 % 2 := by
    have h : Primrec fun y : (((List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        y.1.1 := Primrec.fst.comp Primrec.fst
    have hc := Primrec.fst.comp (Primrec.fst.comp h)
    have hl := Primrec.snd.comp (Primrec.fst.comp h)
    have hν := Primrec.snd.comp h
    exact Primrec.beq.comp
      (Primrec.nat_mod.comp (primrec_colourAt hc hl hν (Primrec.snd.comp Primrec.fst))
        (Primrec.const 2))
      (Primrec.nat_mod.comp (primrec_colourAt hc hl hν Primrec.snd) (Primrec.const 2))
  have hN : Primrec fun y : List ℕ × List ℕ => pieceCodes y.1 y.2 := primrec_pieceCodes
  exact (Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp (Primrec.list_length.comp hN)
    (Primrec.const 0))) (primrec_list_all (primrec_boxList.comp (Primrec.list_length.comp hN)
      (Primrec.const 1)) (Primrec.or.comp (Primrec.not.comp (primrec_agrees
        (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
        (Primrec.const 0))) (primrec_list_all (hN.comp Primrec.fst)
          (primrec_list_all (hN.comp (Primrec.fst.comp Primrec.fst)) hp.to₂).to₂)).to₂)).to₂

/-- The test of two sides is primitive recursive. -/
theorem primrec_isCoorientableList : Primrec₂ isCoorientableList :=
  (primrec_list_any (primrec_boxList.comp (Primrec.list_length.comp primrec_pieceCodes)
    (Primrec.const 1)) (primrec_agrees (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 1)).to₂).to₂

/-- The test is primitive recursive. -/
theorem primrec_isGenusList : Primrec₂ isGenusList :=
  (Primrec.and.comp primrec_isConnectedList
    (Primrec.and.comp primrec_isCoorientableList (Primrec.not.comp primrec_isEulerTwoList))).to₂

end Primrec

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- The number of a piece. -/
private def code (p : Fin n × Fin 10 × ℕ) : ℕ × ℕ × ℕ := (p.1.val, p.2.1.val, p.2.2)

private theorem code_injective : Function.Injective (code (n := n)) := by
  rintro ⟨t, k, j⟩ ⟨t', k', j'⟩ e
  simp only [code, Prod.mk.injEq, ← Fin.ext_iff] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rfl

private theorem mem_pieceCodes {q : ℕ × ℕ × ℕ} :
    q ∈ pieceCodes g.numberList (coordinateList x) ↔
      ∃ p : Fin n × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) ∧ code p = q := by
  simp only [pieceCodes, headI_numberList, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, k, hk, j, hj, rfl⟩
    exact ⟨(⟨t, ht⟩, ⟨k, hk⟩, j), coordAt_coordinateList x ⟨t, ht⟩ ⟨k, hk⟩ ▸ hj, rfl⟩
  · rintro ⟨⟨t, k, j⟩, hj, rfl⟩
    exact ⟨t, t.isLt, k, k.isLt, j, (coordAt_coordinateList x t k).symm ▸ hj, rfl⟩

private theorem natCast_reversalNat (k : Fin 10) (b : Fin 4) :
    (reversalNat k b : ZMod 2) = layerReversal k b := by
  unfold reversalNat layerReversal
  split_ifs <;> simp

private theorem layerNat_code (p : Fin n × Fin 10 × ℕ) (b : Fin 4) :
    layerNat (coordinateList x) (code p) b = pieceLayer x p.1 p.2.1 p.2.2 b := by
  have hb : coordAt (coordinateList x) p.1 b = x (p.1, b.castLE (by norm_num)) :=
    coordAt_coordinateList x p.1 (b.castLE (by norm_num))
  simp only [layerNat, code, pieceLayer, hb, coordAt_coordinateList, reversalNat]
  split_ifs <;> first | rfl | omega | simp_all

/-- The colours of the pieces. -/
private def colour (g : TetrahedralGluing (Fin n)) (x : Fin n × Fin 10 → ℕ) (ν : List ℕ)
    (p : Fin n × Fin 10 × ℕ) : ZMod 2 :=
  (colourAt g.numberList (coordinateList x) ν (code p) : ℕ)

private theorem agrees_iff (ν : List ℕ) (w : ℕ) :
    agrees g.numberList (coordinateList x) ν w = true ↔ ∀ p q : Fin n × Fin 10 × ℕ, ∀ a b i,
      a ≠ b → IsPieceArc x p a b i → q.1 = (g.partner (p.1, a)).1 →
      IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i →
        colour g x ν p + w * layerReversal p.2.1 b =
          colour g x ν q + w * layerReversal q.2.1 (g.vertexMap (p.1, a) b) := by
  simp only [agrees, List.all_eq_true, mem_pieceCodes, allBelow_iff_forall_fin, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have key : ∀ (p q : Fin n × Fin 10 × ℕ) (a b : Fin 4),
      sharesArc g.numberList (coordinateList x) (code p) (code q) a b = true ↔
        a ≠ b ∧ arcNumber p.2.1 a b = 1 ∧ q.1 = (g.partner (p.1, a)).1 ∧
          arcNumber q.2.1 (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) = 1 ∧
            pieceLayer x q.1 q.2.1 q.2.2 (g.vertexMap (p.1, a) b) =
              pieceLayer x p.1 p.2.1 p.2.2 b := fun p q a b => by
    have hp : (code p).1 = p.1.val := rfl
    simp only [sharesArc, hp, partnerAt_numberList, partnerFaceAt_numberList, imageAt_numberList,
      layerNat_code, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
    simp only [code, arcNat_eq, ne_eq, ← Fin.ext_iff]
  have hval : ∀ (p q : Fin n × Fin 10 × ℕ) (a b : Fin 4),
      ((colourAt g.numberList (coordinateList x) ν (code p) + w * reversalNat (code p).2.1 b) % 2 =
        (colourAt g.numberList (coordinateList x) ν (code q) +
          w * reversalNat (code q).2.1 (imageAt g.numberList (code p).1 a b)) % 2) ↔
      colour g x ν p + w * layerReversal p.2.1 b =
        colour g x ν q + w * layerReversal q.2.1 (g.vertexMap (p.1, a) b) := fun p q a b => by
    have hp : (code p).1 = p.1.val := rfl
    rw [hp, imageAt_numberList, ← ZMod.natCast_eq_natCast_iff']
    simp only [code, colour, Nat.cast_add, Nat.cast_mul, natCast_reversalNat]
  constructor
  · intro h p q a b i hab ⟨hpj, hpa, hpi⟩ hq ⟨hqj, hqa, hqi⟩
    refine (hval p q a b).1 ((h p hpj q hqj a b).resolve_left ?_)
    rw [Bool.eq_false_iff]
    exact fun hne => hne ((key p q a b).2 ⟨hab, hpa, hq, hqa, hqi.trans hpi.symm⟩)
  · intro h p hpj q hqj a b
    by_cases hs : sharesArc g.numberList (coordinateList x) (code p) (code q) a b = true
    · obtain ⟨hab, hpa, hq, hqa, hl⟩ := (key p q a b).1 hs
      exact Or.inr ((hval p q a b).2 (h p q a b _ hab ⟨hpj, hpa, rfl⟩ hq ⟨hqj, hqa, hl⟩))
    · exact Or.inl (Bool.eq_false_iff.2 hs)

/-- Every colouring of the pieces is listed. -/
private theorem exists_colour_eq (f : Fin n × Fin 10 × ℕ → ZMod 2) :
    ∃ ν ∈ boxList (pieceCodes g.numberList (coordinateList x)).length 1,
      ∀ p : Fin n × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) → colour g x ν p = f p := by
  refine ⟨(pieceCodes g.numberList (coordinateList x)).map fun q =>
    (Function.extend code f 0 q).val, mem_boxList.2 ⟨List.length_map _, fun v hv => ?_⟩,
    fun p hp => ?_⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hv
    exact Nat.le_of_lt_succ (ZMod.val_lt _)
  · have hmem := (mem_pieceCodes (g := g) (x := x)).2 ⟨p, hp, rfl⟩
    have hlt := List.findIdx_lt_length_of_exists
      (p := fun q => decide (q = code p)) ⟨_, hmem, decide_eq_true rfl⟩
    rw [colour, colourAt, List.getD_eq_getElem _ _ (by rwa [List.length_map]),
      List.getElem_map, of_decide_eq_true (List.findIdx_getElem (w := hlt)),
      code_injective.extend_apply, ZMod.natCast_val,
      ZMod.cast_id]

/-- **The test for connected coordinates is correct.** -/
theorem isConnectedList_iff :
    isConnectedList g.numberList (coordinateList x) = true ↔ g.IsConnectedCoordinates x := by
  simp only [isConnectedList, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, ← ZMod.natCast_eq_natCast_iff']
  have hne : (pieceCodes g.numberList (coordinateList x)).length ≠ 0 ↔ ∃ p, 0 < x p := by
    rw [ne_eq, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem, not_forall_not]
    simp only [mem_pieceCodes]
    exact ⟨fun ⟨_, p, hp, _⟩ => ⟨_, hp.trans_le' (Nat.zero_le _)⟩,
      fun ⟨p, hp⟩ => ⟨_, (p.1, p.2, 0), hp, rfl⟩⟩
  refine and_congr hne ⟨fun h p q hp hq => ?_, fun h ν _ => ?_⟩
  · classical
    let f : Fin n × Fin 10 × ℕ → ZMod 2 := fun r =>
      if Relation.ReflTransGen (g.PiecesAdjacent x) p r then 1 else 0
    obtain ⟨ν, hν, hf⟩ := exists_colour_eq (g := g) (x := x) f
    rcases h ν hν with h0 | h0
    · refine absurd ((agrees_iff ν 0).2 fun r s a b i hab hr hrs hs => ?_)
        (Bool.eq_false_iff.1 h0)
      have hadj : g.PiecesAdjacent x r s := ⟨a, b, i, hab, hr, hrs, hs⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, hf r hr.1, hf s hs.1, f]
      exact if_congr ⟨fun e => e.tail hadj, fun e => e.tail (piecesAdjacent_symm g hadj)⟩ rfl rfl
    · have e : colour g x ν p = colour g x ν q :=
        h0 _ (mem_pieceCodes.2 ⟨p, hp, rfl⟩) _ (mem_pieceCodes.2 ⟨q, hq, rfl⟩)
      rw [hf p hp, hf q hq] at e
      by_contra hpq
      simp [f, hpq, Relation.ReflTransGen.refl] at e
  · by_cases hag : agrees g.numberList (coordinateList x) ν 0 = true
    · refine Or.inr fun p' hp' q' hq' => ?_
      obtain ⟨p, hp, rfl⟩ := mem_pieceCodes.1 hp'
      obtain ⟨q, hq, rfl⟩ := mem_pieceCodes.1 hq'
      change colour g x ν p = colour g x ν q
      induction h p q hp hq with
      | refl => rfl
      | tail _ hst ih =>
        obtain ⟨a, b, i, hab, hr, hrs, hs⟩ := hst
        have := (agrees_iff ν 0).1 hag _ _ a b i hab hr hrs hs
        simp only [Nat.cast_zero, zero_mul, add_zero] at this
        exact (ih hr.1 (mem_pieceCodes.2 ⟨_, hr.1, rfl⟩)).trans this
    · exact Or.inl (Bool.eq_false_iff.2 hag)

/-- **The test for coorientable coordinates is correct.** -/
theorem isCoorientableList_iff :
    isCoorientableList g.numberList (coordinateList x) = true ↔ g.IsCoorientable x := by
  simp only [isCoorientableList, List.any_eq_true]
  constructor
  · rintro ⟨ν, -, h⟩
    exact ⟨colour g x ν, fun p q a b i hab hp hq hqa => by
      simpa using (agrees_iff ν 1).1 h p q a b i hab hp hq hqa⟩
  · rintro ⟨f, hf⟩
    obtain ⟨ν, hν, he⟩ := exists_colour_eq (g := g) (x := x) f
    refine ⟨ν, hν, (agrees_iff ν 1).2 fun p q a b i hab hp hq hqa => ?_⟩
    simpa [he p hp.1, he q hqa.1] using hf p q a b i hab hp hq hqa

/-- **The test of a candidate**: connected, coorientable, of Euler characteristic other than
two. -/
theorem isGenusList_iff (hx : SolvesAll g.matchingEquations x) :
    isGenusList g.numberList (coordinateList x) = true ↔ g.IsConnectedCoordinates x ∧
      g.IsCoorientable x ∧ ¬ g.HasEulerCharacteristic x 2 := by
  simp only [isGenusList, Bool.and_eq_true, Bool.not_eq_true', isConnectedList_iff,
    isCoorientableList_iff, ← g.isEulerTwoList_iff hx, Bool.not_eq_true]

end NormalSurfaces.Haken
