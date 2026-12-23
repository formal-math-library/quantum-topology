/-
The layers of an exchange with folds of opposite signs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Exchange

/-!
# The layers of an exchange

In an exchange with folds of opposite signs a doubled curve has a copy on its upper and one on its
lower side. Away from the folds the gluing keeps these layers. At a fold it keeps them towards a
doubled point, exchanges them towards one with a doubled mate, and otherwise leads from the lower
copy to the point glued to the doubled one and from the upper copy to its mate. So when the layers
of all doubled points are joined and a point is left out, the exchange is connected.

## Main definitions

* `PatternedComplex.Pattern.layerCopy`: the upper or lower copy of a point.

## Main results

* `PatternedComplex.Pattern.IsExchange.isConnected_blow`: a connected exchange.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- The copy on the upper side (`true`) or on the lower side of a point. -/
def layerCopy (hA : IsArcSystem P.arc) (s : Point P.count → Bool) (μ : Point P.count → ℕ)
    (b : Bool) (p : Point P.count) (hp : 0 < μ p) :
    Point ((P.selfCarrier hA).blownCount μ) :=
  (P.selfCarrier hA).copyPoint μ ⟨p, ⟨if s p = b then μ p - 1 else 0, by split <;> omega⟩⟩

variable {hA : IsArcSystem P.arc} {s : Point P.count → Bool} {μ : Point P.count → ℕ}

/-- The place of a layer. -/
theorem layerCopy_spec (b : Bool) (p : Point P.count) (hp : 0 < μ p) :
    (layerCopy hA s μ b p hp).1 = p.1 ∧ (layerCopy hA s μ b p hp).2.1 =
      (P.selfCarrier hA).copyStart μ p + if s p = b then μ p - 1 else 0 :=
  ⟨rfl, (P.selfCarrier hA).copyPoint_val μ p _⟩

/-- A single copy is on both sides. -/
theorem layerCopy_eq_of_one (b c : Bool) (p : Point P.count) (hp : 0 < μ p) (h₁ : μ p = 1) :
    layerCopy hA s μ b p hp = layerCopy hA s μ c p hp := by
  refine Point.ext_val rfl ?_
  rw [(layerCopy_spec b p hp).2, (layerCopy_spec c p hp).2, h₁]
  split <;> split <;> rfl

/-- Every copy of a point with at most two is on one side. -/
theorem exists_layerCopy (p : Point P.count) (c : Fin (μ p)) (h₂ : μ p ≤ 2) :
    ∃ b, (P.selfCarrier hA).copyPoint μ ⟨p, c⟩ = layerCopy hA s μ b p (c.pos) := by
  have hc := c.2
  by_cases h : c.1 = μ p - 1
  · refine ⟨s p, Point.ext_val rfl ?_⟩
    rw [(layerCopy_spec (s p) p c.pos).2, (P.selfCarrier hA).copyPoint_val μ p c, if_pos rfl, h]
  · refine ⟨!s p, Point.ext_val rfl ?_⟩
    rw [(layerCopy_spec (!s p) p c.pos).2, (P.selfCarrier hA).copyPoint_val μ p c,
      if_neg (by simp), show c.1 = 0 by omega]

/-- The copies of one point on one side. -/
theorem layerCopy_congr (b : Bool) {p q : Point P.count} (e : p = q) (hp : 0 < μ p) :
    layerCopy hA s μ b p hp = layerCopy hA s μ b q (e ▸ hp) := by
  subst e; rfl

/-- In a connected surface a set closed under the steps that has a point has all. -/
theorem IsConnected.of_closed (hP : P.IsConnected) {G : Point P.count → Prop}
    (ha : ∀ p, G p → G (P.arc p)) (hf : ∀ p, G p → G (P.flipPoint p))
    (hg : ∀ p, G p → G (P.gluePoint p)) {p : Point P.count} (hp : G p) (q : Point P.count) :
    G q := by
  suffices ∀ a b, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) a b → (G a ↔ G b) from
    (this p q (hP p q)).1 hp
  intro a b hab
  induction hab with
  | rel x y e =>
    rcases e with rfl | rfl | rfl
    exacts [⟨ha x, fun e => P.arc_arc x ▸ ha _ e⟩,
      ⟨hf x, fun e => P.flipPoint_flipPoint x ▸ hf _ e⟩,
      ⟨hg x, fun e => P.gluePoint_gluePoint x ▸ hg _ e⟩]
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

section Solutions

variable (hs : P.IsCoorientation s) (hμ : (P.selfCarrier hA).SolvesMatching μ)
include hs

/-- Along an arc of the copies the sides are kept. -/
theorem blow_arc_layerCopy (b : Bool) (p : Point P.count) (hp : 0 < μ p) :
    (Carrier.blow hμ).arc (layerCopy hA s μ b p hp) =
      layerCopy hA s μ b (P.arc p) (lt_of_lt_of_eq hp (hμ.arc p).symm) := by
  refine (Carrier.blow_arc_copyPoint hμ p _).trans (Point.ext_val rfl ?_)
  refine ((P.selfCarrier hA).copyPoint_val μ _ _).trans ?_
  rw [(layerCopy_spec b _ _).2, hs.arc, show μ (P.arc p) = μ p from hμ.arc p]
  refine congrArg (_ + ·) ?_
  simp only [Fin.val_cast, Fin.val_rev]
  cases s p <;> cases b <;> simp <;> omega

/-- Seen from the other side of the edge the sides of the copies are kept. -/
theorem blow_flipPoint_layerCopy (b : Bool) (p : Point P.count) (hp : 0 < μ p) :
    (Carrier.blow hμ).flipPoint (layerCopy hA s μ b p hp) =
      layerCopy hA s μ b (P.flipPoint p) (lt_of_lt_of_eq hp (hμ.flip p).symm) := by
  refine (Carrier.flipPoint_blow_copyPoint hμ p _).trans (Point.ext_val rfl ?_)
  refine ((P.selfCarrier hA).copyPoint_val μ _ _).trans ?_
  rw [(layerCopy_spec b _ _).2, hs.flip, show μ (P.flipPoint p) = μ p from hμ.flip p]
  refine congrArg (_ + ·) ?_
  simp only [Fin.val_cast, Fin.val_rev]
  cases s p <;> cases b <;> simp <;> omega

omit hs in
/-- Two copies at opposite positions of a glued edge are glued. -/
theorem blow_gluePoint_layerCopy (b c : Bool) (p q : Point P.count) (hp : 0 < μ p) (hq : 0 < μ q)
    (hk : C.kind p.1 = .glued) (hf : q.1 = C.glue p.1)
    (hv : (layerCopy hA s μ b p hp).2.1 + (layerCopy hA s μ c q hq).2.1 + 1 =
      (P.selfCarrier hA).blownCount μ p.1) :
    (Carrier.blow hμ).gluePoint (layerCopy hA s μ b p hp) = layerCopy hA s μ c q hq := by
  set T := Carrier.blow hμ
  refine Point.ext_val ((T.fst_gluePoint _).trans hf.symm) ?_
  rw [T.val_gluePoint (p := layerCopy hA s μ b p hp) hk]
  show (P.selfCarrier hA).blownCount μ p.1 - 1 - _ = _
  omega

end Solutions

namespace IsExchange

variable {mate : Point P.count → Point P.count} (h : P.IsExchange s μ mate (some true))
  (hs : P.IsCoorientation s)
include h

include hs

/-- Along an arc the sides are kept. -/
theorem arc_layerCopy (b : Bool) (p : Point P.count) (hp : 0 < μ p) :
    (Carrier.blow (h.solvesMatching hA)).arc (layerCopy hA s μ b p hp) =
      layerCopy hA s μ b (P.arc p) ((h.arc p).symm ▸ hp) :=
  blow_arc_layerCopy hs (h.solvesMatching hA) b p hp

/-- Seen from the other side of the edge the sides are kept. -/
theorem flip_layerCopy (b : Bool) (p : Point P.count) (hp : 0 < μ p) :
    (Carrier.blow (h.solvesMatching hA)).flipPoint (layerCopy hA s μ b p hp) =
      layerCopy hA s μ b (P.flipPoint p) ((h.flip p).symm ▸ hp) :=
  blow_flipPoint_layerCopy hs (h.solvesMatching hA) b p hp

omit hs in
/-- The gluing of the copies reverses them. -/
theorem gluePoint_layerCopy_eq (b c : Bool) (p q : Point P.count) (hp : 0 < μ p) (hq : 0 < μ q)
    (hk : C.kind p.1 = .glued) (hf : q.1 = C.glue p.1)
    (hv : (layerCopy hA s μ b p hp).2.1 + (layerCopy hA s μ c q hq).2.1 + 1 =
      (P.selfCarrier hA).blownCount μ p.1) :
    (Carrier.blow (h.solvesMatching hA)).gluePoint (layerCopy hA s μ b p hp) =
      layerCopy hA s μ c q hq :=
  blow_gluePoint_layerCopy (h.solvesMatching hA) b c p q hp hq hk hf hv

/-- Off the folds the gluing keeps the sides. -/
theorem glue_layerCopy_of_fixed (b : Bool) (p : Point P.count) (hp : 0 < μ p)
    (hk : C.kind p.1 = .glued) (hm : mate p = p) :
    (Carrier.blow (h.solvesMatching hA)).gluePoint (layerCopy hA s μ b p hp) =
      layerCopy hA s μ b (P.gluePoint p) ((h.apply_glue p hk hm).symm ▸ hp) := by
  refine h.gluePoint_layerCopy_eq b b p _ hp _ hk (P.fst_gluePoint p) ?_
  have e := h.copyStart_gluePoint hA hk (by rw [hm])
  rw [hm, if_pos rfl] at e
  rw [(layerCopy_spec b p hp).2, (layerCopy_spec b _ _).2, hs.glue p hk, h.apply_glue p hk hm]
  cases s p <;> cases b <;> simp <;> omega

/-- **At a fold** the gluing keeps the sides towards a doubled point, leads from the lower copy to
a single point and from the upper to its mate, and exchanges the sides towards a doubled mate. -/
theorem glue_layerCopy_of_fold (b : Bool) (p : Point P.count) (hp : 0 < μ p)
    (hk : C.kind p.1 = .glued) (hm : mate p ≠ p) (h₂ : μ p = 2) :
    (∀ hx : μ (P.gluePoint p) = 2,
      (Carrier.blow (h.solvesMatching hA)).gluePoint (layerCopy hA s μ b p hp) =
        layerCopy hA s μ b (P.gluePoint p) (by omega)) ∧
    (∀ hy : μ (P.gluePoint (mate p)) = 2,
      (Carrier.blow (h.solvesMatching hA)).gluePoint (layerCopy hA s μ b p hp) =
        layerCopy hA s μ (!b) (P.gluePoint (mate p)) (by omega)) ∧
    (∀ (hx : μ (P.gluePoint p) = 1) (hy : μ (P.gluePoint (mate p)) = 1),
      (Carrier.blow (h.solvesMatching hA)).gluePoint (layerCopy hA s μ b p hp) =
        if b then layerCopy hA s μ b (P.gluePoint (mate p)) (by omega)
        else layerCopy hA s μ b (P.gluePoint p) (by omega)) := by
  have hf := h.fst_mate p hk
  have hkm : C.kind (mate p).1 = .glued := by rw [hf, hk]
  have hmm := h.mate_mate p hk
  have hgk : C.kind (P.gluePoint p).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hk]
  have hadd := h.apply_add p hk hm
  have hgadd : μ (P.gluePoint p) + μ (P.gluePoint (mate p)) = 2 := by
    rw [h.add_mate_gluePoint p hk]; exact hadd
  have hgf : (P.gluePoint (mate p)).1 = C.glue p.1 := by rw [fst_gluePoint, hf]
  have hval := P.val_gluePoint hk
  have hvalm := P.val_gluePoint hkm
  have hcm : P.count (mate p).1 = P.count p.1 := congrArg P.count hf
  have := p.2.2
  have := (mate p).2.2
  rcases h.adjacent p hk hm with hup | hdown
  · -- the doubled point is the lower one
    obtain ⟨hsp, hsm⟩ := h.sign_lower p hk hup
    have e := h.copyStart_gluePoint hA hk (show p.2.1 ≤ (mate p).2.1 by omega)
    rw [if_neg hm, hadd] at e
    have e' : (P.selfCarrier hA).copyStart μ (P.gluePoint p) =
        (P.selfCarrier hA).copyStart μ (P.gluePoint (mate p)) + μ (P.gluePoint (mate p)) :=
      Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := P.gluePoint (mate p))
        (q := P.gluePoint p) (hgf.trans (P.fst_gluePoint p).symm) (by omega)
    have hsx : s (P.gluePoint p) = false := by rw [hs.glue p hk, hsp]; rfl
    have hsy : s (P.gluePoint (mate p)) = true := by rw [hs.glue _ hkm, hsm]; rfl
    refine ⟨fun hx => ?_, fun hy => ?_, fun hx hy => ?_⟩
    · refine h.gluePoint_layerCopy_eq b b p _ hp _ hk (P.fst_gluePoint p) ?_
      rw [(layerCopy_spec b p hp).2, (layerCopy_spec b _ _).2, hsp, hsx, h₂, hx]
      cases b <;> simp <;> omega
    · refine h.gluePoint_layerCopy_eq b _ p _ hp _ hk hgf ?_
      rw [(layerCopy_spec b p hp).2, (layerCopy_spec (!b) _ _).2, hsp, hsy, h₂, hy]
      cases b <;> simp <;> omega
    · cases b
      · refine h.gluePoint_layerCopy_eq false false p _ hp (by omega) hk (P.fst_gluePoint p) ?_
        rw [(layerCopy_spec false p hp).2, (layerCopy_spec false _ _).2, hsp, hsx, h₂, hx]
        simp; omega
      · refine h.gluePoint_layerCopy_eq true true p _ hp (by omega) hk hgf ?_
        rw [(layerCopy_spec true p hp).2, (layerCopy_spec true _ _).2, hsp, hsy, h₂, hy]
        simp; omega
  · -- the doubled point is the upper one
    obtain ⟨hsm, hsp⟩ := h.sign_lower (mate p) hkm (by rw [hmm]; omega)
    rw [hmm] at hsp
    have e := h.copyStart_gluePoint hA hkm (show (mate p).2.1 ≤ (mate (mate p)).2.1 by
      rw [hmm]; omega)
    rw [hmm, if_neg hm.symm] at e
    have e'' : (P.selfCarrier hA).copyStart μ p =
        (P.selfCarrier hA).copyStart μ (mate p) + μ (mate p) :=
      Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := mate p) (q := p) hf hdown
    have hc : (P.selfCarrier hA).blownCount μ (mate p).1 =
        (P.selfCarrier hA).blownCount μ p.1 := by rw [hf]
    have e' : (P.selfCarrier hA).copyStart μ (P.gluePoint (mate p)) =
        (P.selfCarrier hA).copyStart μ (P.gluePoint p) + μ (P.gluePoint p) :=
      Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := P.gluePoint p)
        (q := P.gluePoint (mate p)) ((P.fst_gluePoint p).trans hgf.symm) (by omega)
    have hsx : s (P.gluePoint p) = true := by rw [hs.glue p hk, hsp]; rfl
    have hsy : s (P.gluePoint (mate p)) = false := by rw [hs.glue _ hkm, hsm]; rfl
    refine ⟨fun hx => ?_, fun hy => ?_, fun hx hy => ?_⟩
    · refine h.gluePoint_layerCopy_eq b b p _ hp _ hk (P.fst_gluePoint p) ?_
      rw [(layerCopy_spec b p hp).2, (layerCopy_spec b _ _).2, hsp, hsx, h₂, hx]
      cases b <;> simp <;> omega
    · refine h.gluePoint_layerCopy_eq b _ p _ hp _ hk hgf ?_
      rw [(layerCopy_spec b p hp).2, (layerCopy_spec (!b) _ _).2, hsp, hsy, h₂, hy]
      cases b <;> simp <;> omega
    · cases b
      · refine h.gluePoint_layerCopy_eq false false p _ hp (by omega) hk (P.fst_gluePoint p) ?_
        rw [(layerCopy_spec false p hp).2, (layerCopy_spec false _ _).2, hsp, hsx, h₂, hx]
        simp; omega
      · refine h.gluePoint_layerCopy_eq true true p _ hp (by omega) hk hgf ?_
        rw [(layerCopy_spec true p hp).2, (layerCopy_spec true _ _).2, hsp, hsy, h₂, hy]
        simp; omega

/-- A single point at a fold has, with its mate, a doubled point, so it is joined to the layer of
one side. -/
private theorem layer_of_single {d₀ : Point P.count} (hd₀ : μ d₀ = 2)
    (hlink : ∀ (b : Bool) (p : Point P.count) (hp : μ p = 2),
      Relation.EqvGen (fun x y => y = (Carrier.blow (h.solvesMatching hA)).arc x ∨
        y = (Carrier.blow (h.solvesMatching hA)).flipPoint x ∨
        y = (Carrier.blow (h.solvesMatching hA)).gluePoint x)
        (layerCopy hA s μ b d₀ (by omega)) (layerCopy hA s μ b p (by omega)))
    (hfold : ∀ v, C.kind v.1 = .glued → mate v ≠ v → μ v = 1 → μ (P.gluePoint v) ≠ 1)
    {v : Point P.count} (hk : C.kind v.1 = .glued) (hm : mate v ≠ v) (h1 : μ v = 1) :
    let T := Carrier.blow (h.solvesMatching hA)
    let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
    (μ (P.gluePoint v) = 2 ∧
      ∀ hv : 0 < μ v, R (layerCopy hA s μ false d₀ (by omega)) (layerCopy hA s μ false v hv)) ∨
    (μ (P.gluePoint v) = 0 ∧
      ∀ hv : 0 < μ v, R (layerCopy hA s μ true d₀ (by omega)) (layerCopy hA s μ true v hv)) := by
  intro T R
  have hglue : ∀ x, R x (T.gluePoint x) := fun x => .rel _ _ (Or.inr (Or.inr rfl))
  have htr : ∀ {x y z}, R x y → R y z → R x z := fun e e' => .trans _ _ _ e e'
  have hgk : C.kind (P.gluePoint v).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hk]
  have hgm : mate (P.gluePoint v) = P.gluePoint (mate v) := h.mate_glue v hk
  have hgne : mate (P.gluePoint v) ≠ P.gluePoint v := fun e =>
    hm (P.gluePoint.injective (hgm.symm.trans e))
  have hadd := h.apply_add v hk hm
  have hgadd := h.apply_add _ hgk hgne
  have := h.le_two (P.gluePoint v)
  have := hfold v hk hm h1
  by_cases hx : μ (P.gluePoint v) = 2
  · refine Or.inl ⟨hx, fun hv => ?_⟩
    have e := (h.glue_layerCopy_of_fold (hA := hA) hs false (P.gluePoint v) (by omega) hgk hgne
      hx).2.2 (by rw [P.gluePoint_gluePoint, h1]) (by rw [hgm, P.gluePoint_gluePoint]; omega)
    simp only [Bool.false_eq_true, if_false] at e
    rw [layerCopy_congr false (P.gluePoint_gluePoint v)] at e
    exact e ▸ htr (hlink false _ hx) (hglue _)
  · refine Or.inr ⟨by omega, fun hv => ?_⟩
    have hy : μ (P.gluePoint (mate v)) = 2 := by rw [← hgm]; omega
    have hyk : C.kind (P.gluePoint (mate v)).1 = .glued := by
      rw [fst_gluePoint, C.kind_glue, h.fst_mate v hk, hk]
    have hym : mate (P.gluePoint (mate v)) = P.gluePoint v := by
      rw [← hgm, h.mate_mate _ hgk]
    have e := (h.glue_layerCopy_of_fold (hA := hA) hs true (P.gluePoint (mate v)) (by omega) hyk
      (by rw [hym, ← hgm]; exact hgne.symm) hy).2.2
      (by rw [P.gluePoint_gluePoint]; omega) (by rw [hym, P.gluePoint_gluePoint, h1])
    simp only [if_true] at e
    rw [layerCopy_congr true (show P.gluePoint (mate (P.gluePoint (mate v))) = v by
      rw [hym, P.gluePoint_gluePoint])] at e
    exact e ▸ htr (hlink true _ hy) (hglue _)

/-- Single points of one kind are kept by the steps that do not fold. -/
private theorem single_step (S : Point ((P.selfCarrier hA).blownCount μ) → Prop)
    (hS : ∀ x y, Relation.EqvGen (fun x y => y = (Carrier.blow (h.solvesMatching hA)).arc x ∨
      y = (Carrier.blow (h.solvesMatching hA)).flipPoint x ∨
      y = (Carrier.blow (h.solvesMatching hA)).gluePoint x) x y → S x → S y) :
    ∀ p, (μ p = 1 ∧ ∃ hp, S (layerCopy hA s μ false p hp)) →
      (μ (P.arc p) = 1 ∧ ∃ hp, S (layerCopy hA s μ false (P.arc p) hp)) ∧
      (μ (P.flipPoint p) = 1 ∧ ∃ hp, S (layerCopy hA s μ false (P.flipPoint p) hp)) ∧
      (C.kind p.1 = .glued → mate p = p →
        μ (P.gluePoint p) = 1 ∧ ∃ hp, S (layerCopy hA s μ false (P.gluePoint p) hp)) := by
  let T := Carrier.blow (h.solvesMatching hA)
  let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  have hglue : ∀ x, R x (T.gluePoint x) := fun x => .rel _ _ (Or.inr (Or.inr rfl))
  rintro p ⟨h1, hp, hSp⟩
  have ha : R (layerCopy hA s μ false p hp)
      (layerCopy hA s μ false (P.arc p) ((h.arc p).symm ▸ hp)) :=
    h.arc_layerCopy hs false p hp ▸ .rel _ _ (Or.inl rfl)
  have hb : R (layerCopy hA s μ false p hp)
      (layerCopy hA s μ false (P.flipPoint p) ((h.flip p).symm ▸ hp)) :=
    h.flip_layerCopy hs false p hp ▸ .rel _ _ (Or.inr (Or.inl rfl))
  refine ⟨⟨(h.arc p).trans h1, _, hS _ _ ha hSp⟩, ⟨(h.flip p).trans h1, _, hS _ _ hb hSp⟩,
    fun hk hm => ?_⟩
  have hc : R (layerCopy hA s μ false p hp)
      (layerCopy hA s μ false (P.gluePoint p) ((h.apply_glue p hk hm).symm ▸ hp)) :=
    h.glue_layerCopy_of_fixed hs false p hp hk hm ▸ hglue _
  exact ⟨(h.apply_glue p hk hm).trans h1, _, hS _ _ hc hSp⟩

/-- **An exchange is connected** when in a connected surface a point is left out, the layers of all
doubled points are joined, and a single point at a fold is never glued to another one. -/
theorem isConnected_blow (hP : P.IsConnected) {d₀ : Point P.count} (hd₀ : μ d₀ = 2)
    (hzero : ∃ q, μ q = 0)
    (hlink : ∀ (b : Bool) (p : Point P.count) (hp : μ p = 2),
      Relation.EqvGen (fun x y => y = (Carrier.blow (h.solvesMatching hA)).arc x ∨
        y = (Carrier.blow (h.solvesMatching hA)).flipPoint x ∨
        y = (Carrier.blow (h.solvesMatching hA)).gluePoint x)
        (layerCopy hA s μ b d₀ (by omega)) (layerCopy hA s μ b p (by omega)))
    (hfold : ∀ v, C.kind v.1 = .glued → mate v ≠ v → μ v = 1 → μ (P.gluePoint v) ≠ 1) :
    (Carrier.blow (h.solvesMatching hA)).IsConnected := by
  classical
  set T := Carrier.blow (h.solvesMatching hA)
  let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  have hglue : ∀ x, R x (T.gluePoint x) := fun x => .rel _ _ (Or.inr (Or.inr rfl))
  have hsymm : ∀ {x y}, R x y → R y x := fun e => .symm _ _ e
  have htr : ∀ {x y z}, R x y → R y z → R x z := fun e e' => .trans _ _ _ e e'
  let top := layerCopy hA s μ true d₀ (by omega)
  let bot := layerCopy hA s μ false d₀ (by omega)
  have hpair := fun v hk hm h1 => layer_of_single h hs hd₀ hlink hfold (v := v) hk hm h1
  have hsingle := single_step h hs (hA := hA)
  -- every single point is joined to a layer
  let W : Point P.count → Prop := fun p =>
    μ p = 1 ∧ ∃ hp, ¬ (R bot (layerCopy hA s μ false p hp) ∨ R top (layerCopy hA s μ false p hp))
  have hout : ∀ x y, R x y → ¬ (R bot x ∨ R top x) → ¬ (R bot y ∨ R top y) := fun x y e hx hy =>
    hx (hy.imp (fun e' => htr e' (hsymm e)) fun e' => htr e' (hsymm e))
  have hall : ∀ p, ¬ W p := by
    intro p hp
    refine absurd (hP.of_closed (G := W) (fun q e => (hsingle _ hout _ e).1)
      (fun q e => (hsingle _ hout _ e).2.1) (fun p e => ?_) hp d₀).1 (by omega)
    by_cases hk : C.kind p.1 = .glued
    swap
    · rwa [P.gluePoint_eq_self hk]
    by_cases hm : mate p = p
    · exact (hsingle _ hout _ e).2.2 hk hm
    obtain ⟨h1, hp, hn⟩ := e
    refine absurd ?_ hn
    rcases hpair p hk hm h1 with ⟨-, e⟩ | ⟨-, e⟩
    · exact Or.inl (e hp)
    · exact Or.inr (layerCopy_eq_of_one false true p hp h1 ▸ e hp)
  -- the two layers are joined
  have hjoin : R top bot := by
    by_contra hne
    let Z : Point P.count → Prop := fun p =>
      μ p = 2 ∨ (μ p = 1 ∧ ∃ hp, R bot (layerCopy hA s μ false p hp))
    have hcopy : ∀ x y, R x y → R bot x → R bot y := fun _ _ e e' => htr e' e
    obtain ⟨q, hq⟩ := hzero
    have harc : ∀ p, Z p → Z (P.arc p) := fun p e => e.imp ((h.arc p).trans ·)
      fun e => (hsingle _ hcopy _ e).1
    have hflip : ∀ p, Z p → Z (P.flipPoint p) := fun p e => e.imp ((h.flip p).trans ·)
      fun e => (hsingle _ hcopy _ e).2.1
    have hclosed : ∀ p, Z p → Z (P.gluePoint p) := fun p e => by
      by_cases hk : C.kind p.1 = .glued
      swap
      · rwa [P.gluePoint_eq_self hk]
      by_cases hm : mate p = p
      · exact e.imp ((h.apply_glue p hk hm).trans ·) fun e => (hsingle _ hcopy _ e).2.2 hk hm
      rcases e with h2 | ⟨h1, hp, hbot⟩
      · have hadd := h.apply_add p hk hm
        have hgadd : μ (P.gluePoint p) + μ (P.gluePoint (mate p)) = 2 := by
          rw [h.add_mate_gluePoint p hk]; exact hadd
        rcases (show μ (P.gluePoint p) = 2 ∨ μ (P.gluePoint p) = 1 ∨ μ (P.gluePoint p) = 0 by omega)
          with hx | hx | hx
        · exact Or.inl hx
        · refine Or.inr ⟨hx, by omega, ?_⟩
          have e := (h.glue_layerCopy_of_fold (hA := hA) hs false p (by omega) hk hm h2).2.2 hx
            (by omega)
          simp only [Bool.false_eq_true, if_false] at e
          exact e ▸ htr (hlink false p h2) (hglue _)
        · -- the sides change here
          have hy : μ (P.gluePoint (mate p)) = 2 := by omega
          have e := (h.glue_layerCopy_of_fold (hA := hA) hs true p (by omega) hk hm h2).2.1 hy
          simp only [Bool.not_true] at e
          exact absurd (htr (e ▸ htr (hlink true p h2) (hglue _)) (hsymm (hlink false _ hy))) hne
      · rcases hpair p hk hm h1 with ⟨hx, -⟩ | ⟨-, htop⟩
        · exact Or.inl hx
        · exact absurd (htr (htop hp) (layerCopy_eq_of_one false true p hp h1 ▸ hsymm hbot)) hne
    rcases hP.of_closed harc hflip hclosed (Or.inl hd₀ : Z d₀) q with e | e
    · omega
    · omega
  -- hence all copies are joined
  have hreach : ∀ z, R top z := by
    intro z
    obtain ⟨⟨p, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint μ).surjective z
    obtain ⟨b, hb⟩ := exists_layerCopy (s := s) (hA := hA) p c (h.le_two p)
    rw [hb]
    have := c.pos
    rcases (show μ p = 2 ∨ μ p = 1 by have := h.le_two p; omega) with h2 | h1
    · cases b
      · exact htr hjoin (hlink false p h2)
      · exact hlink true p h2
    · rw [layerCopy_eq_of_one b false p _ h1]
      by_contra hn
      exact hall p ⟨h1, c.pos, fun e => hn (e.elim (htr hjoin) id)⟩
  exact fun x y => htr (hsymm (hreach x)) (hreach y)

end IsExchange

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
