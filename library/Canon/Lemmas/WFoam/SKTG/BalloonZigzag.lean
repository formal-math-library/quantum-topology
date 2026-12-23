import Canon.Lemmas.WFoam.SKTG.Intertwine
import Canon.Lemmas.WFoam.SKTG.BalloonFoam
import Canon.Lemmas.WFoam.SKTG.BubbleValue

/-!
# The zigzag that ties the balloon to the noose

Stick a noose and a balloon, each with a bubble in its loop, onto a strand, insert the right
associator between the two new vertices and unzip four times: the result is a strand with two
bubbles, one of them switched. So two families that intertwine the operations and agree below a
degree, and in it on the other generators, differ on the balloon in the kernel of the composite
of these operations.

## Main results

* `WFoamB.SKTG.zigzagMap_sub_balloon`: the composite kills the difference on the balloon.
-/

namespace WFoamB

open Diagram

namespace SKTG

/-! ### Values on the graphs of planar diagrams -/

section values

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F G : ∀ α, sKTG.Obj α → ℕ → W} {m : ℕ}

/-- The difference of two families on the graph of a planar diagram. -/
def gap (F G : ∀ α, sKTG.Obj α → ℕ → W) (m : ℕ) (d : Diagram Bool) (hd : IsDiagram d) : W :=
  F _ (ofDiagram d hd).2 m - G _ (ofDiagram d hd).2 m

omit [AddCommGroup W] in
/-- The value on a graph is the value on the graph of a planar diagram of its class. -/
theorem apply_eq_ofDiagram (F : ∀ α, sKTG.Obj α → ℕ → W) {α : sKTGSig.Kind} (x : sKTG.Obj α)
    {d : Diagram Bool} (hd : IsDiagram d) (h : x.1 = Quot.mk _ d) (m : ℕ) :
    F α x m = F _ (ofDiagram d hd).2 m := by
  obtain rfl : α = (ofDiagram d hd).1 :=
    Subtype.ext (x.2.2.symm.trans (congrArg Class.skeleton h))
  rw [show x = (ofDiagram d hd).2 from Subtype.ext h]

/-- The gap depends only on the knotted graph. -/
theorem gap_congr {d d' : Diagram Bool} (hd : IsDiagram d) (hd' : IsDiagram d')
    (h : Isotopic d d') : gap F G m d hd = gap F G m d' hd' := by
  have e : (Quot.mk _ d : Class) = Quot.mk _ d' := Quot.sound h
  unfold gap
  rw [apply_eq_ofDiagram F (ofDiagram d hd).2 hd' e, apply_eq_ofDiagram G (ofDiagram d hd).2 hd' e]

/-- An operation with two inputs applies to the kinds of planar diagrams whose skeleta fit it. -/
theorem applies_ofDiagram {j : Op₂} {d e : Diagram Bool} (hd : IsDiagram d) (he : IsDiagram e)
    (h : Fits j (d.skeleton : Diagram Unit) (e.skeleton : Diagram Unit)) :
    Applies j (ofDiagram d hd).1 (ofDiagram e he).1 :=
  ⟨d.skeleton, e.skeleton, isGraph_skeleton hd.1, isGraph_skeleton he.1, h,
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq hd.1)).symm,
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq he.1)).symm⟩

/-- The gap after an operation with one input. -/
theorem gap_unary (hF : Intertwines U B F m) (hG : Intertwines U B G m) (i : Op₁)
    {d c : Diagram Bool} (hd : IsDiagram d) (hc : IsDiagram c)
    (h : gaussUnary i d = c) :
    gap F G m c hc = U (i, (ofDiagram d hd).1) (gap F G m d hd) := by
  let β : Op₁ × Kind := (i, (ofDiagram d hd).1)
  let x : sKTG.Obj (sKTGSig.cod (Sum.inl β)) :=
    sKTG.op (Sum.inl β) (fun l => match l with | ⟨0, _⟩ => (ofDiagram d hd).2)
  have e : x.1 = Quot.mk _ c := congrArg (Quot.mk _) h
  rw [gap, gap, map_sub, ← apply_eq_ofDiagram F x hc e, ← apply_eq_ofDiagram G x hc e]
  exact congrArg₂ (· - ·) (hF.unary β _) (hG.unary β _)

variable (hF : Intertwines U B F m) (hG : Intertwines U B G m)
  (hlt : ∀ l < m, ∀ α x, F α x l = G α x l)

include hlt in
/-- Families that agree below a degree and in it on a graph agree there up to that degree. -/
theorem eq_of_gap_eq_zero {d : Diagram Bool} {hd : IsDiagram d} (h : gap F G m d hd = 0) {l : ℕ}
    (hl : l ≤ m) : F _ (ofDiagram d hd).2 l = G _ (ofDiagram d hd).2 l := by
  rcases hl.lt_or_eq with hl | rfl
  exacts [hlt l hl _ _, sub_eq_zero.1 h]

include hF hG hlt in
/-- The gap after an operation with two inputs whose second input has none. -/
theorem gap_binary_left (j : Op₂) {a b c : Diagram Bool} (ha : IsDiagram a) (hb : IsDiagram b)
    (hc : IsDiagram c) (hf : Fits j (a.skeleton : Diagram Unit) (b.skeleton : Diagram Unit))
    (h : glue j a b = c)
    (h0 : gap F G m b hb = 0) :
    gap F G m c hc = B ⟨(j, (ofDiagram a ha).1, (ofDiagram b hb).1), applies_ofDiagram ha hb hf⟩
      (gap F G m a ha) (G _ (ofDiagram b hb).2 0) := by
  let i : Sym₂ := ⟨(j, (ofDiagram a ha).1, (ofDiagram b hb).1), applies_ofDiagram ha hb hf⟩
  let x : sKTG.Obj (sKTGSig.cod (Sum.inr i)) := sKTG.op (Sum.inr i)
    (fun l => match l with | ⟨0, _⟩ => (ofDiagram a ha).2 | ⟨1, _⟩ => (ofDiagram b hb).2)
  have e : x.1 = Quot.mk _ c :=
    (Class.binary_mk j ha hb).trans (congrArg (Quot.mk _) h)
  rw [gap, ← apply_eq_ofDiagram F x hc e, ← apply_eq_ofDiagram G x hc e, hF.binary i _,
    hG.binary i _, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single (m, 0) (fun t ht hne => ?_) (by simp)).trans ?_
  · have ht' := Finset.mem_antidiagonal.1 ht
    have h1 : t.1 < m := by
      by_contra hn
      exact hne (Prod.ext (show t.1 = m by omega) (show t.2 = 0 by omega))
    show B i (F _ (ofDiagram a ha).2 t.1) (F _ (ofDiagram b hb).2 t.2) -
      B i (G _ (ofDiagram a ha).2 t.1) (G _ (ofDiagram b hb).2 t.2) = 0
    rw [hlt t.1 h1 _ _, eq_of_gap_eq_zero hlt h0 (show t.2 ≤ m by omega), sub_self]
  · show B i (F _ (ofDiagram a ha).2 m) (F _ (ofDiagram b hb).2 0) -
      B i (G _ (ofDiagram a ha).2 m) (G _ (ofDiagram b hb).2 0) = _
    rw [eq_of_gap_eq_zero hlt h0 (Nat.zero_le m), gap, map_sub, LinearMap.sub_apply]

include hF hG hlt in
/-- The gap after an operation with two inputs whose first input has none. -/
theorem gap_binary_right (j : Op₂) {a b c : Diagram Bool} (ha : IsDiagram a) (hb : IsDiagram b)
    (hc : IsDiagram c) (hf : Fits j (a.skeleton : Diagram Unit) (b.skeleton : Diagram Unit))
    (h : glue j a b = c)
    (h0 : gap F G m a ha = 0) :
    gap F G m c hc = B ⟨(j, (ofDiagram a ha).1, (ofDiagram b hb).1), applies_ofDiagram ha hb hf⟩
      (G _ (ofDiagram a ha).2 0) (gap F G m b hb) := by
  let i : Sym₂ := ⟨(j, (ofDiagram a ha).1, (ofDiagram b hb).1), applies_ofDiagram ha hb hf⟩
  let x : sKTG.Obj (sKTGSig.cod (Sum.inr i)) := sKTG.op (Sum.inr i)
    (fun l => match l with | ⟨0, _⟩ => (ofDiagram a ha).2 | ⟨1, _⟩ => (ofDiagram b hb).2)
  have e : x.1 = Quot.mk _ c :=
    (Class.binary_mk j ha hb).trans (congrArg (Quot.mk _) h)
  rw [gap, ← apply_eq_ofDiagram F x hc e, ← apply_eq_ofDiagram G x hc e, hF.binary i _,
    hG.binary i _, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single (0, m) (fun t ht hne => ?_) (by simp)).trans ?_
  · have ht' := Finset.mem_antidiagonal.1 ht
    have h1 : t.2 < m := by
      by_contra hn
      exact hne (Prod.ext (show t.1 = 0 by omega) (show t.2 = m by omega))
    show B i (F _ (ofDiagram a ha).2 t.1) (F _ (ofDiagram b hb).2 t.2) -
      B i (G _ (ofDiagram a ha).2 t.1) (G _ (ofDiagram b hb).2 t.2) = 0
    rw [hlt t.2 h1 _ _, eq_of_gap_eq_zero hlt h0 (show t.1 ≤ m by omega), sub_self]
  · show B i (F _ (ofDiagram a ha).2 0) (F _ (ofDiagram b hb).2 m) -
      B i (G _ (ofDiagram a ha).2 0) (G _ (ofDiagram b hb).2 m) = _
    rw [eq_of_gap_eq_zero hlt h0 (Nat.zero_le m), gap, map_sub]

end values

/-! ### The zigzag -/

/-- The bare strand. -/
def strandDiagram : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- The switch of the edge at an end, on diagrams. -/
def switchAt (e : End) (d : Diagram Bool) : Diagram Bool :=
  gaussUnary (Sum.inl (Sum.inl e)) d

/-- The bubble inserted into the edge at an end, on diagrams. -/
def bubbleAt (e : End) (d : Diagram Bool) : Diagram Bool :=
  glue (Sum.inl (Sum.inl e)) d bubbleDiagram

/-- The noose with a bubble in its loop, half of it switched. -/
def nooseBubble : Diagram Bool :=
  switchAt (End.leg 0 1) (bubbleAt (End.leg 0 1) nooseDiagram)

/-- The balloon with a bubble in its loop, half of it switched. -/
def balloonBubble : Diagram Bool :=
  switchAt (End.leg 0 2) (bubbleAt (End.leg 0 1) balloonDiagram)

/-- The noose with its bubble stuck on a strand from the left. -/
def stuckNoose : Diagram Bool :=
  switchAt (End.tangle 0) (switchAt (End.tangle 1)
    (glue (Sum.inr (Sum.inr (Sum.inl (End.tangle 1), false)))
      (switchAt (End.tangle 0) strandDiagram) nooseBubble))

/-- The two loops stuck on one strand. -/
def stuckBoth : Diagram Bool :=
  glue (Sum.inr (Sum.inr (Sum.inl (End.leg 3 0), false))) stuckNoose balloonBubble

/-- The two loops on one strand with the right associator between them. -/
def zigzag₀ : Diagram Bool :=
  glue (Sum.inl (Sum.inl (End.leg 3 0))) stuckBoth associatorDiagram

/-- The zigzag after one unzip. -/
def zigzag₁ : Diagram Bool :=
  gaussUnary (Sum.inr (End.leg 3 0)) zigzag₀

/-- The zigzag after two unzips. -/
def zigzag₂ : Diagram Bool :=
  gaussUnary (Sum.inr (End.leg 9 0)) zigzag₁

/-- The zigzag after three unzips. -/
def zigzag₃ : Diagram Bool :=
  gaussUnary (Sum.inr (End.leg 0 0)) zigzag₂

/-- The zigzag after four unzips. -/
def zigzag₄ : Diagram Bool :=
  gaussUnary (Sum.inr (End.leg 5 0)) zigzag₃

theorem isDiagram_strandDiagram : IsDiagram strandDiagram := by decide

theorem isDiagram_bubbleDiagram : IsDiagram (bubbleDiagram : Diagram Bool) := by decide

theorem isDiagram_balloonDiagram : IsDiagram (balloonDiagram : Diagram Bool) := by decide

theorem isDiagram_balloonBubble : IsDiagram balloonBubble := by decide

theorem isDiagram_stuckNoose : IsDiagram stuckNoose := by decide

theorem isDiagram_stuckBoth : IsDiagram stuckBoth := by decide +kernel

theorem isDiagram_zigzag₀ : IsDiagram zigzag₀ := by decide +kernel

theorem isDiagram_zigzag₁ : IsDiagram zigzag₁ := by decide +kernel

theorem isDiagram_zigzag₂ : IsDiagram zigzag₂ := by decide +kernel

theorem isDiagram_zigzag₃ : IsDiagram zigzag₃ := by decide +kernel

theorem isDiagram_zigzag₄ : IsDiagram zigzag₄ := by decide +kernel

theorem isDiagram_bubbleAt_balloon : IsDiagram (bubbleAt (End.leg 0 1) balloonDiagram) := by
  decide

/-- The symbol of the insertion of the bubble into the loop of the balloon. -/
def bubbleSym : Sym₂ :=
  ⟨(Sum.inl (Sum.inl (End.leg 0 1)), (ofDiagram _ isDiagram_balloonDiagram).1,
      (ofDiagram _ isDiagram_bubbleDiagram).1),
    applies_ofDiagram (by decide) (by decide) (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩)⟩

/-- The symbol of the stick-on of the balloon with its bubble next to the noose. -/
def stickSym : Sym₂ :=
  ⟨(Sum.inr (Sum.inr (Sum.inl (End.leg 3 0), false)), (ofDiagram _ isDiagram_stuckNoose).1,
      (ofDiagram _ isDiagram_balloonBubble).1),
    applies_ofDiagram isDiagram_stuckNoose isDiagram_balloonBubble
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩)⟩

/-- The symbol of the insertion of the right associator between the two loops. -/
def associatorSym : Sym₂ :=
  ⟨(Sum.inl (Sum.inl (End.leg 3 0)), (ofDiagram _ isDiagram_stuckBoth).1,
      (ofDiagram _ isDiagram_associatorDiagram).1),
    applies_ofDiagram isDiagram_stuckBoth isDiagram_associatorDiagram
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩)⟩

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- The composite of the operations of the zigzag from the balloon on, with the values of degree
zero of the family `G` on the other inputs. -/
def zigzagMap (U : Op₁ × Kind → W →ₗ[K] W) (B : Sym₂ → W →ₗ[K] W →ₗ[K] W)
    (G : ∀ α, sKTG.Obj α → ℕ → W) : W →ₗ[K] W :=
  U (Sum.inr (End.leg 5 0), (ofDiagram _ isDiagram_zigzag₃).1) ∘ₗ
  U (Sum.inr (End.leg 0 0), (ofDiagram _ isDiagram_zigzag₂).1) ∘ₗ
  U (Sum.inr (End.leg 9 0), (ofDiagram _ isDiagram_zigzag₁).1) ∘ₗ
  U (Sum.inr (End.leg 3 0), (ofDiagram _ isDiagram_zigzag₀).1) ∘ₗ
  (B associatorSym).flip (G _ (ofDiagram _ isDiagram_associatorDiagram).2 0) ∘ₗ
  B stickSym (G _ (ofDiagram _ isDiagram_stuckNoose).2 0) ∘ₗ
  U (Sum.inl (Sum.inl (End.leg 0 2)), (ofDiagram _ isDiagram_bubbleAt_balloon).1) ∘ₗ
  (B bubbleSym).flip (G _ (ofDiagram _ isDiagram_bubbleDiagram).2 0)

variable {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F G : ∀ α, sKTG.Obj α → ℕ → W} {m : ℕ}

/-- **The zigzag kills the difference on the balloon** of two families that intertwine the
operations and agree below a degree, and in it on the strand, the bubble, the noose and the
right associator. -/
theorem zigzagMap_sub_balloon (hF : Intertwines U B F m) (hG : Intertwines U B G m)
    (hlt : ∀ l < m, ∀ α x, F α x l = G α x l)
    (hs : gap F G m strandDiagram isDiagram_strandDiagram = 0)
    (hb : gap F G m bubbleDiagram isDiagram_bubbleDiagram = 0)
    (hn : gap F G m nooseDiagram isDiagram_nooseDiagram = 0)
    (ha : gap F G m associatorDiagram isDiagram_associatorDiagram = 0) :
    zigzagMap U B G (gap F G m balloonDiagram isDiagram_balloonDiagram) = 0 := by
  have hu : ∀ {i : Op₁} {d c : Diagram Bool} (hd : IsDiagram d) (hc : IsDiagram c),
      gaussUnary i d = c → gap F G m d hd = 0 → gap F G m c hc = 0 :=
    fun hd hc h h0 => by rw [gap_unary hF hG _ hd hc h, h0, map_zero]
  have hl : ∀ {j : Op₂} {a b c : Diagram Bool} (hA : IsDiagram a) (hB : IsDiagram b)
      (hc : IsDiagram c), Fits j (a.skeleton : Diagram Unit) (b.skeleton : Diagram Unit) →
        glue j a b = c →
      gap F G m a hA = 0 → gap F G m b hB = 0 → gap F G m c hc = 0 :=
    fun hA hB hc hf h h0 h1 => by
      rw [gap_binary_left hF hG hlt _ hA hB hc hf h h1, h0, map_zero, LinearMap.zero_apply]
  have hS : gap F G m (switchAt (End.tangle 0) strandDiagram) (by decide) = 0 :=
    hu (i := Sum.inl (Sum.inl (End.tangle 0))) isDiagram_strandDiagram _ (by decide) hs
  have hA : gap F G m (bubbleAt (End.leg 0 1) nooseDiagram) (by decide) = 0 :=
    hl (j := Sum.inl (Sum.inl (End.leg 0 1))) isDiagram_nooseDiagram isDiagram_bubbleDiagram _
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide) hn hb
  have hN : gap F G m nooseBubble (by decide) = 0 :=
    hu (i := Sum.inl (Sum.inl (End.leg 0 1))) _ _ (by decide) hA
  have hT₁ : gap F G m (glue (Sum.inr (Sum.inr (Sum.inl (End.tangle 1), false)))
      (switchAt (End.tangle 0) strandDiagram) nooseBubble) (by decide) = 0 :=
    hl (j := Sum.inr (Sum.inr (Sum.inl (End.tangle 1), false))) _ _ _
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide) hS hN
  have hT₂ : gap F G m (switchAt (End.tangle 1)
      (glue (Sum.inr (Sum.inr (Sum.inl (End.tangle 1), false)))
        (switchAt (End.tangle 0) strandDiagram) nooseBubble)) (by decide) = 0 :=
    hu (i := Sum.inl (Sum.inl (End.tangle 1))) _ _ (by decide) hT₁
  have hT : gap F G m stuckNoose isDiagram_stuckNoose = 0 :=
    hu (i := Sum.inl (Sum.inl (End.tangle 0))) _ _ (by decide) hT₂
  -- the strand with two bubbles that the unzips end in
  have hR₁ : gap F G m (bubbleAt (End.tangle 1) (switchAt (End.tangle 0) strandDiagram))
      (by decide) = 0 :=
    hl (j := Sum.inl (Sum.inl (End.tangle 1))) _ isDiagram_bubbleDiagram _
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide) hS hb
  have hR₂ : gap F G m (switchAt (End.tangle 1) (bubbleAt (End.tangle 1)
      (switchAt (End.tangle 0) strandDiagram))) (by decide) = 0 :=
    hu (i := Sum.inl (Sum.inl (End.tangle 1))) _ _ (by decide) hR₁
  have hR₃ : gap F G m (switchAt (End.tangle 0) (switchAt (End.tangle 1) (bubbleAt (End.tangle 1)
      (switchAt (End.tangle 0) strandDiagram)))) (by decide) = 0 :=
    hu (i := Sum.inl (Sum.inl (End.tangle 0))) _ _ (by decide) hR₂
  have hR₄ : gap F G m (bubbleAt (End.tangle 0) (switchAt (End.tangle 0) (switchAt (End.tangle 1)
      (bubbleAt (End.tangle 1) (switchAt (End.tangle 0) strandDiagram))))) (by decide) = 0 :=
    hl (j := Sum.inl (Sum.inl (End.tangle 0))) _ isDiagram_bubbleDiagram _
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide) hR₃ hb
  have hR : gap F G m (switchAt (End.leg 3 0) (bubbleAt (End.tangle 0) (switchAt (End.tangle 0)
      (switchAt (End.tangle 1) (bubbleAt (End.tangle 1)
        (switchAt (End.tangle 0) strandDiagram)))))) (by decide) = 0 :=
    hu (i := Sum.inl (Sum.inl (End.leg 3 0))) _ _ (by decide) hR₄
  rw [gap_congr (d' := zigzag₄) _ isDiagram_zigzag₄
      (Relation.EqvGen.rel _ _ (by decide)),
    gap_unary hF hG (Sum.inr (End.leg 5 0)) isDiagram_zigzag₃ _ (by decide),
    gap_unary hF hG (Sum.inr (End.leg 0 0)) isDiagram_zigzag₂ _ (by decide),
    gap_unary hF hG (Sum.inr (End.leg 9 0)) isDiagram_zigzag₁ _ (by decide),
    gap_unary hF hG (Sum.inr (End.leg 3 0)) isDiagram_zigzag₀ _ (by decide),
    gap_binary_left hF hG hlt (Sum.inl (Sum.inl (End.leg 3 0))) isDiagram_stuckBoth
      isDiagram_associatorDiagram _ (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide)
      ha,
    gap_binary_right hF hG hlt (Sum.inr (Sum.inr (Sum.inl (End.leg 3 0), false)))
      isDiagram_stuckNoose isDiagram_balloonBubble _
      (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide) hT,
    gap_unary hF hG (Sum.inl (Sum.inl (End.leg 0 2))) isDiagram_bubbleAt_balloon _ (by decide),
    gap_binary_left hF hG hlt (Sum.inl (Sum.inl (End.leg 0 1))) isDiagram_balloonDiagram
      isDiagram_bubbleDiagram _ (show (_ : Prop) ∧ _ from ⟨by decide, by decide⟩) (by decide)
      hb] at hR
  simpa only [zigzagMap, bubbleSym, stickSym, associatorSym, LinearMap.comp_apply,
    LinearMap.flip_apply] using hR

end SKTG

end WFoamB
