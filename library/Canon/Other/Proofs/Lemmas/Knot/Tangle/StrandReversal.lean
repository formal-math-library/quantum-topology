import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapEnds

/-!
# New colours and directions on the strands of a sliced diagram

Giving the strands of a closed sliced diagram new colours, and reversing those of chosen colours,
changes its code only by a half-turn of the slots at each crossing whose lower strand is reversed
and by the sign at each crossing of a reversed strand with one that is kept.

## Main results

* `Canon.SlicedTangle.forgetDirections_redirect`
* `Canon.SlicedTangle.linkDiagram_redirect`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

universe u u'

variable {κ : Type u} {κ' : Type u'} (g : κ → κ') (s : κ → Bool)

/-- An elementary tangle with new colours, the strands of chosen colours reversed. -/
def Generator.redirect : Generator κ (NoCoupon κ) → Generator κ' (NoCoupon κ')
  | .crossing a b o => .crossing (redirectEnd g s a) (redirectEnd g s b) o
  | .cup a => .cup (redirectEnd g s a)
  | .cap a => .cap (redirectEnd g s a)
  | .coupon box => nomatch box

/-- A slice with new colours, the strands of chosen colours reversed. -/
def Slice.redirect (x : Slice κ (NoCoupon κ)) : Slice κ' (NoCoupon κ') :=
  ⟨x.left.map (redirectEnd g s), x.gen.redirect g s, x.right.map (redirectEnd g s)⟩

theorem Slice.src_redirect (x : Slice κ (NoCoupon κ)) :
    (x.redirect g s).src = x.src.map (redirectEnd g s) := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.redirect, Slice.src, Generator.redirect, Generator.src, redirectEnd_flip]

theorem Slice.tgt_redirect (x : Slice κ (NoCoupon κ)) :
    (x.redirect g s).tgt = x.tgt.map (redirectEnd g s) := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.redirect, Slice.tgt, Generator.redirect, Generator.tgt, redirectEnd_flip]

theorem IsPath.redirect :
    ∀ {t u : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}, IsPath t w u →
      IsPath (t.map (redirectEnd g s)) (w.map (Slice.redirect g s)) (u.map (redirectEnd g s))
  | _, _, [], h => congrArg (List.map (redirectEnd g s)) h
  | _, _, x :: _, h => ⟨by rw [Slice.src_redirect, h.1],
      by rw [Slice.tgt_redirect]; exact IsPath.redirect h.2⟩

/-- A closed diagram with new colours, the strands of chosen colours reversed. -/
def redirect (d : SlicedTangle κ (NoCoupon κ) [] []) : SlicedTangle κ' (NoCoupon κ') [] [] :=
  ⟨d.slices.map (Slice.redirect g s), d.isPath.redirect g s⟩

theorem forgetDirections_redirect (d : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.redirect g s).slices.map (·.forgetDirections) = d.slices.map (·.forgetDirections) := by
  simp only [redirect, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.redirect, Generator.redirect, Slice.forgetDirections,
      Generator.forgetDirections]

theorem crossingLabels_redirect (d : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.redirect g s).crossingLabels = d.crossingLabels.map (Prod.map g g) := by
  simp only [crossingLabels, redirect, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | crossing a b o => cases o <;> rfl
  | _ => rfl

theorem colourStrands_eq_redirect (d : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.colourStrands g : SlicedTangle κ' (NoCoupon κ') [] []) =
      d.redirect g (fun _ => false) := by
  refine SlicedTangle.ext (List.map_congr_left fun x _ => ?_)
  have h : Prod.map g _root_.id = redirectEnd g fun _ => false := funext fun ⟨c, b⟩ => by
    simp [redirectEnd]
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Slice.redirect, Generator.colourStrands, Generator.redirect, h]

namespace Pairing

variable {X X' Y Y' : Type} {out : X → Bool} {out' : X' → Bool} {o : Y → Bool} {o' : Y' → Bool}

/-- Renamed pairings correspond as the pairings do. -/
theorem comm_relabel {p : Pairing out} {p' : Pairing out'} {e : Y ≃ X} {e' : Y' ≃ X'}
    {h : ∀ y, o y = out (e y)} {h' : ∀ y, o' y = out' (e' y)} {τ : X → X'} {τ' : Y → Y'}
    (hp : ∀ x, τ (p.1 x) = p'.1 (τ x)) (he : ∀ y, e' (τ' y) = τ (e y)) (y : Y) :
    τ' ((p.relabel e h).1 y) = (p'.relabel e' h').1 (τ' y) := by
  refine e'.injective ?_
  show e' (τ' (e.symm (p.1 (e y)))) = e' (e'.symm (p'.1 (e' (τ' y))))
  rw [he, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hp]

/-- The pairings left by corresponding arcs correspond, and the arcs close up together. -/
theorem comm_contract {o : X ⊕ Fin 2 → Bool} {o' : X' ⊕ Fin 2 → Bool} {p : Pairing o}
    {p' : Pairing o'} {τ : X → X'}
    (hp : ∀ x, Sum.map τ _root_.id (p.1 x) = p'.1 (Sum.map τ _root_.id x)) :
    p'.joins = p.joins ∧ ∀ x, τ (p.contractFun x) = p'.contractFun (τ x) := by
  refine ⟨?_, fun x => ?_⟩
  · have := hp (Sum.inr 0)
    simp only [Sum.map_inr, id_eq] at this
    rw [joins, joins, ← this]
    cases p.1 (Sum.inr 0) <;> rfl
  · have h₁ := hp (Sum.inl x)
    simp only [Sum.map_inl] at h₁
    rcases hx : p.1 (Sum.inl x) with y | i
    · simp [contractFun, hx, ← h₁]
    · have h₂ := hp (Sum.inr i.rev)
      simp only [Sum.map_inr, id_eq] at h₂
      rcases hi : p.1 (Sum.inr i.rev) with y | j <;> simp [contractFun, hx, hi, ← h₁, ← h₂]

end Pairing

/-- The turn of the slots at the `i`-th crossing, where the labels at the crossings are `ℓ`: a
half-turn when the lower strand is reversed. -/
def slotTurn (ℓ : List (κ × κ)) (i : ℕ) : Fin 4 :=
  match ℓ[i]? with
  | some (_, w) => if s w then 2 else 0
  | none => 0

/-- The places of a partial code sent to those of the code of the redirected word. -/
def turnPlace (ℓ : List (κ × κ)) {c : ℕ} {B : Type} {n n' : ℕ} (h : n = n') :
    (Fin c × Fin 4) ⊕ (B ⊕ Fin n) → (Fin c × Fin 4) ⊕ (B ⊕ Fin n') :=
  Sum.map (fun x => (x.1, x.2 + slotTurn s ℓ x.1.1)) (Sum.map _root_.id (Fin.cast h))

/-- Two partial codes correspond, the second one being that of the word with the strands of
chosen colours reversed. -/
def CodesMatch (ℓ : List (κ × κ)) {t : List (TangleEnd κ)} {t' : List (TangleEnd κ')}
    (p : PartialCode [] t) (p' : PartialCode [] t') : Prop :=
  ∃ (c : ℕ) (m : ℕ) (sgn sgn' : Fin c → Bool) (σ : Pairing _) (σ' : Pairing _)
    (h : t.length = t'.length),
    p = ⟨c, sgn, m, σ⟩ ∧ p' = ⟨c, sgn', m, σ'⟩ ∧ ℓ.length = c ∧
      (∀ (i : Fin c) (u w : κ), ℓ[i.1]? = some (u, w) → sgn' i = (sgn i == (s u == s w))) ∧
      ∀ x, turnPlace s ℓ h (σ.1 x) = σ'.1 (turnPlace s ℓ h x)

theorem slotTurn_append_of_lt (ℓ ℓ' : List (κ × κ)) {i : ℕ} (h : i < ℓ.length) :
    slotTurn s (ℓ ++ ℓ') i = slotTurn s ℓ i := by
  simp [slotTurn, List.getElem?_append_left h]

/-- The same places with a middle part set apart. -/
theorem sideEquiv_turnPlace (ℓ : List (κ × κ)) {c : ℕ} {B : Type} (l m r : List (TangleEnd κ))
    (m' : List (TangleEnd κ')) (hm : m.length = m'.length)
    (h : (l ++ (m ++ r)).length =
      (l.map (redirectEnd g s) ++ (m' ++ r.map (redirectEnd g s))).length)
    (x : (Fin c × Fin 4) ⊕ (B ⊕ Fin (l ++ (m ++ r)).length)) :
    sideEquiv (l.map (redirectEnd g s)) m' (r.map (redirectEnd g s)) (turnPlace s ℓ h x) =
      Sum.map (Sum.map (fun y => (y.1, y.2 + slotTurn s ℓ y.1.1))
          (Sum.map _root_.id (Sum.map (Fin.cast (by simp)) (Fin.cast (by simp)))))
        (Fin.cast hm) (sideEquiv l m r x) := by
  obtain ⟨y, rfl⟩ := (sideEquiv l m r).symm.surjective x
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  rcases y with (y | y | y | y) | y
  · rfl
  · rfl
  all_goals
    simp only [sideEquiv, turnPlace, Sum.map_inl, Sum.map_inr,
      Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm,
      Equiv.symm_symm, Equiv.sumAssoc_apply_inl_inr,
      Equiv.sumAssoc_apply_inr, Equiv.coe_refl]
    exact congrArg (fun j => Sum.inr (Sum.inr j)) (Fin.ext (by simp [splitEquiv, hm]))

theorem firstSlot_redirect (a b : TangleEnd κ) (o : Bool) :
    firstSlot a b o = firstSlot (redirectEnd g s a) (redirectEnd g s b) o +
      (if s (if o then b.1 else a.1) then 2 else 0) := by
  obtain ⟨p, x⟩ := a
  obtain ⟨q, y⟩ := b
  cases x <;> cases y <;> cases o <;> cases hp : s p <;> cases hq : s q <;>
    simp [firstSlot, redirectEnd, hp, hq]

theorem crossingIsPositive_redirect (a b : TangleEnd κ) (o : Bool) :
    crossingIsPositive (redirectEnd g s a) (redirectEnd g s b) o =
      (crossingIsPositive a b o == (s (if o then a.1 else b.1) == s (if o then b.1 else a.1))) := by
  obtain ⟨p, x⟩ := a
  obtain ⟨q, y⟩ := b
  cases x <;> cases y <;> cases o <;> cases hp : s p <;> cases hq : s q <;>
    simp [crossingIsPositive, redirectEnd, hp, hq]

variable {g s}

theorem CodesMatch.addCrossing {l r : List (TangleEnd κ)} {a b : TangleEnd κ} (o : Bool)
    {ℓ : List (κ × κ)} {p : PartialCode [] (l ++ ([a, b] ++ r))}
    {p' : PartialCode [] (l.map (redirectEnd g s) ++
      ([redirectEnd g s a, redirectEnd g s b] ++ r.map (redirectEnd g s)))}
    (hp : CodesMatch s ℓ p p') :
    CodesMatch s (ℓ ++ [if o then (a.1, b.1) else (b.1, a.1)]) (p.addCrossing l r a b o)
      (p'.addCrossing (l.map (redirectEnd g s)) (r.map (redirectEnd g s)) (redirectEnd g s a)
        (redirectEnd g s b) o) := by
  obtain ⟨c, m, sgn, sgn', σ, σ', h, rfl, rfl, hc, hsgn, hσ⟩ := hp
  set ℓ' := ℓ ++ [if o then (a.1, b.1) else (b.1, a.1)]
  refine ⟨c + 1, m, _, _, _, _, by simp, rfl, rfl, by simp [ℓ', hc], fun i u w hi => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      have hi' : (u, w) = if o then (a.1, b.1) else (b.1, a.1) := by
        simpa [ℓ', ← hc] using hi.symm
      simp only [Fin.snoc_last, crossingIsPositive_redirect]
      cases o <;> simp_all
    | cast i =>
      simp only [Fin.snoc_castSucc]
      refine hsgn i u w ?_
      simpa [ℓ', List.getElem?_append_left (show i.1 < ℓ.length by omega)] using hi
  let T : (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕
      (Fin l.length ⊕ Fin r.length)) → _ :=
    Sum.map (fun y => (y.1, y.2 + slotTurn s ℓ y.1.1))
      (Sum.map _root_.id (Sum.map (Fin.cast (l.length_map (redirectEnd g s)).symm)
        (Fin.cast (r.length_map (redirectEnd g s)).symm)))
  refine Pairing.comm_relabel (τ := Sum.map (Sum.map T _root_.id) _root_.id) (fun x => ?_) fun x => ?_
  · rcases x with z | j | j
    · refine congrArg Sum.inl ?_
      refine Pairing.comm_relabel (τ := turnPlace s ℓ h) hσ (fun y => ?_) z
      rw [Equiv.symm_apply_eq, sideEquiv_turnPlace g s ℓ l [a, b] r _ rfl h, Equiv.apply_symm_apply]
      rfl
    · rfl
    · rfl
  · simp only [Equiv.trans_apply]
    rw [sideEquiv_turnPlace g s ℓ' l [b, a] r _ rfl]
    rcases sideEquiv l [b, a] r x with (⟨i, q⟩ | y) | j
    · induction i using Fin.lastCases with
      | last =>
        have hrot : slotTurn s ℓ' c = if s (if o then b.1 else a.1) then 2 else 0 := by
          cases o <;> simp [slotTurn, ℓ', ← hc]
        simp only [Sum.map_inl, crossingEquiv, Equiv.coe_fn_mk, Fin.lastCases_last, Fin.val_last,
          hrot]
        rw [show q + (if s (if o then b.1 else a.1) then 2 else 0) +
            firstSlot (redirectEnd g s a) (redirectEnd g s b) o = q + firstSlot a b o by
          rw [firstSlot_redirect g s]; abel]
        generalize q + firstSlot a b o = k
        fin_cases k <;> rfl
      | cast i =>
        simp [crossingEquiv, T, slotTurn_append_of_lt s ℓ _ (show i.1 < ℓ.length by omega), ℓ']
    · rfl
    · rfl

theorem CodesMatch.addCup {l r : List (TangleEnd κ)} {a : TangleEnd κ}
    {ℓ : List (κ × κ)} {p : PartialCode [] (l ++ ([] ++ r))}
    {p' : PartialCode [] (l.map (redirectEnd g s) ++ ([] ++ r.map (redirectEnd g s)))}
    (hp : CodesMatch s ℓ p p') :
    CodesMatch s ℓ (p.addCup l r a)
      (p'.addCup (l.map (redirectEnd g s)) (r.map (redirectEnd g s)) (redirectEnd g s a)) := by
  obtain ⟨c, m, sgn, sgn', σ, σ', h, rfl, rfl, hc, hsgn, hσ⟩ := hp
  refine ⟨c, m, _, _, _, _, by simp, rfl, rfl, hc, hsgn, ?_⟩
  let T : (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕
      (Fin l.length ⊕ Fin r.length)) → _ :=
    Sum.map (fun y => (y.1, y.2 + slotTurn s ℓ y.1.1))
      (Sum.map _root_.id (Sum.map (Fin.cast (l.length_map (redirectEnd g s)).symm)
        (Fin.cast (r.length_map (redirectEnd g s)).symm)))
  refine Pairing.comm_relabel (τ := Sum.map T _root_.id) (fun x => ?_) fun x => ?_
  · rcases x with z | j | j
    · refine congrArg Sum.inl ?_
      refine Pairing.comm_relabel (τ := Sum.map T _root_.id) (fun y => ?_) (fun y => ?_) z
      · refine Pairing.comm_relabel (τ := turnPlace s ℓ h) hσ (fun y => ?_) y
        rw [Equiv.symm_apply_eq, sideEquiv_turnPlace g s ℓ l [] r _ rfl h, Equiv.apply_symm_apply]
        rfl
      · rfl
    · rfl
    · rfl
  · simp only [Equiv.trans_apply]
    rw [sideEquiv_turnPlace g s ℓ l [a, a.flip] r _ rfl]
    rcases sideEquiv l [a, a.flip] r x with y | j
    · rfl
    · show Sum.inr (finSumFinEquiv.symm _) = Sum.map T _root_.id (Sum.inr (finSumFinEquiv.symm j))
      rfl

theorem CodesMatch.addCap {l r : List (TangleEnd κ)} {a : TangleEnd κ}
    {ℓ : List (κ × κ)} {p : PartialCode [] (l ++ ([a, a.flip] ++ r))}
    {p' : PartialCode [] (l.map (redirectEnd g s) ++
      ([redirectEnd g s a, (redirectEnd g s a).flip] ++ r.map (redirectEnd g s)))}
    (hp : CodesMatch s ℓ p p') :
    CodesMatch s ℓ (p.addCap l r a)
      (p'.addCap (l.map (redirectEnd g s)) (r.map (redirectEnd g s)) (redirectEnd g s a)) := by
  obtain ⟨c, m, sgn, sgn', σ, σ', h, rfl, rfl, hc, hsgn, hσ⟩ := hp
  let T : (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕
      (Fin l.length ⊕ Fin r.length)) → _ :=
    Sum.map (fun y => (y.1, y.2 + slotTurn s ℓ y.1.1))
      (Sum.map _root_.id (Sum.map (Fin.cast (l.length_map (redirectEnd g s)).symm)
        (Fin.cast (r.length_map (redirectEnd g s)).symm)))
  set τ := σ.relabel (sideEquiv l [a, a.flip] r).symm fun _ => rfl
  set τ' := σ'.relabel (sideEquiv (l.map (redirectEnd g s))
    [redirectEnd g s a, (redirectEnd g s a).flip] (r.map (redirectEnd g s))).symm fun _ => rfl
  have hτ : ∀ z, Sum.map T _root_.id (τ.1 z) = τ'.1 (Sum.map T _root_.id z) := fun z => by
    refine Pairing.comm_relabel (τ := turnPlace s ℓ h) hσ (fun y => ?_) z
    rw [Equiv.symm_apply_eq, sideEquiv_turnPlace g s ℓ l [a, a.flip] r _ rfl h,
      Equiv.apply_symm_apply]
    rfl
  obtain ⟨hj, hcon⟩ := Pairing.comm_contract hτ
  refine ⟨c, m + (if τ.joins then 1 else 0), sgn, sgn', _, _, by simp, rfl,
    congrArg (fun b : Bool => (⟨c, sgn', m + (if b then 1 else 0), _⟩ : PartialCode _ _)) hj,
    hc, hsgn, ?_⟩
  · intro x
    refine Pairing.comm_relabel (τ := T) (p := τ.contract _) (p' := τ'.contract _) hcon
      (fun x => ?_) x
    simp only [Equiv.trans_apply]
    rw [sideEquiv_turnPlace g s ℓ l [] r _ rfl]
    rcases sideEquiv l [] r x with y | j
    · rfl
    · exact j.elim0

theorem CodesMatch.addWord : ∀ {t u : List (TangleEnd κ)} {t' u' : List (TangleEnd κ')}
    (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
    (h' : IsPath t' (w.map (Slice.redirect g s)) u') {ℓ : List (κ × κ)} {p : PartialCode [] t}
    {p' : PartialCode [] t'}, CodesMatch s ℓ p p' →
    CodesMatch s (ℓ ++ w.filterMap Slice.crossingLabels) (PartialCode.addWord w h p)
      (PartialCode.addWord _ h' p')
  | _, _, _, _, [], h, h', _, _, _, hp => by
    cases h
    cases h'
    rw [List.filterMap_nil, List.append_nil]
    exact hp
  | _, _, t', _, ⟨l, x, r⟩ :: w, h, h', ℓ, _, p', hp => by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₁', h₂'⟩ := h'
    cases h₁
    cases x with
    | crossing a b o =>
      cases h₁'
      have := CodesMatch.addWord w h₂ h₂' (hp.addCrossing o)
      rw [List.append_assoc] at this
      exact this
    | cup a =>
      cases h₁'
      exact CodesMatch.addWord w h₂ h₂' hp.addCup
    | cap a =>
      cases h₁'
      exact CodesMatch.addWord w h₂ h₂' hp.addCap
    | coupon box => exact nomatch box

variable (g s)

/-- The code of a closed diagram with new colours and the strands of chosen colours reversed:
the signs change where exactly one of the strands at a crossing is reversed, and the slots make
a half-turn where the lower one is. -/
theorem linkDiagram_redirect (d : SlicedTangle κ (NoCoupon κ) [] [])
    (over under : Fin d.linkDiagram.numCrossings → κ)
    (hlab : ∀ c, d.crossingLabels[c.1]? = some (over c, under c)) :
    ∃ e : Fin d.linkDiagram.numCrossings ≃ Fin (d.redirect g s).linkDiagram.numCrossings,
      (∀ c, (e c).1 = c.1) ∧
      d.linkDiagram.numFreeCircles = (d.redirect g s).linkDiagram.numFreeCircles ∧
      (∀ c, (d.redirect g s).linkDiagram.isPositive (e c) =
        (d.linkDiagram.isPositive c == (s (over c) == s (under c)))) ∧
      ∀ x, (d.redirect g s).linkDiagram.edge (e x.1, x.2 + if s (under x.1) then 2 else 0) =
        (e (d.linkDiagram.edge x).1,
          (d.linkDiagram.edge x).2 + if s (under (d.linkDiagram.edge x).1) then 2 else 0) := by
  have h₀ : CodesMatch s ([] : List (κ × κ)) (PartialCode.initial ([] : List (TangleEnd κ)))
      (PartialCode.initial ([] : List (TangleEnd κ'))) :=
    ⟨0, 0, _, _, _, _, rfl, rfl, rfl, rfl, fun i => i.elim0, fun x => by
      rcases x with ⟨i, -⟩ | i | i <;> exact i.elim0⟩
  have hm : CodesMatch s d.crossingLabels
      ((PartialCode.initial ([] : List (TangleEnd κ))).addWord d.slices d.isPath)
      ((PartialCode.initial ([] : List (TangleEnd κ'))).addWord (d.redirect g s).slices
        (d.redirect g s).isPath) := by
    have := h₀.addWord (g := g) d.slices d.isPath (d.redirect g s).isPath
    rwa [List.nil_append] at this
  suffices key : ∀ D D' : VirtualTangleDiagram _, D = d.code → D' = (d.redirect g s).code →
      ∀ over under : Fin D.toLinkDiagram.numCrossings → κ,
      (∀ c, d.crossingLabels[c.1]? = some (over c, under c)) →
      ∃ e : Fin D.toLinkDiagram.numCrossings ≃ Fin D'.toLinkDiagram.numCrossings,
        (∀ c, (e c).1 = c.1) ∧
        D.toLinkDiagram.numFreeCircles = D'.toLinkDiagram.numFreeCircles ∧
        (∀ c, D'.toLinkDiagram.isPositive (e c) =
          (D.toLinkDiagram.isPositive c == (s (over c) == s (under c)))) ∧
        ∀ x, D'.toLinkDiagram.edge (e x.1, x.2 + if s (under x.1) then 2 else 0) =
          (e (D.toLinkDiagram.edge x).1,
            (D.toLinkDiagram.edge x).2 + if s (under (D.toLinkDiagram.edge x).1) then 2 else 0) from
    key _ _ rfl rfl over under hlab
  intro D D' hD hD' over under hlab
  obtain ⟨c, m, sgn, sgn', σ, σ', _, hp, hp', -, hsgn, hσ⟩ := hm
  obtain rfl : D = _ := hD.trans (by rw [code, hp])
  obtain rfl : D' = _ := hD'.trans (by rw [code, hp'])
  refine ⟨Equiv.refl (Fin c), fun _ => rfl, rfl, fun i => hsgn i _ _ (hlab i), fun x => ?_⟩
  have hturn : ∀ y : Fin c, slotTurn s d.crossingLabels y.1 = if s (under y) then 2 else 0 :=
    fun y => by simp [slotTurn, hlab y]
  have hx : σ'.1 (Sum.inl (x.1, x.2 + if s (under x.1) then 2 else 0)) =
      turnPlace s d.crossingLabels rfl (σ.1 (Sum.inl x)) :=
    (congrArg (fun q => σ'.1 (Sum.inl (x.1, x.2 + q))) (hturn x.1).symm).trans
      (hσ (Sum.inl x)).symm
  show (Equiv.sumEmpty _ (Fin 0)) (Sum.map _root_.id (stripBoundaryEquiv 0 0)
      (σ'.1 (Sum.inl (x.1, x.2 + if s (under x.1) then 2 else 0)))) =
    (fun y : Fin c × Fin 4 => (y.1, y.2 + if s (under y.1) then 2 else 0))
      ((Equiv.sumEmpty _ (Fin 0)) (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x))))
  rw [hx]
  rcases σ.1 (Sum.inl x) with y | y | y
  · exact Prod.ext rfl (congrArg (y.2 + ·) (hturn y.1))
  · exact y.elim0
  · exact y.elim0

end SlicedTangle

end Canon
