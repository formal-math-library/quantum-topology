import Canon.Other.Proofs.Lemmas.Knot.Tangle.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatWordMoves
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlatWord

/-!
# The threads of a sliced plat

Labels of the slots of a sliced plat that are one at the two ends of each edge come from values of
the four positions at the levels between the letters that are constant along the threads, as for
rational tangles. Only the two lower and the two upper slots of a crossing may be exchanged.

## Main results

* `Canon.SlicedTangle.exists_isThreaded_platWord`
-/

namespace Canon.SlicedTangle

open UnorientedVirtualTangleDiagram (IsThreaded IsBaseValue)

variable {α : Type*} {F : ℕ → Fin 4 → α}

/-- Labels kept by the pairing above a crossing are kept below it, the two points below the
crossing having those of its lower slots, and each upper slot has that of the point above it. -/
theorem respectsPairing_below_crossing (l r : List (TangleEnd Unit)) (a b : TangleEnd Unit)
    (o : Bool) (p : PartialCode [] (l ++ ([a, b] ++ r))) (v : ℕ → α)
    (h : RespectsPairing F v (p.addCrossing l r a b o)) :
    let k := firstSlot a b o
    RespectsPairing F
        (fun j => if j = l.length then F p.1 (3 - k) else
          if j = l.length + 1 then F p.1 (0 - k) else v j) p ∧
      v l.length = F p.1 (2 - k) ∧ v (l.length + 1) = F p.1 (1 - k) := by
  obtain ⟨c, sgn, m, σ⟩ := p
  intro k
  set v₀ : ℕ → α := fun j => if j = l.length then F c (3 - k) else
    if j = l.length + 1 then F c (0 - k) else v j
  set e := (sideEquiv (A := Fin (c + 1) × Fin 4) (B := Fin ([] : List (TangleEnd Unit)).length)
    l [b, a] r).trans (crossingEquiv k)
  let Λ := fun y => placeLabel (κ := Unit) F v (e.symm y)
  have hΛ : ∀ y, Λ (((σ.relabel (sideEquiv l [a, b] r).symm fun _ => rfl).sum
      (Pairing.fresh (![b.2, a.2] : Fin 2 → Bool))).1 y) = Λ y := fun y => by
    have := h (e.symm y)
    change placeLabel (κ := Unit) F v (e.symm _) = _ at this
    rwa [show e (e.symm y) = y from e.apply_symm_apply y] at this
  have hup : ∀ j : Fin 2, F c (![2, 1] j - k) = v (l.length + j.1) := fun j => by
    have := hΛ (Sum.inr (Sum.inr j))
    simp only [Λ, e, Equiv.symm_trans_apply] at this
    change placeLabel (κ := Unit) F v ((sideEquiv l [b, a] r).symm (Sum.inl (Sum.inl
      (Fin.last c, ![2, 1] j - k)))) =
        placeLabel (κ := Unit) F v ((sideEquiv l [b, a] r).symm (Sum.inr j)) at this
    rw [placeLabel_sideEquiv_symm, placeLabel_sideEquiv_symm] at this
    exact this
  refine ⟨fun x => ?_, (hup 0).symm, (hup 1).symm⟩
  have key : ∀ z, Λ (Sum.inl z) =
      placeLabel (κ := Unit) F v₀ ((sideEquiv l [a, b] r).symm z) := by
    intro z
    simp only [Λ, e, Equiv.symm_trans_apply]
    rcases z with (⟨i, q⟩ | y | y | y) | j
    · rfl
    · exact y.elim0
    · simp only [crossingEquiv, Equiv.coe_fn_symm_mk, placeLabel_sideEquiv_symm, Sum.elim_inl,
        Sum.elim_inr]
      simp [v₀, y.2.ne, (Nat.lt_succ_of_lt y.2).ne]
    · simp only [crossingEquiv, Equiv.coe_fn_symm_mk, placeLabel_sideEquiv_symm, Sum.elim_inl,
        Sum.elim_inr]
      simp [v₀, show l.length + 2 + y.1 ≠ l.length by omega,
        show l.length + 2 + y.1 ≠ l.length + 1 by omega]
    · simp only [crossingEquiv, Equiv.coe_fn_symm_mk, placeLabel_sideEquiv_symm, Sum.elim_inl,
        Sum.elim_inr]
      fin_cases j <;> simp [v₀]
  obtain ⟨z, rfl⟩ := (sideEquiv l [a, b] r).symm.surjective x
  have := hΛ (Sum.inl z)
  change Λ (Sum.inl _) = _ at this
  rw [key, key] at this
  simpa [Pairing.relabel] using this

/-- A crossing of a line of ends is a slice. -/
theorem exists_crossingAt_eq : ∀ (t : List (TangleEnd Unit)) (i : ℕ) (o : Bool), i + 1 < t.length →
    ∃ l a b r, l.length = i ∧ t = l ++ ([a, b] ++ r) ∧
      crossingAt (Coupon := NoCoupon Unit) t i o = [⟨l, .crossing a b o, r⟩]
  | [], i, o, h => by simp at h
  | [_], i, o, h => by simp at h
  | a :: b :: r, 0, o, _ => ⟨[], a, b, r, rfl, rfl, rfl⟩
  | a :: b :: r, i + 1, o, h => by
    obtain ⟨l, x, y, r', hl, ht, hc⟩ := exists_crossingAt_eq (b :: r) i o (by simpa using h)
    exact ⟨a :: l, x, y, r', by simp [hl], by simp [ht],
      by simp [crossingAt, hc, Slice.whisker]⟩

theorem addWord_crossing {t u : List (TangleEnd Unit)} {w : List (Slice Unit (NoCoupon Unit))}
    (hw : IsPath t w u) (p : PartialCode [] t) {l r : List (TangleEnd Unit)}
    {a b : TangleEnd Unit} {o : Bool} (ht : t = l ++ ([a, b] ++ r))
    (hc : w = [⟨l, .crossing a b o, r⟩]) (v : ℕ → α)
    (h : RespectsPairing F v (PartialCode.addWord w hw p)) :
    (PartialCode.addWord w hw p).1 = p.1 + 1 ∧
      (PartialCode.addWord w hw p).numFree = p.numFree ∧ ∃ k,
      RespectsPairing F (fun j => if j = l.length then F p.1 (3 - k) else
          if j = l.length + 1 then F p.1 (0 - k) else v j) p ∧
        v l.length = F p.1 (2 - k) ∧ v (l.length + 1) = F p.1 (1 - k) ∧
        k = firstSlot a b o := by
  subst hc ht
  obtain ⟨_, h₂⟩ := hw
  cases h₂
  obtain ⟨h₁, h₂, h₃⟩ := respectsPairing_below_crossing l r a b o p v h
  exact ⟨rfl, PartialCode.numFree_addCrossing l r a b o p, _, h₁, h₂, h₃, rfl⟩

/-- The slot of the tangle code at which an upper strand from the lower left is to be found
differs from that of the sliced code by a half turn of the crossing. -/
theorem exists_firstSlot_eq (a b : TangleEnd Unit) (o : Bool) :
    ∃ r : Bool, firstSlot a b o = (if o then 0 else 1) + if r then 2 else 0 := by
  obtain ⟨_, x⟩ := a
  obtain ⟨_, y⟩ := b
  cases x <;> cases y <;> cases o <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

/-- Labels kept above the crossings of a braid word are values threaded through its letters. -/
theorem exists_isThreaded_braidSlices (s : List (TangleEnd Unit)) (hs : s.length = 4) :
    ∀ (w : BraidWord 4) {t : List (TangleEnd Unit)} (hw : IsPath s (braidSlices s w) t)
      (p : PartialCode [] s), p.1 = 0 → ∀ v : ℕ → α,
      RespectsPairing F v (PartialCode.addWord (braidSlices s w) hw p) →
      (PartialCode.addWord (braidSlices s w) hw p).1 = w.length ∧
        (PartialCode.addWord (braidSlices s w) hw p).numFree = p.numFree ∧
        ∃ (r : ℕ → Bool) (u : ℕ → ℕ → α), u w.length = v ∧ RespectsPairing F (u 0) p ∧
          IsThreaded (fun k i => u k i) (fun k q => F k (q + if r k then 2 else 0)) w.reverse := by
  intro w
  induction w with
  | nil =>
    intro t hw p hp v h
    cases hw
    exact ⟨hp, rfl, fun _ => false, fun _ => v, rfl, h, fun k hk => absurd hk (by simp)⟩
  | cons l w ih =>
    intro t hw p hp v h
    obtain ⟨i, o⟩ := l
    have hw₁ := isPath_braidSlices (Coupon := NoCoupon Unit) s w
    have hw₂ : IsPath (braidEnds s w) (crossingAt (Coupon := NoCoupon Unit) (braidEnds s w) i o)
        t := by
      obtain rfl : swapAt (braidEnds s w) i = t :=
        (hw₁.append (isPath_crossingAt _ _ _)).tgt_unique hw
      exact isPath_crossingAt _ _ _
    have hsplit : PartialCode.addWord (braidSlices s ((i, o) :: w)) hw p =
        PartialCode.addWord _ hw₂ (PartialCode.addWord _ hw₁ p) :=
      PartialCode.addWord_append (braidSlices s w) _ hw₁ hw₂ p
    rw [hsplit] at h
    rw [hsplit]
    have hi : (i : ℕ) + 1 < 4 := by omega
    obtain ⟨L, a, b, R, hL, ht, hc⟩ := exists_crossingAt_eq (braidEnds s w) i o (by simp [hs, hi])
    obtain ⟨hcount, hfree, k, hres, hupl, hupr, hk⟩ := addWord_crossing hw₂ _ ht hc v h
    obtain ⟨hn, hfree', r, u, hu, hu₀, hth⟩ := ih hw₁ p hp _ hres
    refine ⟨by rw [hcount, hn, List.length_cons], hfree.trans hfree', ?_⟩
    obtain ⟨r₀, hr₀⟩ := exists_firstSlot_eq a b o
    rw [hn] at hu hupl hupr
    refine ⟨Function.update r w.length r₀, Function.update u (w.length + 1) v, by simp,
      by simpa using hu₀, fun m hm => ?_⟩
    simp only [List.reverse_cons, List.length_append, List.length_reverse, List.length_singleton]
      at hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm' | rfl
    · have := hth m (by simpa using hm')
      simpa [List.getElem_append_left (show m < w.reverse.length by simpa using hm'),
        hm'.ne, show m ≠ w.length + 1 by omega] using this
    · have e : ((i, o) :: w).reverse[w.length]'(by simp) = (i, o) := by simp
      have hdown := congrFun hu
      refine ⟨fun j hl hr => ?_, fun q => ?_⟩
      · rw [e] at hl hr
        have h₁ : (j : ℕ) ≠ L.length := fun h' => hl (Fin.ext (h'.trans hL))
        have h₂ : (j : ℕ) ≠ L.length + 1 := fun h' =>
          hr (Fin.ext (h'.trans (by rw [hL]; rfl)))
        simp [hdown, h₁, h₂]
      · rw [e]
        have hr' : ((BraidGroup.right i : Fin 4) : ℕ) = L.length + 1 := by rw [hL]; rfl
        have hl' : ((BraidGroup.left i : Fin 4) : ℕ) = L.length := by rw [hL]; rfl
        simp [hdown, hr', hl', hupl, hupr, hk, hr₀]
        clear h hres hth hu₀ hu hdown hupl hupr
        cases o <;> cases r₀ <;> fin_cases q <;> rfl

/-- Labels of the slots of a closed diagram that are kept by its edges are kept by the pairing of
its code. -/
theorem respectsPairing_of_edge (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hF : ∀ x : Fin d.linkDiagram.numCrossings × Fin 4,
      F (d.linkDiagram.edge x).1 (d.linkDiagram.edge x).2 = F x.1 x.2) (v : ℕ → α) :
    RespectsPairing F v ((PartialCode.initial []).addWord d.slices d.isPath) ∧
      ((PartialCode.initial []).addWord d.slices d.isPath).1 = d.linkDiagram.numCrossings ∧
      ((PartialCode.initial []).addWord d.slices d.isPath).numFree =
        d.linkDiagram.numFreeCircles := by
  suffices key : ∀ D : VirtualTangleDiagram _, D = d.code →
      (∀ x : Fin D.toLinkDiagram.numCrossings × Fin 4,
        F (D.toLinkDiagram.edge x).1 (D.toLinkDiagram.edge x).2 = F x.1 x.2) →
      RespectsPairing F v ((PartialCode.initial []).addWord d.slices d.isPath) ∧
        ((PartialCode.initial []).addWord d.slices d.isPath).1 = D.toLinkDiagram.numCrossings ∧
        ((PartialCode.initial []).addWord d.slices d.isPath).numFree =
          D.toLinkDiagram.numFreeCircles from
    key _ rfl hF
  intro D hD hF
  obtain ⟨p, hp⟩ : ∃ p, p = (PartialCode.initial ([] : List (TangleEnd Unit))).addWord d.slices
    d.isPath := ⟨_, rfl⟩
  obtain ⟨c, sgn, m, σ⟩ := p
  obtain rfl : D = _ := hD.trans (by rw [code, ← hp])
  rw [← hp]
  refine ⟨?_, rfl, rfl⟩
  rintro (⟨i, q⟩ | y | y)
  · have := hF (i, q)
    change F ((Equiv.sumEmpty _ (Fin 0)) (Sum.map _root_.id (stripBoundaryEquiv 0 0)
      (σ.1 (Sum.inl (i, q))))).1 ((Equiv.sumEmpty _ (Fin 0)) (Sum.map _root_.id
      (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl (i, q))))).2 = _ at this
    show placeLabel (κ := Unit) F _ (σ.1 _) = _
    revert this
    rcases σ.1 (Sum.inl (i, q)) with y | y | y <;> intro this
    · exact this
    · exact y.elim0
    · exact y.elim0
  · exact y.elim0
  · exact y.elim0

theorem addWord_platCaps {a b : TangleEnd Unit} (p : PartialCode [] (platEnds true a b))
    (x₀ : α) (h : RespectsPairing F (fun _ => x₀)
      (PartialCode.addWord (platCaps a b) (isPath_platCaps a b) p)) :
    (PartialCode.addWord (platCaps a b) (isPath_platCaps a b) p).1 = p.1 ∧
      ∃ u : ℕ → α, RespectsPairing F u p ∧ u 0 = u 3 ∧ u 1 = u 2 ∧
        ((PartialCode.addWord (platCaps a b) (isPath_platCaps a b) p).numFree = p.numFree ∨
          u 0 = x₀ ∨ u 1 = x₀) := by
  obtain ⟨γ, h₁, hγ⟩ := exists_redirect_addCap (fun _ => x₀) [] [] a _ _ h
  obtain ⟨δ, h₂, hδ⟩ := exists_redirect_addCap (fun _ => x₀) [a] [a.flip] b p _ h₁
  refine ⟨rfl, _, h₂, by simp, by simp, ?_⟩
  rcases hγ with hγ | ⟨-, hγ⟩
  · rcases hδ with hδ | ⟨-, hδ⟩
    · exact .inl (hγ.trans hδ)
    · exact .inr (.inr (by simpa using hδ))
  · exact .inr (.inl (by simpa using hγ))

theorem addWord_platCups (h : Bool) (a b : TangleEnd Unit) (v : ℕ → α)
    (hv : RespectsPairing F v
      (PartialCode.addWord (platCups h a b) (isPath_platCups h a b) (PartialCode.initial []))) :
    IsBaseValue h fun i : Fin 4 => v i := by
  cases h
  · obtain ⟨h₁, e₁⟩ := exists_redirect_addCup [a, a.flip] [] b _ v hv
    obtain ⟨-, e₀⟩ := exists_redirect_addCup [] [] a _ _ h₁
    exact ⟨by simpa using e₀.symm, by simpa using e₁.symm⟩
  · obtain ⟨h₁, e₁⟩ := exists_redirect_addCup [a] [a.flip] b _ v hv
    obtain ⟨-, e₀⟩ := exists_redirect_addCup [] [] a _ _ h₁
    exact ⟨by simpa using e₀.symm, by simpa using e₁.symm⟩

/-- Labels kept by the edges of a sliced plat are values threaded through it, and where a free
circle passes the top the value is a given one. -/
theorem exists_isThreaded_platWord {h : Bool} {w : BraidWord 4} {a b a' b' : TangleEnd Unit}
    (hp : braidEnds (platEnds h a b) w = platEnds true a' b') (F : ℕ → Fin 4 → α) (x₀ : α)
    (hF : let d : SlicedTangle Unit (NoCoupon Unit) [] [] :=
        ⟨platWord h w a b a' b', isPath_platWord hp⟩
      ∀ x : Fin d.linkDiagram.numCrossings × Fin 4,
        F (d.linkDiagram.edge x).1 (d.linkDiagram.edge x).2 = F x.1 x.2) :
    (⟨platWord h w a b a' b', isPath_platWord hp⟩ :
        SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram.numCrossings = w.length ∧
      ∃ (r : ℕ → Bool) (f : ℕ → Fin 4 → α), IsBaseValue h (f 0) ∧ IsBaseValue true (f w.length) ∧
        IsThreaded f (fun k q => F k (q + if r k then 2 else 0)) w.reverse ∧
        ((⟨platWord h w a b a' b', isPath_platWord hp⟩ :
          SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram.numFreeCircles = 0 ∨
            f w.length 0 = x₀ ∨ f w.length 1 = x₀) := by
  set d : SlicedTangle Unit (NoCoupon Unit) [] [] :=
    ⟨platWord h w a b a' b', isPath_platWord hp⟩
  obtain ⟨hres, hnum, hfr⟩ := respectsPairing_of_edge d hF fun _ => x₀
  have hmid : IsPath (platEnds h a b) (braidSlices (Coupon := NoCoupon Unit) (platEnds h a b) w)
      (platEnds true a' b') := hp ▸ isPath_braidSlices _ w
  have e : (PartialCode.initial []).addWord d.slices d.isPath =
      PartialCode.addWord (platCaps a' b') (isPath_platCaps a' b')
        (PartialCode.addWord _ hmid
          (PartialCode.addWord _ (isPath_platCups h a b) (PartialCode.initial []))) :=
    (PartialCode.addWord_append _ _ (isPath_platCups h a b)
      (hmid.append (isPath_platCaps a' b')) _).trans
        (PartialCode.addWord_append _ _ hmid (isPath_platCaps a' b') _)
  rw [e] at hres hnum hfr
  obtain ⟨hc₁, u₁, hu₁, h03, h12, hcap⟩ := addWord_platCaps _ _ hres
  have h0 : (PartialCode.addWord _ (isPath_platCups h a b) (PartialCode.initial [])).1 = 0 ∧
      (PartialCode.addWord _ (isPath_platCups h a b) (PartialCode.initial [])).numFree = 0 := by
    cases h <;> exact ⟨rfl, rfl⟩
  obtain ⟨hc₂, hf₂, r, u, hu, hu₀, hth⟩ :=
    exists_isThreaded_braidSlices _ (length_platEnds h a b) w hmid _ h0.1 _ hu₁
  refine ⟨hnum.symm.trans (hc₁.trans hc₂), r, fun k i => u k i, addWord_platCups h a b _ hu₀,
    by show u _ _ = u _ _ ∧ u _ _ = u _ _; rw [hu]; exact ⟨h03, h12⟩, hth, ?_⟩
  show _ ∨ u _ _ = _ ∨ u _ _ = _
  rw [hu]
  exact hcap.imp_left fun hh => hfr.symm.trans (hh.trans (hf₂.trans h0.2))

end Canon.SlicedTangle
