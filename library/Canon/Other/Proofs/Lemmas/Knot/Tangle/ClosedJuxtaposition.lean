import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins

/-!
# One closed sliced diagram above another

The code of a closed sliced diagram put above another is the split union of the two codes: every
slice of the upper word acts on the joins of its own places as it does on an empty line below.

## Main results

* `Canon.LinkDiagram.IsIso.disjointUnion`: split unions respect the sameness of codes.
* `Canon.SlicedTangle.linkDiagram_comp_isIso_disjointUnion`
-/

namespace Canon

/-- Split unions of the same codes are the same. -/
theorem LinkDiagram.IsIso.disjointUnion {D D' E E' : LinkDiagram} (h : D.IsIso D')
    (h' : E.IsIso E') : (D.disjointUnion E).IsIso (D'.disjointUnion E') := by
  obtain ⟨hf, e, hs, he⟩ := h
  obtain ⟨hf', e', hs', he'⟩ := h'
  refine ⟨congrArg₂ (· + ·) hf hf', (finSumFinEquiv.symm.trans (e.sumCongr e')).trans
    finSumFinEquiv, fun c => ?_, fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
    show Sum.elim D'.isPositive E'.isPositive (finSumFinEquiv.symm (finSumFinEquiv
        (e.sumCongr e' (finSumFinEquiv.symm (finSumFinEquiv c))))) =
      Sum.elim D.isPositive E.isPositive (finSumFinEquiv.symm (finSumFinEquiv c))
    rcases c with c | c <;> simp [hs, hs']
  · obtain ⟨z, rfl⟩ := (D.sumSlots E.toUnorientedDiagram).surjective x
    have hmap : ∀ w,
        Prod.map ((finSumFinEquiv.symm.trans (e.sumCongr e')).trans finSumFinEquiv) id
        (D.sumSlots E.toUnorientedDiagram w) = D'.sumSlots E'.toUnorientedDiagram
          (Sum.map (Prod.map e id) (Prod.map e' id) w) := by
      rintro (⟨c, q⟩ | ⟨c, q⟩) <;> simp [UnorientedDiagram.sumSlots]
    have hedge : ∀ (A B : LinkDiagram) (w), (A.disjointUnion B).edge
        (A.sumSlots B.toUnorientedDiagram w) =
          A.sumSlots B.toUnorientedDiagram (Sum.map A.edge B.edge w) := fun A B w =>
      congrArg (fun w => A.sumSlots B.toUnorientedDiagram (A.edge.sumCongr B.edge w))
        (Equiv.symm_apply_apply _ w)
    erw [hedge D E z, hmap, hmap, hedge D' E']
    rcases z with z | z <;> simp only [Sum.map_inl, Sum.map_inr, he, he'] <;> rfl

namespace SlicedTangle

universe u

variable {κ : Type u}

namespace PartialCode

/-- The places of a code that has `n` crossings below it. -/
def slotShift (n : ℕ) : Place → Place := Sum.map (fun x => (n + x.1, x.2)) _root_.id

@[simp] theorem slotShift_inr (n j : ℕ) : slotShift n (.inr j) = .inr j := rfl

theorem slotShift_cupShift (n l : ℕ) (x : Place) :
    slotShift n (cupShift l x) = cupShift l (slotShift n x) := by
  rcases x with x | x <;> rfl

theorem slotShift_capShift (n l : ℕ) (x : Place) :
    slotShift n (capShift l x) = capShift l (slotShift n x) := by
  rcases x with x | x <;> rfl

theorem slotShift_crossingShift (n l c : ℕ) (k : Fin 4) (x : Place) :
    slotShift n (crossingShift l c k x) = crossingShift l (n + c) k (slotShift n x) := by
  rcases x with x | x
  · rfl
  · simp only [crossingShift, slotShift_inr]
    split_ifs <;> rfl

theorem slotShift_eq_inr {n j : ℕ} {x : Place} : slotShift n x = .inr j ↔ x = .inr j := by
  rcases x with x | x <;> simp [slotShift]

variable (l r : List (TangleEnd κ)) (a b : TangleEnd κ)

/-- Above a minimum a join is an old one or that of the two new points. -/
theorem exists_of_joins_addCup {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))}
    {x y : Place} (h : (p.addCup l r a).Joins x y) :
    (∃ x' y', p.Joins x' y' ∧ x = cupShift l.length x' ∧ y = cupShift l.length y') ∨
      (x = .inr l.length ∧ y = .inr (l.length + 1)) ∨
      (x = .inr (l.length + 1) ∧ y = .inr l.length) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, hz⟩ := h
  let e := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [a, a.flip] r).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let g := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [] r).trans (Equiv.sumEmpty _ (Fin 0))
  rcases hv : e z with v | j
  · obtain ⟨w, rfl⟩ := g.surjective v
    have key : place z = cupShift l.length (place w) := by
      rw [← e.symm_apply_apply z, hv]
      obtain ⟨v, rfl⟩ := g.symm.surjective w
      rw [g.apply_symm_apply]
      rcases v with v | v | i | i <;> (try exact v.elim0)
      · simp [e, g, sideEquiv, place, cupShift]
      · simp [e, g, sideEquiv, splitEquiv, place, cupShift]
      · simp [e, g, sideEquiv, splitEquiv, place, cupShift]
        omega
    refine .inl ⟨_, _, ⟨w, rfl, rfl⟩, key, ?_⟩
    have h' := joins_addCup l r a (p := ⟨c, sgn, n, σ⟩) ⟨w, rfl, rfl⟩
    exact (Joins.unique ⟨z, rfl, hz⟩ (key ▸ h'))
  · have hnew := joins_addCup_new l r a (⟨c, sgn, n, σ⟩ : PartialCode _ _)
    have hzz : z = e.symm (Sum.inr j) := (Equiv.eq_symm_apply e).2 hv
    rcases j with j | j <;> fin_cases j
    · have hx : place z = .inr l.length := by
        rw [hzz]; simp [e, sideEquiv, splitEquiv, place]; rfl
      exact .inr (.inl ⟨hx, Joins.unique ⟨z, rfl, hz⟩ (hx ▸ hnew)⟩)
    · have hx : place z = .inr (l.length + 1) := by
        rw [hzz]; simp [e, sideEquiv, splitEquiv, place]; rfl
      exact .inr (.inr ⟨hx, Joins.unique ⟨z, rfl, hz⟩ (hx ▸ hnew.symm)⟩)

/-- Above a crossing a join is an old one or one of the two strands that leave it. -/
theorem exists_of_joins_addCrossing (o : Bool)
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))} {x y : Place}
    (h : (p.addCrossing l r a b o).Joins x y) :
    let k := firstSlot a b o
    (∃ x' y', p.Joins x' y' ∧ x = crossingShift l.length p.1 k x' ∧
        y = crossingShift l.length p.1 k y') ∨
      (x = .inr l.length ∧ y = .inl (p.1, 2 - k)) ∨
      (x = .inl (p.1, 2 - k) ∧ y = .inr l.length) ∨
      (x = .inr (l.length + 1) ∧ y = .inl (p.1, 1 - k)) ∨
      (x = .inl (p.1, 1 - k) ∧ y = .inr (l.length + 1)) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, hz⟩ := h
  intro k
  let e := (sideEquiv l [b, a] r).trans (crossingEquiv (A := Fin l.length ⊕ Fin r.length)
    (B := Fin ([] : List (TangleEnd κ)).length) (c := c) k)
  have hzz := e.symm_apply_apply z
  rcases hv : e z with v | (j | j) <;> rw [hv] at hzz
  · obtain ⟨w, rfl⟩ := (sideEquiv l [a, b] r).surjective v
    have key : place z = crossingShift l.length c k (place w) := by
      rw [← hzz]
      obtain ⟨v, rfl⟩ := (sideEquiv l [a, b] r).symm.surjective w
      rcases v with (v | v | i | i) | i <;> (try exact v.elim0)
      · simp [e, sideEquiv, crossingEquiv, place, crossingShift]
      · simp [e, sideEquiv, crossingEquiv, splitEquiv, place, crossingShift, i.2.ne,
          (Nat.lt_succ_of_lt i.2).ne]
      · simp [e, sideEquiv, crossingEquiv, splitEquiv, place, crossingShift,
          show 2 + i.1 ≠ 1 by omega]
      · fin_cases i <;> simp [e, sideEquiv, crossingEquiv, splitEquiv, place, crossingShift]
    refine .inl ⟨_, _, ⟨w, rfl, rfl⟩, key, ?_⟩
    exact Joins.unique ⟨z, rfl, hz⟩
      (key ▸ joins_addCrossing l r a b o (p := ⟨c, sgn, n, σ⟩) ⟨w, rfl, rfl⟩)
  all_goals
    obtain ⟨h₁, h₂⟩ := joins_addCrossing_left l r a b o
      (⟨c, sgn, n, σ⟩ : PartialCode _ _)
    have hx : place z = .inr l.length ∨ place z = .inl (c, 2 - k) ∨
        place z = .inr (l.length + 1) ∨ place z = .inl (c, 1 - k) := by
      rw [← hzz]
      fin_cases j <;> simp [e, k, sideEquiv, crossingEquiv, splitEquiv, place]
    rcases hx with hx | hx | hx | hx
    · exact .inr (.inl ⟨hx, Joins.unique ⟨z, rfl, hz⟩ (hx ▸ h₁)⟩)
    · exact .inr (.inr (.inl ⟨hx, Joins.unique ⟨z, rfl, hz⟩ (hx ▸ h₁.symm)⟩))
    · exact .inr (.inr (.inr (.inl ⟨hx, Joins.unique ⟨z, rfl, hz⟩ (hx ▸ h₂)⟩)))
    · exact .inr (.inr (.inr (.inr ⟨hx, Joins.unique ⟨z, rfl, hz⟩ (hx ▸ h₂.symm)⟩)))

theorem Joins.ne {t : List (TangleEnd κ)} {p : PartialCode ([] : List (TangleEnd κ)) t}
    {x y : Place} (h : p.Joins x y) : x ≠ y := by
  obtain ⟨z, rfl, rfl⟩ := h
  intro e
  have := p.2.2.2.2.2 z
  rw [← place_injective e] at this
  simp at this

/-- Above a maximum a join is an old one between points that stay, or runs through the maximum. -/
theorem exists_of_joins_addCap
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))} {x y : Place}
    (h : (p.addCap l r a).Joins x y) :
    ∃ x' y', x = capShift l.length x' ∧ y = capShift l.length y' ∧
      (x' ≠ .inr l.length ∧ x' ≠ .inr (l.length + 1)) ∧
      (y' ≠ .inr l.length ∧ y' ≠ .inr (l.length + 1)) ∧
      (p.Joins x' y' ∨ (p.Joins x' (.inr l.length) ∧ p.Joins (.inr (l.length + 1)) y') ∨
        (p.Joins x' (.inr (l.length + 1)) ∧ p.Joins (.inr l.length) y')) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨v, rfl⟩ := ((sideEquiv (A := Fin c × Fin 4)
    (B := Fin ([] : List (TangleEnd κ)).length) l [] r).trans
      (Equiv.sumEmpty _ (Fin 0))).symm.surjective z
  set p : PartialCode ([] : List (TangleEnd κ)) _ := ⟨c, sgn, n, σ⟩
  set w := (sideEquiv l [a, a.flip] r).symm (Sum.inl v) with hw
  have mid : ∀ i : Fin 2, place ((sideEquiv (A := Fin c × Fin 4)
      (B := Fin ([] : List (TangleEnd κ)).length) l [a, a.flip] r).symm (Sum.inr i)) =
        .inr (l.length + i.1) := fun i => by
    fin_cases i <;> simp [sideEquiv, splitEquiv, place]
  have hx : place w ≠ .inr l.length ∧ place w ≠ .inr (l.length + 1) :=
    ⟨fun e => by simpa [hw] using place_injective (e.trans (mid 0).symm),
      fun e => by simpa [hw] using place_injective (e.trans (mid 1).symm)⟩
  have hxy : p.Joins (place w) (place (σ.1 w)) := ⟨w, rfl, rfl⟩
  have other : ∀ {u u' : ℕ}, (u = l.length ∧ u' = l.length + 1) ∨
      (u = l.length + 1 ∧ u' = l.length) → p.Joins (place w) (.inr u) →
      ∃ y', p.Joins (.inr u') y' ∧ y' ≠ .inr l.length ∧ y' ≠ .inr (l.length + 1) := by
    intro u u' hu hj
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, u' = l.length + i.1 := by
      rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
    set w' := (sideEquiv l [a, a.flip] r).symm (Sum.inr i)
    have hj' : p.Joins (.inr u') (place (σ.1 w')) := ⟨w', (mid i).trans (by rw [hi]), rfl⟩
    refine ⟨_, hj', ?_⟩
    have h₁ : place (σ.1 w') ≠ .inr u' := hj'.ne.symm
    have h₂ : place (σ.1 w') ≠ .inr u := fun e => by
      have := Joins.unique hj.symm (e ▸ hj').symm
      rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hx.2 this, hx.1 this]
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h₂, h₁⟩, ⟨h₁, h₂⟩]
  have hin : Joins (p.addCap l r a) (capShift l.length (place w)) y :=
    place_capShift l r a v ▸ ⟨_, rfl, hz⟩
  by_cases hl : place (σ.1 w) = .inr l.length
  · obtain ⟨y', hy, hy'⟩ := other (.inl ⟨rfl, rfl⟩) (hl ▸ hxy)
    exact ⟨_, y', place_capShift l r a v, Joins.unique hin (joins_addCap_of_bridge l r a
      (hl ▸ hxy) hy hx.1 hx.2 hy'.1 hy'.2), hx, hy', .inr (.inl ⟨hl ▸ hxy, hy⟩)⟩
  by_cases hl' : place (σ.1 w) = .inr (l.length + 1)
  · obtain ⟨y', hy, hy'⟩ := other (.inr ⟨rfl, rfl⟩) (hl' ▸ hxy)
    exact ⟨_, y', place_capShift l r a v, Joins.unique hin (joins_addCap_of_bridge l r a
      hy.symm (hl' ▸ hxy).symm hy'.1 hy'.2 hx.1 hx.2).symm, hx, hy',
      .inr (.inr ⟨hl' ▸ hxy, hy⟩)⟩
  exact ⟨_, _, place_capShift l r a v,
    Joins.unique hin (joins_addCap_of_kept l r a hxy hx.1 hx.2 hl hl'), hx, ⟨hl, hl'⟩,
      .inl hxy⟩

/-- The code `q` is that of `q₀` with the closed code `p` below it. -/
structure Beside (p : PartialCode ([] : List (TangleEnd κ)) []) {t : List (TangleEnd κ)}
    (q q₀ : PartialCode ([] : List (TangleEnd κ)) t) : Prop where
  signs : q.signs = p.signs ++ q₀.signs
  numFree : q.numFree = p.numFree + q₀.numFree
  lower : ∀ x y, p.Joins (.inl x) (.inl y) → q.Joins (.inl x) (.inl y)
  upper : ∀ x y, q₀.Joins x y → q.Joins (slotShift p.1 x) (slotShift p.1 y)

variable {p : PartialCode ([] : List (TangleEnd κ)) []}

theorem Beside.count {t : List (TangleEnd κ)} {q q₀ : PartialCode ([] : List (TangleEnd κ)) t}
    (h : Beside p q q₀) : q.1 = p.1 + q₀.1 := by
  simpa [PartialCode.signs] using congrArg List.length h.signs

theorem Beside.addCup {q q₀ : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))}
    (h : Beside p q q₀) : Beside p (q.addCup l r a) (q₀.addCup l r a) := by
  refine ⟨?_, ?_, fun x y hxy => joins_addCup l r a (h.lower x y hxy), fun x y hxy => ?_⟩
  · rw [(signs_addCup l r a q).1, (signs_addCup l r a q₀).1, h.signs]
  · rw [(signs_addCup l r a q).2, (signs_addCup l r a q₀).2, h.numFree]
  rcases exists_of_joins_addCup l r a hxy with
    ⟨x', y', h', rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [slotShift_cupShift] using joins_addCup l r a (h.upper _ _ h')
  · exact joins_addCup_new l r a q
  · exact (joins_addCup_new l r a q).symm

theorem Beside.addCrossing (o : Bool)
    {q q₀ : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))} (h : Beside p q q₀) :
    Beside p (q.addCrossing l r a b o) (q₀.addCrossing l r a b o) := by
  refine ⟨?_, ?_, fun x y hxy => joins_addCrossing l r a b o (h.lower x y hxy),
    fun x y hxy => ?_⟩
  · rw [signs_addCrossing, signs_addCrossing, h.signs, List.append_assoc]
  · rw [numFree_addCrossing, numFree_addCrossing, h.numFree]
  obtain ⟨h₁, h₂⟩ := joins_addCrossing_left l r a b o q
  rcases exists_of_joins_addCrossing l r a b o hxy with
    ⟨x', y', h', rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [slotShift_crossingShift, ← h.count] using
      joins_addCrossing l r a b o (h.upper _ _ h')
  all_goals simp only [slotShift, Sum.map_inl, Sum.map_inr, ← h.count, _root_.id]
  exacts [h₁, h₁.symm, h₂, h₂.symm]

theorem Beside.addCap {q q₀ : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    (h : Beside p q q₀) : Beside p (q.addCap l r a) (q₀.addCap l r a) := by
  refine ⟨?_, ?_, fun x y hxy => joins_addCap_of_kept l r a (h.lower x y hxy) (by simp)
    (by simp) (by simp) (by simp), fun x y hxy => ?_⟩
  · rw [signs_addCap, signs_addCap, h.signs]
  · obtain ⟨z, hz⟩ : ∃ y, q₀.Joins (.inr l.length) y :=
      ⟨_, (sideEquiv l [a, a.flip] r).symm (Sum.inr 0),
        by simp [sideEquiv, splitEquiv, place], rfl⟩
    have hq := h.upper _ _ hz
    rw [slotShift_inr] at hq
    by_cases he : z = .inr (l.length + 1)
    · subst he
      rw [numFree_addCap_of_joins l r a hz, numFree_addCap_of_joins l r a hq, h.numFree]
      omega
    · rw [numFree_addCap_of_joins_ne l r a hz hz.ne.symm he,
        numFree_addCap_of_joins_ne l r a hq hq.ne.symm (mt slotShift_eq_inr.1 he), h.numFree]
  obtain ⟨x', y', rfl, rfl, hx, hy, h'⟩ := exists_of_joins_addCap l r a hxy
  simp only [slotShift_capShift]
  have hx' : slotShift p.1 x' ≠ .inr l.length ∧ slotShift p.1 x' ≠ .inr (l.length + 1) :=
    ⟨mt slotShift_eq_inr.1 hx.1, mt slotShift_eq_inr.1 hx.2⟩
  have hy' : slotShift p.1 y' ≠ .inr l.length ∧ slotShift p.1 y' ≠ .inr (l.length + 1) :=
    ⟨mt slotShift_eq_inr.1 hy.1, mt slotShift_eq_inr.1 hy.2⟩
  rcases h' with h' | ⟨h', h''⟩ | ⟨h', h''⟩
  · exact joins_addCap_of_kept l r a (h.upper _ _ h') hx'.1 hx'.2 hy'.1 hy'.2
  · exact joins_addCap_of_bridge l r a (h.upper _ _ h') (h.upper _ _ h'') hx'.1 hx'.2 hy'.1 hy'.2
  · exact (joins_addCap_of_bridge l r a (h.upper _ _ h''.symm) (h.upper _ _ h'.symm)
      hy'.1 hy'.2 hx'.1 hx'.2).symm

/-- A slice acts on the joins above as it does over the empty line. -/
theorem Beside.addSlice : ∀ (x : Slice κ (NoCoupon κ)) {q q₀ : PartialCode [] x.src},
    Beside p q q₀ → Beside p (addSlice x q) (addSlice x q₀)
  | ⟨l, .cup a, r⟩, _, _, h => Beside.addCup l r a h
  | ⟨l, .crossing a b o, r⟩, _, _, h => Beside.addCrossing l r a b o h
  | ⟨l, .cap a, r⟩, _, _, h => Beside.addCap l r a h
  | ⟨_, .coupon box, _⟩, _, _, _ => nomatch box

theorem Beside.addWord : ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (hw : IsPath t w u) {q q₀ : PartialCode [] t},
    Beside p q q₀ → Beside p (addWord w hw q) (addWord w hw q₀)
  | _, _, [], hw, _, _, h => by cases hw; exact h
  | _, _, x :: w, hw, _, _, h => by
    obtain ⟨rfl, hw⟩ := hw
    exact Beside.addWord w hw (Beside.addSlice x h)

theorem beside_initial (p : PartialCode ([] : List (TangleEnd κ)) []) :
    Beside p p (PartialCode.initial []) := by
  refine ⟨by simp [PartialCode.signs, PartialCode.initial], rfl, fun _ _ h => h, ?_⟩
  rintro _ _ ⟨z, -, -⟩
  rcases z with ⟨i, -⟩ | i | i <;> exact i.elim0

end PartialCode

/-- The code of a closed diagram read from its partial code. -/
theorem partialCode_eq_linkDiagram (d : SlicedTangle κ (NoCoupon κ) [] []) :
    let p := (PartialCode.initial []).addWord d.slices d.isPath
    p.1 = d.linkDiagram.numCrossings ∧ p.signs = List.ofFn d.linkDiagram.isPositive ∧
      p.numFree = d.linkDiagram.numFreeCircles ∧
      ∀ x : Fin d.linkDiagram.numCrossings × Fin 4, p.Joins (.inl (x.1.1, x.2))
        (.inl ((d.linkDiagram.edge x).1.1, (d.linkDiagram.edge x).2)) := by
  intro p
  suffices key : ∀ V : VirtualTangleDiagram _, V = d.code →
      p.1 = V.toLinkDiagram.numCrossings ∧ p.signs = List.ofFn V.toLinkDiagram.isPositive ∧
        p.numFree = V.toLinkDiagram.numFreeCircles ∧
        ∀ x : Fin V.toLinkDiagram.numCrossings × Fin 4, p.Joins (.inl (x.1.1, x.2))
          (.inl ((V.toLinkDiagram.edge x).1.1, (V.toLinkDiagram.edge x).2)) from key _ rfl
  intro V hV
  unfold code at hV
  split at hV
  rename_i c sgn m σ heq
  subst hV
  rw [show p = _ from heq]
  refine ⟨rfl, rfl, rfl, fun x => ⟨.inl x, rfl, ?_⟩⟩
  change PartialCode.place (σ.1 (Sum.inl x)) = _
  rcases hσ : σ.1 (Sum.inl x) with y | i | i
  · refine congrArg (fun z : Fin c × Fin 4 => (Sum.inl (z.1.1, z.2) : PartialCode.Place)) ?_
    show y = Equiv.sumEmpty _ (Fin 0)
      (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x)))
    rw [hσ]
    rfl
  · exact i.elim0
  · exact i.elim0

/-- One closed diagram above another has the code of their split union. -/
theorem linkDiagram_comp_isIso_disjointUnion (d e : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.comp e).linkDiagram.IsIso (d.linkDiagram.disjointUnion e.linkDiagram) := by
  obtain ⟨hc, hs, hn, he⟩ := partialCode_eq_linkDiagram d
  obtain ⟨-, hs', hn', he'⟩ := partialCode_eq_linkDiagram e
  set p := (PartialCode.initial []).addWord d.slices d.isPath with hp
  have H := PartialCode.Beside.addWord e.slices e.isPath (PartialCode.beside_initial p)
  have hword : (PartialCode.initial []).addWord (d.comp e).slices (d.comp e).isPath =
      PartialCode.addWord e.slices e.isPath p :=
    PartialCode.addWord_append _ _ d.isPath e.isPath _
  refine linkDiagram_isIso_of_joins _ _ ?_ ?_ ?_ <;> rw [hword]
  · rw [H.signs, hs, hs']
    refine Eq.trans ?_
      (List.ofFn_add (f := (d.linkDiagram.disjointUnion e.linkDiagram).isPositive)).symm
    exact congrArg₂ (· ++ ·)
      (congrArg List.ofFn (funext fun i =>
        (congrArg (Sum.elim _ _) (finSumFinEquiv_symm_apply_castAdd i)).symm))
      (congrArg List.ofFn (funext fun i =>
        (congrArg (Sum.elim _ _) (finSumFinEquiv_symm_apply_natAdd i)).symm))
  · rw [H.numFree, hn, hn']
    rfl
  · intro x
    obtain ⟨z, rfl⟩ := (d.linkDiagram.sumSlots e.linkDiagram.toUnorientedDiagram).surjective x
    have hedge : (d.linkDiagram.disjointUnion e.linkDiagram).edge
        (d.linkDiagram.sumSlots e.linkDiagram.toUnorientedDiagram z) =
          d.linkDiagram.sumSlots e.linkDiagram.toUnorientedDiagram
            (Sum.map d.linkDiagram.edge e.linkDiagram.edge z) :=
      congrArg (fun w => d.linkDiagram.sumSlots e.linkDiagram.toUnorientedDiagram
        (d.linkDiagram.edge.sumCongr e.linkDiagram.edge w)) (Equiv.symm_apply_apply _ z)
    erw [hedge]
    rcases z with ⟨c, q⟩ | ⟨c, q⟩
    · simpa [UnorientedDiagram.sumSlots] using H.lower _ _ (he (c, q))
    · simpa [UnorientedDiagram.sumSlots, PartialCode.slotShift, hc] using H.upper _ _ (he' (c, q))

end SlicedTangle

end Canon
