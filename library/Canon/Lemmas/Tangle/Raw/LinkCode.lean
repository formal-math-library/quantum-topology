/-
A raw tangle code without end points as a raw link diagram code.
-/
import Canon.Lemmas.Tangle.Raw.Basic
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Raw.Basic
import Canon.Lemmas.TemperleyLieb.Pairing
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Data.ZMod.Basic

/-!
# Tangle diagram codes without end points

A link diagram code is a tangle diagram code with no end points on either line
(`TangleB.RawPD.ofLinkCode`).  In the other direction a tangle diagram code without end points has
the data of a link diagram code, but it need not be planar: this file passes to the raw code
(`TangleB.RawPD.rawLinkCode`), with orientations, and counts the closed curves that appear when the
arcs of such a code are joined, at every crossing, along a pairing of the four ends: they are the
cycles of the pairing composed with the arcs, counted in both directions.  The link diagram code of
a planar code is in `Canon.Lemmas.Tangle.LinkDiagram`.

The count rests on a general fact about the stacking procedure `TemperleyLiebB.joinStep`, which
joins the arcs of a pairing `σ` at the two points of one pair after the other and counts a closed
loop whenever the two points are the ends of one arc: if `S` is the involution that exchanges the
two points of every pair of the list, the loops counted are read off from the cycles of the
permutation `S * σ`.

## Main definitions and results

* `TemperleyLiebB.card_cycles_mul_splice`: the effect of one splice on the number of cycles of
  `S * σ`.
* `TemperleyLiebB.card_cycles_foldl_joinStep`: after the pairs of a list have been joined in turn,
  twice the loop count plus the number of cycles of the pairing that is left is twice the initial
  count plus the number of cycles of `S * σ` plus twice the length of the list.
* `TemperleyLiebB.two_mul_foldl_joinStep_snd`: when the pairs of the list contain every point that
  is not a fixed point of the pairing, no arc is left and this determines the loop count.
* `TangleB.RawPD.rawLinkCode`: the raw code of a tangle diagram code without end points, and
  `TangleB.RawPD.Orientation.rawLinkCode`: the same for orientations.
* `TangleB.RawPD.ofLinkCode`: a link diagram code as a tangle diagram code without end points.
* `TangleB.RawPD.two_mul_foldl_joinStep_snd`: joining the arcs of a code without end points along a
  pairing of the ends at each crossing closes as many curves as the pairing composed with the
  arcs of the raw code has cycles, counted in both directions.
-/

namespace TemperleyLiebB

open Equiv

variable {W : Type*}

/-- The points of a joinable list of pairs are not retired. -/
theorem Joinable.not_mem : ∀ {L : List (W × W)} {D : Set W}, Joinable D L →
    ∀ y ∈ L, y.1 ∉ D ∧ y.2 ∉ D := by
  intro L
  induction L with
  | nil => intro D _ y hy; cases hy
  | cons z L ih =>
    intro D h y hy
    obtain ⟨h1, h2, -, h4⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h1, h2⟩
    · have := ih h4 y hy
      exact ⟨fun hh => this.1 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hh)),
        fun hh => this.2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hh))⟩

variable [DecidableEq W]

/-- One splice, seen through the cycles of `S * σ`, where `σ` is an involution and `S` exchanges
the two joined points `y` and `y'`: if `y` and `y'` were the two ends of one arc of `σ`, two fixed
points of `S * σ` become one cycle of length two; otherwise `y` and `y'` leave their cycles and
form a new cycle of length two. -/
theorem card_cycles_mul_splice [Finite W] {σ σ' S : Perm W} {y y' : W} (hσ : ∀ w, σ (σ w) = w)
    (hy : σ y ≠ y) (hy' : σ y' ≠ y') (hne : y ≠ y') (hS : S y = y') (hS' : S y' = y)
    (hσ' : ∀ w, σ' w = splice σ y y' w) :
    Nat.card (Quotient (Perm.SameCycle.setoid (S * σ'))) + (if σ y = y' then 1 else 0) =
      Nat.card (Quotient (Perm.SameCycle.setoid (S * σ))) + (if σ y = y' then 0 else 1) := by
  by_cases h : σ y = y'
  · have h' : σ y' = y := by rw [← h, hσ]
    have e : S * σ' = S * σ * swap y y' := by
      ext w
      simp only [Perm.mul_apply, hσ', splice, swap_apply_def]
      grind
    have hfix : (S * σ) y = y := by rw [Perm.mul_apply, h, hS']
    have hns : ¬ (S * σ).SameCycle y y' := fun hc => hne (hc.eq_of_left hfix)
    have := Perm.card_cycles_mul_swap_of_not_sameCycle (S * σ) hns
    rw [e, if_pos h, if_pos h]
    omega
  · have hba : σ y' ≠ σ y := fun hh => hne (σ.injective hh).symm
    have hby : σ y' ≠ y := fun hh => h (by rw [← hh, hσ])
    have e : S * σ' = S * σ * swap (σ y) y' * swap (σ y') y * swap y y' := by
      ext w
      simp only [Perm.mul_apply, hσ', splice, swap_apply_def]
      grind
    have c0 : (S * σ).SameCycle (σ y) y' := ⟨1, by rw [zpow_one, Perm.mul_apply, hσ, hS]⟩
    have n0 := Perm.card_cycles_mul_swap_of_sameCycle (S * σ) c0 h
    have c1 : (S * σ * swap (σ y) y').SameCycle (σ y') y :=
      ⟨1, by
        rw [zpow_one, Perm.mul_apply, swap_apply_of_ne_of_ne hba hy', Perm.mul_apply, hσ, hS']⟩
    have n1 := Perm.card_cycles_mul_swap_of_sameCycle (S * σ * swap (σ y) y') c1 hby
    have hfix : (S * σ * swap (σ y) y' * swap (σ y') y) y = y := by
      rw [Perm.mul_apply, swap_apply_right, Perm.mul_apply, swap_apply_of_ne_of_ne hba hy',
        Perm.mul_apply, hσ, hS']
    have hns : ¬ (S * σ * swap (σ y) y' * swap (σ y') y).SameCycle y y' := fun hc =>
      hne (hc.eq_of_left hfix)
    have n2 := Perm.card_cycles_mul_swap_of_not_sameCycle _ hns
    rw [e, if_neg h, if_neg h]
    omega

/-- **Loops of a run of splices.**  Let `σ` be a pairing with retired set `D`, let `L` be a list
of pairs that may be joined in turn, and let `S` be a permutation that exchanges the two points of
every pair of `L` and fixes all other points.  After the pairs of `L` have been joined, twice the
loop count plus the number of cycles of the pairing `τ` that is left equals twice the initial
count plus the number of cycles of `S * σ` plus twice the length of `L`. -/
theorem card_cycles_foldl_joinStep [Finite W] (L : List (W × W)) :
    ∀ (σ S : Perm W) (n : ℕ) (D : Set W), IsPairing (⇑σ) D → Joinable D L →
      (∀ y ∈ L, S y.1 = y.2 ∧ S y.2 = y.1) → (∀ w, w ∉ pairPoints L → S w = w) →
      ∀ τ : Perm W, (∀ w, τ w = (L.foldl joinStep (⇑σ, n)).1 w) →
        2 * (L.foldl joinStep (⇑σ, n)).2 + Nat.card (Quotient (Perm.SameCycle.setoid τ)) =
          2 * n + Nat.card (Quotient (Perm.SameCycle.setoid (S * σ))) + 2 * L.length := by
  induction L with
  | nil =>
    intro σ S n D _ _ _ hS τ hτ
    have e1 : S = 1 := by
      ext w
      exact hS w (by simp [pairPoints])
    have e2 : τ = σ := by
      ext w
      exact hτ w
    rw [e1, e2, one_mul]
    rfl
  | cons y L ih =>
    intro σ S n D h hj hL hS τ hτ
    obtain ⟨h1, h2, h3, h4⟩ := hj
    have hp := isPairing_splice h h1 h2 h3
    have hmem := Joinable.not_mem h4
    have hS1 := (hL y List.mem_cons_self).1
    have hS2 := (hL y List.mem_cons_self).2
    have hy1 : σ y.1 ≠ y.1 := fun hh => h1 ((h.2 _).1 hh)
    have hy2 : σ y.2 ≠ y.2 := fun hh => h2 ((h.2 _).1 hh)
    have key := ih (Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1) (swap y.1 y.2 * S)
      (if σ y.1 = y.2 then n + 1 else n) _ hp h4
      (fun z hz => by
        have hz1 := (hL z (List.mem_cons_of_mem _ hz)).1
        have hz2 := (hL z (List.mem_cons_of_mem _ hz)).2
        have hn := hmem z hz
        simp only [Set.mem_insert_iff, not_or] at hn
        rw [Perm.mul_apply, Perm.mul_apply, hz1, hz2,
          swap_apply_of_ne_of_ne hn.2.1 hn.2.2.1, swap_apply_of_ne_of_ne hn.1.1 hn.1.2.1]
        exact ⟨rfl, rfl⟩)
      (fun w hw => by
        rw [Perm.mul_apply]
        by_cases hw1 : w = y.1
        · rw [hw1, hS1, swap_apply_right]
        · by_cases hw2 : w = y.2
          · rw [hw2, hS2, swap_apply_left]
          · have : w ∉ pairPoints (y :: L) := by
              rintro ⟨z, hz, hzw⟩
              rcases List.mem_cons.1 hz with rfl | hz
              · rcases hzw with hzw | hzw
                · exact hw1 hzw
                · exact hw2 hzw
              · exact hw ⟨z, hz, hzw⟩
            rw [hS w this, swap_apply_of_ne_of_ne hw1 hw2])
      τ hτ
    have step := card_cycles_mul_splice (σ := σ)
      (σ' := Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1) (S := S) h.1 hy1 hy2 h3 hS1
      hS2 (fun _ => rfl)
    have c : (S * Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1).SameCycle y.1 y.2 :=
      ⟨1, by
        rw [zpow_one, Perm.mul_apply]
        exact (congrArg S (splice_left (⇑σ) y.1 y.2)).trans hS1⟩
    have merge := Perm.card_cycles_swap_mul_of_sameCycle _ c h3
    rw [mul_assoc] at key
    have e : List.foldl joinStep (⇑σ, n) (y :: L) =
        List.foldl joinStep (splice (⇑σ) y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L := rfl
    replace key : 2 * (List.foldl joinStep
          (splice (⇑σ) y.1 y.2, if σ y.1 = y.2 then n + 1 else n) L).2 +
        Nat.card (Quotient (Perm.SameCycle.setoid τ)) =
        (2 * if σ y.1 = y.2 then n + 1 else n) +
          Nat.card (Quotient (Perm.SameCycle.setoid (swap y.1 y.2 *
            (S * Function.Involutive.toPerm (splice (⇑σ) y.1 y.2) hp.1)))) + 2 * L.length := key
    rw [e, List.length_cons]
    by_cases hc : σ y.1 = y.2
    · simp only [hc, if_true] at key step ⊢
      omega
    · simp only [hc, if_false] at key step ⊢
      omega

/-- When the pairs of the list contain every point that is not retired, joining them leaves no
arc: twice the loop count plus the number of points is twice the initial count plus the number of
cycles of `S * σ` plus twice the length of the list. -/
theorem two_mul_foldl_joinStep_snd [Finite W] (L : List (W × W)) (σ S : Perm W) (n : ℕ)
    (D : Set W) (h : IsPairing (⇑σ) D) (hj : Joinable D L)
    (hL : ∀ y ∈ L, S y.1 = y.2 ∧ S y.2 = y.1) (hS : ∀ w, w ∉ pairPoints L → S w = w)
    (hcover : ∀ w, w ∈ D ∨ w ∈ pairPoints L) :
    2 * (L.foldl joinStep (⇑σ, n)).2 + Nat.card W =
      2 * n + Nat.card (Quotient (Perm.SameCycle.setoid (S * σ))) + 2 * L.length := by
  have hfin := isPairing_foldl_joinStep L (⇑σ) n D h hj
  have := card_cycles_foldl_joinStep L σ S n D h hj hL hS 1
    (fun w => ((hfin.2 w).2 (hcover w)).symm)
  rwa [Perm.card_cycles_one] at this

end TemperleyLiebB

namespace TangleB

namespace RawPD

/-- The raw code of a tangle diagram code without end points: the same crossings, arcs, strands in
front and closed components without crossings.  It is planar exactly when the tangle diagram code
is. -/
abbrev rawLinkCode (D : RawPD 0 0) : Diagram.RawPD where
  numCrossings := D.numCrossings
  edge := fun d => Equiv.sumEmpty _ _ (D.edge (Sum.inl d))
  edge_edge := fun d => by
    have h : ∀ w : D.Dart, (Sum.inl (Equiv.sumEmpty _ _ w) : D.Dart) = w :=
      (Equiv.sumEmpty _ _).symm_apply_apply
    rw [h, D.edge_edge]
    rfl
  edge_ne := fun d hd => by
    have h : ∀ w : D.Dart, (Sum.inl (Equiv.sumEmpty _ _ w) : D.Dart) = w :=
      (Equiv.sumEmpty _ _).symm_apply_apply
    apply D.edge_ne (Sum.inl d)
    rw [← h (D.edge (Sum.inl d))]
    exact congrArg Sum.inl hd
  isOver := Diagram.PD.overOfOdd D.oddOver
  isOver_rot := Diagram.PD.overOfOdd_rot D.oddOver
  loops := D.loops

/-- An arc of a code without end points, in the raw code. -/
theorem inl_rawLinkCode_edge (D : RawPD 0 0) (d : D.Crossing × ZMod 4) :
    (Sum.inl (D.rawLinkCode.edge d) : D.Dart) = D.edge (Sum.inl d) :=
  (Equiv.sumEmpty _ _).symm_apply_apply (D.edge (Sum.inl d))

/-- The orientation of the raw code given by an orientation of a tangle diagram code without end
points. -/
def Orientation.rawLinkCode {D : RawPD 0 0} (o : D.Orientation) : D.rawLinkCode.Orientation where
  out := fun d => o.out (Sum.inl d)
  out_edge := fun d => by
    rw [D.inl_rawLinkCode_edge d]
    exact o.out_edge (Sum.inl d)
  out_opp := fun d => o.out_opp d
  loopDir := o.loopDir

/-- A link diagram code as a tangle diagram code without end points: the same crossings, arcs,
strands in front and closed components without crossings. -/
abbrev ofLinkCode (D : Diagram.PD) : RawPD 0 0 where
  numCrossings := D.numCrossings
  edge := Sum.map D.edge id
  edge_edge := by
    rintro (d | p)
    · exact congrArg Sum.inl (D.edge_edge d)
    · rfl
  edge_ne := by
    rintro (d | p) h
    · exact D.edge_ne d (Sum.inl_injective h)
    · exact isEmptyElim p
  oddOver := D.oddOver
  loops := D.loops

/-- The pairs of ends that are joined, two pairs at each crossing of a list, by a pairing `sm` of
the ends at the crossings. -/
theorem joinable_flatMap (D : RawPD 0 0) (sm : D.Crossing × ZMod 4 → D.Crossing × ZMod 4)
    (h02 : ∀ c, (sm (c, 0) = (c, 1) ∧ sm (c, 2) = (c, 3)) ∨
      (sm (c, 0) = (c, 3) ∧ sm (c, 2) = (c, 1))) :
    ∀ (cs : List D.Crossing), cs.Nodup → ∀ A : Set D.Dart,
      (∀ c ∈ cs, ∀ i, (Sum.inl (c, i) : D.Dart) ∉ A) →
      TemperleyLiebB.Joinable A (cs.flatMap fun c =>
        [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
          (Sum.inl (c, 2), Sum.inl (sm (c, 2)))]) := by
  have z01 : (0 : ZMod 4) ≠ 1 := by decide
  have z02 : (0 : ZMod 4) ≠ 2 := by decide
  have z03 : (0 : ZMod 4) ≠ 3 := by decide
  have z12 : (1 : ZMod 4) ≠ 2 := by decide
  have z13 : (1 : ZMod 4) ≠ 3 := by decide
  have z23 : (2 : ZMod 4) ≠ 3 := by decide
  intro cs
  induction cs with
  | nil => intro _ A _; trivial
  | cons c cs ih =>
    intro hcs A hA
    have hc : c ∉ cs := (List.nodup_cons.1 hcs).1
    have hA' : ∀ i, (Sum.inl (c, i) : D.Dart) ∉ A := hA c List.mem_cons_self
    have hrest : ∀ B : Set D.Dart, (∀ w ∈ B, w ∈ A ∨ ∃ i, w = Sum.inl (c, i)) →
        ∀ c' ∈ cs, ∀ i, (Sum.inl (c', i) : D.Dart) ∉ B := by
      intro B hB c' hc' i hi
      rcases hB _ hi with h | ⟨j, h⟩
      · exact hA c' (List.mem_cons_of_mem _ hc') i h
      · have : c' = c := congrArg Prod.fst (Sum.inl_injective h)
        exact hc (this ▸ hc')
    rw [List.flatMap_cons]
    rcases h02 c with ⟨e0, e2⟩ | ⟨e0, e2⟩
    · rw [e0, e2]
      refine ⟨hA' 0, hA' 1, fun h => z01 (congrArg Prod.snd (Sum.inl_injective h)), ?_, ?_,
        fun h => z23 (congrArg Prod.snd (Sum.inl_injective h)), ih (List.nodup_cons.1 hcs).2 _
          (hrest _ ?_)⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z02.symm, z12.symm, hA' 2⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z03.symm, z13.symm, hA' 3⟩
      · intro w hw
        simp only [Set.mem_insert_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | hw
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inr ⟨3, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl hw
    · rw [e0, e2]
      refine ⟨hA' 0, hA' 3, fun h => z03 (congrArg Prod.snd (Sum.inl_injective h)), ?_, ?_,
        fun h => z12 (congrArg Prod.snd (Sum.inl_injective h)).symm, ih (List.nodup_cons.1 hcs).2 _
          (hrest _ ?_)⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z02.symm, z23, hA' 2⟩
      · simp only [Set.mem_insert_iff, Sum.inl.injEq, Prod.mk.injEq, true_and, not_or]
        exact ⟨z01.symm, z13, hA' 1⟩
      · intro w hw
        simp only [Set.mem_insert_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | hw
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inr ⟨3, rfl⟩
        · exact Or.inl hw

/-- **Closed curves of a code without end points.**  Let `sm` be a pairing of the ends at the
crossings that joins, at every crossing, the ends `0` and `2` to the ends `1` and `3`.  Join the
arcs of the code at the two ends of each pair of `sm`, one pair after the other.  Then twice the
number of closed curves so obtained, the closed components without crossings included, is the
number of cycles of the permutation `sm * edge` of the ends plus twice the number of closed
components without crossings. -/
theorem two_mul_foldl_joinStep_snd (D : RawPD 0 0) (sm : Equiv.Perm D.rawLinkCode.Dart)
    (hsm : ∀ x, sm (sm x) = x)
    (h02 : ∀ c, (sm (c, 0) = (c, 1) ∧ sm (c, 2) = (c, 3)) ∨
      (sm (c, 0) = (c, 3) ∧ sm (c, 2) = (c, 1))) :
    2 * (((List.finRange D.numCrossings).flatMap fun c =>
        [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
          (Sum.inl (c, 2), Sum.inl (sm (c, 2)))]).foldl
        TemperleyLiebB.joinStep (D.edge, D.loops)).2 =
      Diagram.numCycles (sm * D.rawLinkCode.edgePerm) + 2 * D.loops := by
  classical
  let φ : D.rawLinkCode.Dart ≃ D.Dart := (Equiv.sumEmpty _ _).symm
  let E : Equiv.Perm D.Dart := Function.Involutive.toPerm D.edge D.edge_edge
  let S : Equiv.Perm D.Dart := φ.permCongr sm
  have hSinl : ∀ x, S (Sum.inl x) = Sum.inl (sm x) := fun x => rfl
  have hpair : TemperleyLiebB.IsPairing (⇑E) (∅ : Set D.Dart) :=
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
  have hjoin := D.joinable_flatMap (⇑sm) h02 (List.finRange D.numCrossings)
    (List.nodup_finRange _) ∅ (fun _ _ _ h => h)
  have hmem : ∀ y ∈ (List.finRange D.numCrossings).flatMap fun c =>
      [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
        (Sum.inl (c, 2), Sum.inl (sm (c, 2)))], S y.1 = y.2 ∧ S y.2 = y.1 := by
    intro y hy
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hSinl _, (hSinl _).trans (congrArg Sum.inl (hsm _))⟩
    · exact ⟨hSinl _, (hSinl _).trans (congrArg Sum.inl (hsm _))⟩
  have hcover : ∀ w : D.Dart, w ∈ TemperleyLiebB.pairPoints
      ((List.finRange D.numCrossings).flatMap fun c =>
        [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
          (Sum.inl (c, 2), Sum.inl (sm (c, 2)))]) := by
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rintro (⟨c, i⟩ | p)
    · have m0 : ((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)) ∈
          (List.finRange D.numCrossings).flatMap fun c =>
            [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
              (Sum.inl (c, 2), Sum.inl (sm (c, 2)))] :=
        List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_cons_self⟩
      have m2 : ((Sum.inl (c, 2) : D.Dart), (Sum.inl (sm (c, 2)) : D.Dart)) ∈
          (List.finRange D.numCrossings).flatMap fun c =>
            [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
              (Sum.inl (c, 2), Sum.inl (sm (c, 2)))] :=
        List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_cons_of_mem _ List.mem_cons_self⟩
      rcases hi i with rfl | rfl | rfl | rfl
      · exact ⟨_, m0, Or.inl rfl⟩
      · rcases h02 c with ⟨e0, -⟩ | ⟨-, e2⟩
        · exact ⟨_, m0, Or.inr (congrArg Sum.inl e0.symm)⟩
        · exact ⟨_, m2, Or.inr (congrArg Sum.inl e2.symm)⟩
      · exact ⟨_, m2, Or.inl rfl⟩
      · rcases h02 c with ⟨-, e2⟩ | ⟨e0, -⟩
        · exact ⟨_, m2, Or.inr (congrArg Sum.inl e2.symm)⟩
        · exact ⟨_, m0, Or.inr (congrArg Sum.inl e0.symm)⟩
    · exact isEmptyElim p
  have key := TemperleyLiebB.two_mul_foldl_joinStep_snd _ E S D.loops ∅ hpair hjoin hmem
    (fun w hw => (hw (hcover w)).elim) (fun w => Or.inr (hcover w))
  have hcyc : Diagram.numCycles (sm * D.rawLinkCode.edgePerm) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (S * E))) := by
    rw [← Diagram.numCycles_eq_natCard_sameCycle]
    exact Diagram.numCycles_eq_of_conj φ _ _ fun a => rfl
  have hcard : Nat.card D.Dart = 4 * D.numCrossings := by
    rw [Nat.card_eq_fintype_card]
    simp [ZMod.card, mul_comm]
  have hlen : ((List.finRange D.numCrossings).flatMap fun c =>
      [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
        (Sum.inl (c, 2), Sum.inl (sm (c, 2)))]).length = 2 * D.numCrossings := by
    simp [List.length_flatMap, mul_comm]
  rw [hcyc]
  have key' : 2 * (((List.finRange D.numCrossings).flatMap fun c =>
      [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
        (Sum.inl (c, 2), Sum.inl (sm (c, 2)))]).foldl
      TemperleyLiebB.joinStep (D.edge, D.loops)).2 + Nat.card D.Dart =
      2 * D.loops + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (S * E))) +
        2 * ((List.finRange D.numCrossings).flatMap fun c =>
          [((Sum.inl (c, 0) : D.Dart), (Sum.inl (sm (c, 0)) : D.Dart)),
            (Sum.inl (c, 2), Sum.inl (sm (c, 2)))]).length := key
  rw [hcard, hlen] at key'
  omega

end RawPD

end TangleB
