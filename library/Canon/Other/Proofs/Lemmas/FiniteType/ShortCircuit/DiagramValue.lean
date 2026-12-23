import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandThreads

/-!
# The short-circuit diagram of a pure braid and its word

For a pure braid word the long word of the short-circuit closure, closed up round the left, draws
the short-circuit diagram with its crossings counted from the bottom. So that diagram is planar,
has the closed word as a value, and a knot is the short-circuit closure of a braid exactly when the
closed word of a word for the braid is a word of the knot.

## Main results

* `Canon.SlicedTangle.isIso_linkDiagram_shortCircuitWord`: the closed word draws the diagram.
* `Canon.BraidGroup.exists_hasValue_knotShortCircuitDiagram`: the diagram has the word as a value.
* `Canon.BraidGroup.isKnotShortCircuitClosure_iff`: the closure relation in terms of words.
-/

namespace Canon

namespace BraidGroup

variable {n : ℕ}

/-- A passage of a word with the crossings counted from the bottom. -/
def drawnPassage (v : BraidWord n) (x : Fin v.length × Bool) : ℕ × Bool := ((x.1.rev : ℕ), x.2)

/-- The passages of the strand in position `q` above a word, crossings counted from the bottom. -/
def drawnPassages (v : BraidWord n) (q : Fin n) : List (ℕ × Bool) :=
  (strandPassages v q).map (drawnPassage v)

/-- The signs of the crossings of the short-circuit closure, counted from the bottom. -/
def drawnSign (w : BraidWord n) (m : ℕ) : Bool :=
  if h : m < w.length then closureSign w (Fin.rev ⟨m, h⟩) else false

theorem drawnPassages_cons (l : Fin (n - 1) × Bool) (v : BraidWord n) (q : Fin n) :
    drawnPassages (l :: v) q =
      (if q = left l.1 then [(v.length, !l.2)] else if q = right l.1 then [(v.length, l.2)]
        else []) ++ drawnPassages v (Equiv.swap (left l.1) (right l.1) q) := by
  rw [drawnPassages, strandPassages, List.map_append, List.map_map]
  congr 1
  · split_ifs <;> simp [drawnPassage]
  · exact List.map_congr_left fun x _ => by simp [drawnPassage]

/-- At a letter of a pure braid word the sign of the closure compares the parities of the places
where its two strands begin at the bottom. -/
theorem closureSign_append_cons {u v : BraidWord n} {l : Fin (n - 1) × Bool}
    (hw : ofWord (u ++ l :: v) ∈ pureBraidGroup n) (c : Fin (u ++ l :: v).length)
    (hc : (c : ℕ) = u.length) :
    closureSign (u ++ l :: v) c =
      (l.2 == (decide (Odd ((toPerm (ofWord v)).symm (left l.1) : ℕ)) ==
        decide (Odd ((toPerm (ofWord v)).symm (right l.1) : ℕ)))) := by
  obtain ⟨_, hlt⟩ := c
  subst hc
  set π := toPerm (ofWord v)
  have h : ∀ x, toPerm (ofWord u) (Equiv.swap (left l.1) (right l.1) (π x)) = x := fun x => by
    have := MonoidHom.mem_ker.1 hw
    rw [ofWord_append, map_mul, toPerm_ofWord_cons] at this
    exact Equiv.ext_iff.1 this x
  have hl : toPerm (ofWord u) (left l.1) = π.symm (right l.1) := by
    simpa using h (π.symm (right l.1))
  have hr : toPerm (ofWord u) (right l.1) = π.symm (left l.1) := by
    simpa using h (π.symm (left l.1))
  simp only [closureSign, List.get_eq_getElem, List.getElem_append_right le_rfl, Nat.sub_self,
    List.getElem_cons_zero, List.take_left, hl, hr]
  congr 1
  simp only [← Nat.not_odd_iff_even, Nat.odd_add]
  by_cases hx : Odd (π.symm (left l.1) : ℕ) <;> by_cases hy : Odd (π.symm (right l.1) : ℕ) <;>
    simp [hx, hy]

end BraidGroup

namespace SlicedTangle

open BraidGroup PartialCode CodeValue

variable {k : ℕ}

theorem crossingAt_eq {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} :
    ∀ (s : List (TangleEnd κ)) (i : ℕ) (o : Bool) (h : i + 1 < s.length),
      crossingAt (Coupon := Coupon) s i o =
        [⟨s.take i, .crossing (s[i]'(by omega)) (s[i + 1]'h) o, s.drop (i + 2)⟩]
  | [], i, o, h => by simp at h
  | [_], i, o, h => by simp at h
  | a :: b :: s, 0, o, h => by simp [crossingAt]
  | a :: b :: s, i + 1, o, h => by
    simp [crossingAt, crossingAt_eq (b :: s) i o (by simpa using h), Slice.whisker]

theorem shortCircuitTop_succ : ∀ k, shortCircuitTop (k + 1) =
    ⟨shortCircuitLine k, .cap upEnd, []⟩ :: shortCircuitTop k
  | 0 => rfl
  | k + 1 => by
    conv_lhs => rw [shortCircuitTop, shortCircuitTop_succ k, List.map_cons, List.cons_append]
    simp [shortCircuitTop, shortCircuitLine, Slice.whisker]

/-- What is known of the code below the line above the letters `v` of a short-circuit closure: a
strand runs between the points above two ends that a minimum joins. -/
structure HasClosureThreads (sg : ℕ → Bool) (v : BraidWord (2 * k + 1))
    {t : List (TangleEnd Unit)} (p : PartialCode ([] : List (TangleEnd Unit)) t) : Prop where
  /-- The signs of the crossings. -/
  signs : p.signs = List.ofFn fun c : Fin v.length => sg c
  /-- No circle is free. -/
  numFree : p.numFree = 0
  /-- The strand between two neighbours at the bottom. -/
  pair : ∀ x y : Fin (2 * k + 1), (x : ℕ) + 1 = y → Even (x : ℕ) →
    p.Thread sg (.inr ((toPerm (ofWord v) x : ℕ) + 1))
      (drawnPassages v (toPerm (ofWord v) x) ++ (drawnPassages v (toPerm (ofWord v) y)).reverse)
      (.inr ((toPerm (ofWord v) y : ℕ) + 1))
  /-- The strand from the last place to the further end on the left. -/
  last : ∀ x : Fin (2 * k + 1), (x : ℕ) = 2 * k →
    p.Thread sg (.inr ((toPerm (ofWord v) x : ℕ) + 1)) (drawnPassages v (toPerm (ofWord v) x))
      (.inr 0)

theorem val_toPerm_cons_add_one {n : ℕ} (i : Fin (n - 1)) (o : Bool) (v : BraidWord n)
    (x : Fin n) : (toPerm (ofWord ((i, o) :: v)) x : ℕ) + 1 =
      Equiv.swap ((i : ℕ) + 1) ((i : ℕ) + 1 + 1) ((toPerm (ofWord v) x : ℕ) + 1) := by
  rw [toPerm_ofWord_cons, Equiv.Perm.mul_apply]
  exact (Function.Injective.map_swap
    (fun p q h => Fin.ext (Nat.succ_injective h) : Function.Injective fun q : Fin n => (q : ℕ) + 1)
    _ _ _)

theorem drawnPassages_step {n : ℕ} (i : Fin (n - 1)) (o : Bool) (v : BraidWord n) (x : Fin n) :
    drawnPassages ((i, o) :: v) (toPerm (ofWord ((i, o) :: v)) x) =
      crossingPassages ((i : ℕ) + 1) v.length o ((toPerm (ofWord v) x : ℕ) + 1) ++
        drawnPassages v (toPerm (ofWord v) x) := by
  rw [drawnPassages_cons, toPerm_ofWord_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  generalize toPerm (ofWord v) x = q
  congr 1
  have hne : left i ≠ right i := by simp [left, right, Fin.ext_iff]
  have h₁ : (q : ℕ) + 1 = (i : ℕ) + 1 ↔ q = left i := by simp [left, Fin.ext_iff]
  have h₂ : (q : ℕ) + 1 = (i : ℕ) + 1 + 1 ↔ q = right i := by simp [right, Fin.ext_iff]
  simp only [crossingPassages, h₁, h₂]
  by_cases hq : q = left i
  · simp [hq, hne.symm]
  by_cases hq' : q = right i
  · simp [hq', hne.symm]
  · simp [hq, hq', Equiv.swap_apply_of_ne_of_ne hq hq']

/-- A letter put on top keeps what is known. -/
theorem HasClosureThreads.addLetter {sg : ℕ → Bool} {v : BraidWord (2 * k + 1)}
    (i : Fin (2 * k + 1 - 1)) (o : Bool) {l r : List (TangleEnd Unit)} {a b : TangleEnd Unit}
    (hl : l.length = (i : ℕ) + 1)
    (hline : l ++ ([a, b] ++ r) = upEnd :: braidEnds (shortCircuitLine k) v)
    (hsg : sg v.length = crossingIsPositive a b o)
    {p : PartialCode ([] : List (TangleEnd Unit)) (l ++ ([a, b] ++ r))}
    (hp : HasClosureThreads sg v p) :
    HasClosureThreads sg ((i, o) :: v) (p.addCrossing l r a b o) := by
  have hc : p.1 = v.length := by simpa [PartialCode.signs] using congrArg List.length hp.signs
  have hsg' : sg p.1 = crossingIsPositive a b o := by rw [hc, hsg]
  have hend : ∀ x : Fin (2 * k + 1), (l ++ ([a, b] ++ r))[(toPerm (ofWord v) x : ℕ) + 1]? =
      some ((), decide (Odd (x : ℕ))) := fun x => by
    rw [hline, List.getElem?_cons_succ,
      getElem?_braidEnds _ (length_shortCircuitLine k) v x, getElem?_shortCircuitLine k x x.isLt]
  refine ⟨?_, (numFree_addCrossing _ _ _ _ _ p).trans hp.numFree, fun x y hxy hx => ?_,
    fun x hx => ?_⟩
  · rw [signs_addCrossing, hp.signs, ← hsg]
    exact (List.ofFn_succ_last (f := fun c : Fin (v.length + 1) => sg c)).symm
  · have h := (hp.pair x y hxy hx).addCrossing (o := o)
    have hy : Odd (y : ℕ) := hxy ▸ hx.add_one
    have h' := (h.addCrossing_start hsg' (hend x) (by simpa using hx)).addCrossing_end hsg'
      (hend y) (by simpa using hy)
    rw [hc, hl, ← val_toPerm_cons_add_one i o, ← val_toPerm_cons_add_one i o] at h'
    simpa only [drawnPassages_step, List.reverse_append, List.append_assoc] using h'
  · have h := (hp.last x hx).addCrossing (o := o)
    have h' := h.addCrossing_start hsg' (hend x) (by simp [hx])
    rw [hc, hl, ← val_toPerm_cons_add_one i o, ← drawnPassages_step,
      show crossingShift ((i : ℕ) + 1) v.length (firstSlot a b o) (.inr 0) = .inr 0 by
        simp [crossingShift]] at h'
    exact h'

/-- The minima give each strand without passages. -/
theorem joins_shortCircuitBottom : ∀ (k : ℕ) {j : ℕ} (l : List (TangleEnd Unit))
    (_ : l.length = 2 * j + 1) {t u : List (TangleEnd Unit)} (W : Word)
    (_ : W = (shortCircuitBottom k).map (Slice.whisker · l [])) (hW : IsPath t W u)
    (p : PartialCode [] t), p.Joins (.inr 0) (.inr l.length) →
      (∀ i < j, p.Joins (.inr (2 * i + 1)) (.inr (2 * i + 2))) →
      (p.addWord W hW).signs = p.signs ∧ (p.addWord W hW).numFree = p.numFree ∧
        (p.addWord W hW).Joins (.inr 0) (.inr (2 * (j + k) + 1)) ∧
        ∀ i < j + k, (p.addWord W hW).Joins (.inr (2 * i + 1)) (.inr (2 * i + 2))
  | 0, j, l, hl, t, u, W, hWeq, hW, p, h₀, hi => by
    subst hWeq
    cases hW
    have h₀' : p.Joins (.inr 0) (.inr (2 * (j + 0) + 1)) := by simpa [hl] using h₀
    exact ⟨rfl, rfl, h₀', hi⟩
  | k + 1, j, l, hl, t, u, W, hWeq, hW, p, h₀, hi => by
    rw [shortCircuitBottom, List.map_cons, List.map_map] at hWeq
    simp only [Function.comp_def, Slice.whisker_whisker, List.append_nil] at hWeq
    rw [show (⟨[], .cup downEnd, [downEnd]⟩ : Slice Unit (NoCoupon Unit)).whisker l [] =
      ⟨l, .cup downEnd, [downEnd]⟩ by simp [Slice.whisker]] at hWeq
    subst hWeq
    obtain ⟨e₁, h₂⟩ := hW
    subst e₁
    have ih := joins_shortCircuitBottom k (j := j + 1) (l ++ [downEnd, upEnd]) (by simp; omega)
      _ rfl h₂ (p.addCup l [downEnd] downEnd)
      (by
        have := joins_addCup l [downEnd] downEnd h₀
        simp [cupShift, hl] at this ⊢
        exact this)
      (fun i hij => by
        rcases Nat.lt_or_ge i j with hlt | hge
        · have := joins_addCup l [downEnd] downEnd (hi i hlt)
          simp only [cupShift, Sum.map_inr, hl, if_pos (show 2 * i + 1 < 2 * j + 1 by omega),
            if_pos (show 2 * i + 2 < 2 * j + 1 by omega)] at this
          exact this
        · obtain rfl : i = j := by omega
          have := joins_addCup_new l [downEnd] downEnd p
          rw [hl] at this
          exact this)
    rw [show j + 1 + k = j + (k + 1) by omega] at ih
    exact ⟨ih.1.trans (signs_addCup _ _ _ _).1, ih.2.1.trans (signs_addCup _ _ _ _).2, ih.2.2⟩

/-- The letters lengthen the strands. -/
theorem hasClosureThreads_braidSlices {sg : ℕ → Bool} : ∀ (v : BraidWord (2 * k + 1))
    (_ : ∀ (u : BraidWord (2 * k + 1)) (l : Fin (2 * k + 1 - 1) × Bool) (v' : BraidWord _),
      v = u ++ l :: v' → sg v'.length =
        (l.2 == (decide (Odd ((toPerm (ofWord v')).symm (left l.1) : ℕ)) ==
          decide (Odd ((toPerm (ofWord v')).symm (right l.1) : ℕ)))))
    {t u : List (TangleEnd Unit)} (W : Word)
    (_ : W = (braidSlices (shortCircuitLine k) v).map (Slice.whisker · [upEnd] []))
    (hW : IsPath t W u) (p : PartialCode [] t),
    HasClosureThreads sg ([] : BraidWord (2 * k + 1)) p →
      HasClosureThreads sg v (p.addWord W hW)
  | [], _, _, _, W, hWeq, hW, p, hp => by
    subst hWeq
    cases hW
    exact hp
  | (i, o) :: v, hsg, t, u, W, hWeq, hW, p, hp => by
    have hi := i.isLt
    set s := braidEnds (shortCircuitLine k) v with hs
    have hlen : s.length = 2 * k + 1 := by simp [hs]
    rw [braidSlices, List.map_append, ← hs,
      crossingAt_eq _ _ _ (show (i : ℕ) + 1 < s.length by omega),
      List.map_singleton] at hWeq
    rw [show (⟨s.take i, .crossing (s[(i : ℕ)]'(by omega)) (s[(i : ℕ) + 1]'(by omega)) o,
          s.drop (i + 2)⟩ : Slice Unit (NoCoupon Unit)).whisker [upEnd] [] =
        ⟨upEnd :: s.take i, .crossing (s[(i : ℕ)]'(by omega)) (s[(i : ℕ) + 1]'(by omega)) o,
          s.drop (i + 2)⟩ by simp [Slice.whisker]] at hWeq
    subst hWeq
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1 hW
    obtain ⟨e₁, e₂⟩ := h₂
    subst e₁
    cases e₂
    rw [PartialCode.addWord_append _ [_] h₁ (show IsPath _ [_] _ from ⟨rfl, rfl⟩)]
    have ih := hasClosureThreads_braidSlices v
      (fun u' l v' h => hsg ((i, o) :: u') l v' (by rw [h]; rfl)) _ rfl h₁ p hp
    have hend : ∀ (q : Fin (2 * k + 1)) (h : (q : ℕ) < s.length),
        s[(q : ℕ)].2 = decide (Odd ((toPerm (ofWord v)).symm q : ℕ)) := fun q h => by
      have := getElem?_braidEnds _ (length_shortCircuitLine k) v ((toPerm (ofWord v)).symm q)
      rw [Equiv.apply_symm_apply, getElem?_shortCircuitLine k _ (Fin.isLt _), ← hs,
        List.getElem?_eq_getElem h] at this
      rw [Option.some.inj this]
    refine HasClosureThreads.addLetter i o (by simp; omega) ?_ ?_ ih
    · simp only [List.cons_append, List.nil_append]
      rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
    · rw [hsg [] (i, o) v rfl, crossingIsPositive]
      exact congrArg _ (congrArg₂ _ (hend (left i) (by simp [left]; omega)).symm
        (hend (right i) (by simp [right]; omega)).symm)

/-- The maxima put the strands one after the other and close them up. -/
theorem closeUp_shortCircuitTop {sg : ℕ → Bool} {S : ℕ → List (ℕ × Bool)} :
    ∀ (m : ℕ) (R : List (ℕ × Bool)) {t : List (TangleEnd Unit)} (W : Word)
      (_ : W = (shortCircuitTop m).map (Slice.whisker · [upEnd] []) ++ [⟨[], .cap upEnd, []⟩])
      (hW : IsPath t W []) (p : PartialCode [] t),
      (∀ j < m, p.Thread sg (.inr (2 * j + 1)) (S (2 * j) ++ S (2 * j + 1)) (.inr (2 * j + 2))) →
      p.Thread sg (.inr (2 * m + 1)) R (.inr 0) → p.numFree = 0 →
      let T := (List.range (2 * m)).flatMap S ++ R
      (p.addWord W hW).signs = p.signs ∧
        (p.addWord W hW).numFree = (if T = [] then 1 else 0) ∧
        ∀ i (h : i < T.length), (p.addWord W hW).Joins (exitPlace sg T[i])
          (entryPlace sg (T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega))))
  | 0, R, t, W, hWeq, hW, p, _, hR, hn => by
    subst hWeq
    obtain ⟨e₁, e₂⟩ := hW
    subst e₁
    obtain ⟨hfree, hjoin⟩ := Thread.closeUp (l := []) (a := upEnd) (r := []) hR
    refine ⟨signs_addCap [] [] upEnd p, hfree.trans ?_, hjoin⟩
    exact (congrArg (· + _) hn).trans (Nat.zero_add _)
  | m + 1, R, t, W, hWeq, hW, p, hB, hR, hn => by
    rw [shortCircuitTop_succ, List.map_cons, List.cons_append,
      show (⟨shortCircuitLine m, .cap upEnd, []⟩ : Slice Unit (NoCoupon Unit)).whisker [upEnd] [] =
        ⟨[upEnd] ++ shortCircuitLine m, .cap upEnd, []⟩ by simp [Slice.whisker]] at hWeq
    subst hWeq
    obtain ⟨e₁, h₂⟩ := hW
    subst e₁
    have hl : ([upEnd] ++ shortCircuitLine m : List (TangleEnd Unit)).length = 2 * m + 2 := by
      simp
    have hkeep : ∀ j < m, (p.addCap ([upEnd] ++ shortCircuitLine m) [] upEnd).Thread sg
        (.inr (2 * j + 1)) (S (2 * j) ++ S (2 * j + 1)) (.inr (2 * j + 2)) := fun j hj => by
      have := Thread.addCap_of_kept (l := [upEnd] ++ shortCircuitLine m) (r := []) (a := upEnd)
        (hB j (by omega)) (by simp; omega) (by simp; omega)
      simp only [capShift, Sum.map_inr, hl, if_pos (show 2 * j + 1 < 2 * m + 2 by omega),
        if_pos (show 2 * j + 2 < 2 * m + 2 by omega)] at this
      exact this
    have hjoin : (p.addCap ([upEnd] ++ shortCircuitLine m) [] upEnd).Thread sg
        (.inr (2 * m + 1)) (S (2 * m) ++ S (2 * m + 1) ++ R) (.inr 0) := by
      have := Thread.addCap (l := [upEnd] ++ shortCircuitLine m) (r := []) (a := upEnd)
        (p := p) (L' := R) (y := .inr 0) (by rw [hl]; exact hR) (by simp)
        (x := .inr (2 * m + 1)) (by rw [hl]; exact hB m (by omega)) (by simp)
      simp only [capShift, Sum.map_inr, hl, if_pos (show 2 * m + 1 < 2 * m + 2 by omega),
        if_pos (show 0 < 2 * m + 2 by omega)] at this
      exact this
    have hfree : (p.addCap ([upEnd] ++ shortCircuitLine m) [] upEnd).numFree = 0 := by
      obtain ⟨z, hz, hz'⟩ := (hB m (by omega)).exists_last
      refine (numFree_addCap_of_joins_ne _ [] upEnd (y := z)
        (by rw [hl]; exact hz.symm) ?_ ?_).trans
        hn <;> rcases hz' with rfl | ⟨s, rfl⟩ <;> simp
    have ih := closeUp_shortCircuitTop m (S (2 * m) ++ S (2 * m + 1) ++ R) _ rfl h₂ _ hkeep hjoin
      hfree
    have hT : (List.range (2 * m)).flatMap S ++ (S (2 * m) ++ S (2 * m + 1) ++ R) =
        (List.range (2 * (m + 1))).flatMap S ++ R := by
      simp [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ]
    simp only [hT] at ih
    exact ⟨ih.1.trans (signs_addCap _ _ _ p), ih.2⟩

end SlicedTangle

namespace SlicedTangle

open BraidGroup PartialCode

variable {k : ℕ}

/-- The code of the closed word follows the passages in the order of the closure. -/
theorem code_closeLong_shortCircuitWord {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureBraidGroup (2 * k + 1)) (W : CodeValue.Word)
    (hWeq : W = closeLong (shortCircuitWord w))
    (hW : IsPath ([] : List (TangleEnd Unit)) W []) :
    let p := (PartialCode.initial []).addWord W hW
    let T := (closurePassages w).map (drawnPassage w)
    p.signs = List.ofFn (fun c : Fin w.length => drawnSign w c) ∧
      p.numFree = (if T = [] then 1 else 0) ∧
      ∀ i (h : i < T.length), p.Joins (exitPlace (drawnSign w) T[i])
        (entryPlace (drawnSign w) (T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)))) := by
  simp only [closeLong, shortCircuitWord, List.map_append, List.append_assoc] at hWeq
  subst hWeq
  obtain ⟨-, hrest⟩ := hW
  obtain ⟨m, hbot, hrest'⟩ := isPath_append_iff.1 hrest
  obtain ⟨m', hbraid, htop⟩ := isPath_append_iff.1 hrest'
  simp only [PartialCode.addWord]
  rw [PartialCode.addWord_append _ _ hbot (hbraid.append htop),
    PartialCode.addWord_append _ _ hbraid htop]
  let p₁ := PartialCode.addCup [] [] upEnd (PartialCode.initial ([] : List (TangleEnd Unit)))
  have h₁ : p₁.Joins (.inr 0) (.inr 1) := joins_addCup_new [] [] upEnd _
  obtain ⟨hs, hn, h₀, hpair⟩ := joins_shortCircuitBottom k (j := 0) [upEnd] rfl _ rfl hbot p₁
    h₁ (fun i hi => absurd hi (Nat.not_lt_zero i))
  set p₂ := PartialCode.addWord _ hbot p₁
  have hp₁s : p₁.signs = [] ∧ p₁.numFree = 0 := ⟨rfl, rfl⟩
  have start : HasClosureThreads (drawnSign w) ([] : BraidWord (2 * k + 1)) p₂ := by
    refine ⟨(hs.trans hp₁s.1).trans (by simp), hn.trans hp₁s.2, fun x y hxy hx => ?_,
      fun x hx => ?_⟩
    · obtain ⟨i, hi⟩ := hx.two_dvd
      have := y.isLt
      simp only [ofWord_nil, map_one, Equiv.Perm.one_apply, drawnPassages, strandPassages,
        List.map_nil, List.append_nil, List.reverse_nil, Thread, ← hxy]
      simpa [hi] using hpair i (by omega)
    · simp only [ofWord_nil, map_one, Equiv.Perm.one_apply, drawnPassages, strandPassages,
        List.map_nil, Thread, hx]
      simpa using h₀.symm
  have braid := hasClosureThreads_braidSlices w (fun u l v h => by
    subst h
    have hlt : v.length < (u ++ l :: v).length := by simp; omega
    rw [show drawnSign _ v.length = closureSign _ (Fin.rev ⟨_, hlt⟩) from dif_pos hlt]
    exact closureSign_append_cons hw _ (by simp [Fin.val_rev])) _ rfl hbraid p₂ start
  have hone : toPerm (ofWord w) = 1 := MonoidHom.mem_ker.1 hw
  let S : ℕ → List (ℕ × Bool) := fun j =>
    if h : j < 2 * k + 1 then
      (if Even j then drawnPassages w ⟨j, h⟩ else (drawnPassages w ⟨j, h⟩).reverse)
    else []
  have hpairs : ∀ j < k, (PartialCode.addWord _ hbraid p₂).Thread (drawnSign w) (.inr (2 * j + 1))
      (S (2 * j) ++ S (2 * j + 1)) (.inr (2 * j + 2)) := fun j hj => by
    have := braid.pair ⟨2 * j, by omega⟩ ⟨2 * j + 1, by omega⟩ rfl (by simp)
    simp only [S, dif_pos (show 2 * j < 2 * k + 1 by omega),
      dif_pos (show 2 * j + 1 < 2 * k + 1 by omega), if_pos (even_two_mul j),
      if_neg (Nat.not_even_two_mul_add_one j)]
    simp only [hone, Equiv.Perm.one_apply] at this
    exact this
  have hlast : (PartialCode.addWord _ hbraid p₂).Thread (drawnSign w) (.inr (2 * k + 1)) (S (2 * k))
      (.inr 0) := by
    simpa [hone, S] using braid.last ⟨2 * k, by omega⟩ rfl
  obtain ⟨hs', hn', hj⟩ := closeUp_shortCircuitTop (S := S) k (S (2 * k)) _ rfl htop _ hpairs
    hlast braid.numFree
  have hflat : (List.range (2 * k)).flatMap S ++ S (2 * k) =
      (closurePassages w).map (drawnPassage w) := by
    rw [show (List.range (2 * k)).flatMap S ++ S (2 * k) = (List.range (2 * k + 1)).flatMap S by
      simp [List.range_succ], ← List.map_coe_finRange_eq_range, List.flatMap_map,
      closurePassages, List.map_flatten, List.map_map, List.flatMap]
    refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
    by_cases hev : Even (j : ℕ)
    · simp only [Function.comp_apply, S, dif_pos j.isLt, if_pos hev, drawnPassages]
    · simp only [Function.comp_apply, S, dif_pos j.isLt, if_neg hev, drawnPassages,
        List.map_reverse]
  simp only [hflat] at hn' hj
  exact ⟨hs'.trans braid.signs, hn', hj⟩

/-- The closed word of a short-circuit closure draws the short-circuit diagram. -/
theorem isIso_linkDiagram_shortCircuitWord {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureBraidGroup (2 * k + 1)) :
    (⟨closeLong (shortCircuitWord w), isPath_closeLong (isPath_shortCircuitWord hw)⟩ :
      SlicedTangle Unit (NoCoupon Unit) [] []).linkDiagram.IsIso (knotShortCircuitDiagram w) := by
  let ρ : Fin w.length × Bool ≃ Fin w.length × Bool := Equiv.prodCongr Fin.revPerm (.refl _)
  let G : GaussDiagram :=
    { closureGauss w with
      next := ρ.permCongr (closurePassages w).formPerm
      isPositive := closureSign w ∘ Fin.rev }
  have hGiso : G.IsIso (closureGauss w) := by
    refine ⟨rfl, Fin.revPerm, fun c => rfl, fun x => ?_⟩
    show (closurePassages w).formPerm (ρ x) = ρ (ρ ((closurePassages w).formPerm (ρ.symm x)))
    have hρ : ρ.symm = ρ := rfl
    rw [hρ]
    exact (show ∀ y, ρ (ρ y) = y from fun y => by
      simp [ρ, Prod.map, Fin.rev_rev]) _ |>.symm
  obtain ⟨hsigns, hfree, hjoins⟩ :=
    code_closeLong_shortCircuitWord hw _ rfl (isPath_closeLong (isPath_shortCircuitWord hw))
  refine (linkDiagram_isIso_of_joins _ G.toLinkDiagram ?_ ?_ ?_).trans hGiso.toLinkDiagram
  · refine hsigns.trans (congrArg List.ofFn (funext fun c => ?_))
    simp [drawnSign, G, GaussDiagram.toLinkDiagram]
    rfl
  · refine hfree.trans ?_
    have : (closurePassages w).map (drawnPassage w) = [] ↔ w.length = 0 := by
      constructor
      · intro h
        by_contra h0
        have := List.map_eq_nil_iff.1 h ▸
          mem_closurePassages w (⟨0, Nat.pos_of_ne_zero h0⟩, true)
        simp at this
      · intro h
        rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
        exact fun x _ => absurd x.1.isLt (by omega)
    simp [G, closureGauss, GaussDiagram.toLinkDiagram, this]
  · have hsucc : ∀ v, (PartialCode.addWord (closeLong (shortCircuitWord w))
        (isPath_closeLong (isPath_shortCircuitWord hw))
        (PartialCode.initial ([] : List (TangleEnd Unit)))).Joins
        (.inl ((G.outEnd v).1.1, (G.outEnd v).2))
        (.inl ((G.inEnd (G.next v)).1.1, (G.inEnd (G.next v)).2)) := by
      intro v
      obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem (mem_closurePassages w (ρ.symm v))
      have hnext : G.next v = ρ ((closurePassages w)[(i + 1) % (closurePassages w).length]'
          (Nat.mod_lt _ (by omega))) := by
        show ρ ((closurePassages w).formPerm (ρ.symm v)) = _
        rw [← hvi, List.formPerm_apply_getElem _ (nodup_closurePassages w)]
      have := hjoins i (by simpa using hi)
      simp only [List.getElem_map, List.length_map] at this
      rw [hnext, show v = ρ ((closurePassages w)[i]) from
        (ρ.apply_symm_apply v).symm.trans (congrArg ρ hvi).symm]
      have hsg : ∀ c : Fin w.length, drawnSign w (c : ℕ) = G.isPositive c := fun c => dif_pos c.isLt
      simp only [exitPlace, entryPlace, drawnPassage, hsg] at this
      exact this
    intro x
    rcases G.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · show PartialCode.Joins _ _ (.inl ((G.edgeFun (G.inEnd v)).1.1, (G.edgeFun (G.inEnd v)).2))
      rw [G.edgeFun_inEnd]
      simpa using (hsucc (G.next.symm v)).symm
    · show PartialCode.Joins _ _ (.inl ((G.edgeFun (G.outEnd v)).1.1, (G.edgeFun (G.outEnd v)).2))
      rw [G.edgeFun_outEnd]
      exact hsucc v

end SlicedTangle

namespace BraidGroup

open SlicedTangle

variable {k : ℕ}

/-- The short-circuit diagram of a pure braid word is planar. -/
theorem isPlanar_knotShortCircuitDiagram {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureBraidGroup (2 * k + 1)) : (knotShortCircuitDiagram w).IsPlanar :=
  (isIso_linkDiagram_shortCircuitWord hw).toUnoriented.isPlanar_iff.1
    (SlicedTangle.isPlanar_linkDiagram _)

/-- The short-circuit diagram of a pure braid word has the closed word as a value. -/
theorem exists_hasValue_knotShortCircuitDiagram {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureBraidGroup (2 * k + 1)) :
    ∃ v, (knotShortCircuitDiagram w).HasValue v ∧
      PlainIsotopic [] [] v (closeLong (shortCircuitWord w)) := by
  obtain ⟨v, hv, i⟩ := SlicedTangle.exists_hasValue_linkDiagram
    ⟨closeLong (shortCircuitWord w), isPath_closeLong (isPath_shortCircuitWord hw)⟩
  exact ⟨v, LinkDiagram.HasValue.of_isIso (isIso_linkDiagram_shortCircuitWord hw).symm hv, i⟩

theorem numComponents_knotShortCircuitDiagram (w : BraidWord (2 * k + 1)) :
    (knotShortCircuitDiagram w).numComponents = 1 := by
  show (closureGauss w).toLinkDiagram.numComponents = 1
  rw [← LinkDiagram.numCircles_gaussDiagram, GaussDiagram.gaussDiagram_toLinkDiagram_eq,
    numCircles_closureGauss]

/-- The closed word of the short-circuit closure of a pure braid word is the word of a knot. -/
theorem exists_knot_shortCircuit {w : BraidWord (2 * k + 1)}
    (hw : ofWord w ∈ pureBraidGroup (2 * k + 1)) :
    ∃ K : Knot, K.HasWord (closeLong (shortCircuitWord w)) := by
  obtain ⟨v, hv, i⟩ := exists_hasValue_knotShortCircuitDiagram hw
  obtain ⟨K, -, hK⟩ := Knot.exists_hasWord_of_isPlanar (isPlanar_knotShortCircuitDiagram hw)
    (numComponents_knotShortCircuitDiagram w) hv
  exact ⟨K, hK.congr i⟩

/-- A knot is the short-circuit closure of a pure braid exactly when the closed word of a word for
the braid is a word of the knot. -/
theorem isKnotShortCircuitClosure_iff {β : BraidGroup (2 * k + 1)}
    (hβ : β ∈ pureBraidGroup (2 * k + 1)) {K : Knot} :
    IsKnotShortCircuitClosure β K ↔
      ∃ w, ofWord w = β ∧ K.HasWord (closeLong (shortCircuitWord w)) := by
  constructor
  · rintro ⟨-, w, rfl, hK⟩
    obtain ⟨v, hv, i⟩ := exists_hasValue_knotShortCircuitDiagram hβ
    exact ⟨w, rfl, Knot.hasWord_of_hasValue hK hv i⟩
  · rintro ⟨w, rfl, hK⟩
    obtain ⟨v, hv, i⟩ := exists_hasValue_knotShortCircuitDiagram hβ
    obtain ⟨K', hK', hK'v⟩ := Knot.exists_hasWord_of_isPlanar (isPlanar_knotShortCircuitDiagram hβ)
      (numComponents_knotShortCircuitDiagram w) hv
    exact ⟨hβ, w, rfl, (LinkDiagram.represents_iff_of_isIsotopic
      (hK'v.isIsotopic hK i)).1 hK'⟩

end BraidGroup

end Canon
