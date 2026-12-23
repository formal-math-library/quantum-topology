import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.KinkChain
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlideWord
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairCable
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.DrawnSite

/-!
# Sliding over the last strand keeps the classes

A braid whose last strand runs a loop around the others is written with a crossing of the last
strand with its neighbour and with kinks that give the last component its framing number. The slide
at that crossing doubles the last component; the chain of doubled kinks becomes that many full
twists of the pair, and one destabilisation leaves the pair loop.

## Main results

* `Canon.BraidGroup.closureClass_pairSlide`: sliding over the last strand keeps the classes.
-/

noncomputable section

namespace Canon

open CableFormula BraidGroup BraidWord

namespace BraidWord

/-- A cable with single strands is the braid. -/
theorem cableValue_of_forall_eq_one {n : ℕ} :
    ∀ (w : BraidWord n) (s : Fin n → ℕ), (∀ p, s p = 1) → cableValue n w s = ofWord w
  | [], s, _ => by simp [cableValue_nil, ofWord]
  | (i, b) :: w, s, hs => by
    have hst : blockStart s (left i) = i := by
      rw [blockStart, Finset.sum_congr rfl fun p _ => hs p]
      simp [left]
    rw [cableValue_cons, ofWord_cons,
      cableValue_of_forall_eq_one w (s ∘ Equiv.swap (left i) (right i)) fun p => hs _]
    congr 1
    simp [blockGrid, hs, hst, gridLetters, rowLetters, lettersValue, letterElement,
      natGen_of_lt i.isLt]

theorem blockStart_pairSizes_of_le {m k : ℕ} {q : Fin k} (hq : (q : ℕ) ≤ m) :
    blockStart (pairSizes m) q = q := by
  rw [blockStart, Finset.sum_congr rfl (g := fun _ => 1) fun p hp => show pairSizes m p = 1 from
    if_pos ((Fin.lt_def.1 (Finset.mem_Iio.1 hp)).trans_le hq)]
  simp

theorem le_blockStart_pairSizes {m k : ℕ} {q : Fin k} (hq : m ≤ (q : ℕ)) :
    m ≤ blockStart (pairSizes m) q := by
  have h : blockStart (pairSizes m) (⟨m, hq.trans_lt q.isLt⟩ : Fin k) ≤
      blockStart (pairSizes m) q :=
    Finset.sum_le_sum_of_subset fun p hp => Finset.mem_Iio.2
      ((Finset.mem_Iio.1 hp).trans_le (Fin.le_def.2 hq))
  rwa [blockStart_pairSizes_of_le (k := k) (le_refl m)] at h

end BraidWord

namespace BraidGroup

variable {n : ℕ} {κ : Type*}

theorem toPerm_pairLoop (u : FreeGroup (Fin n)) : toPerm (pairLoop n u) = 1 := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [pairLoop_of, map_mul, toPerm_inclusion _ _ (toPerm_lastLoop _ i), toPerm_lastLoop, one_mul]
  | inv_of i ih => simp [ih]
  | mul x y hx hy => simp [hx, hy]

theorem toPerm_natGen_zpow_two_mul (N i : ℕ) (r : ℤ) : toPerm (natGen N i ^ (2 * r)) = 1 := by
  rw [zpow_mul, map_zpow, zpow_two, ← pow_two, toPerm_natGen_sq, one_zpow]

/-- A loop of the last strand turns twice with the strand it goes around. -/
theorem crossingCount_lastLoop (z : Sym2 κ) : ∀ (d : ℕ) (k : Fin n), (k : ℕ) + d + 1 = n →
    ∀ f : Fin (n + 1) → κ,
      crossingCount (lastLoop n k) f z = 2 * pairIndicator z (f k.castSucc) (f (Fin.last n))
  | 0, k, hk, f => by
    have hw : natGen (n + 1) k ^ 2 =
        ofWord ([(⟨k, by omega⟩, true), (⟨k, by omega⟩, true)] : BraidWord (n + 1)) := by
      simp [ofWord, pow_two, natGen_of_lt (show (k : ℕ) < n + 1 - 1 by omega)]
    have hr : Fin.last n = (⟨k + 1, by omega⟩ : Fin (n + 1)) := Fin.ext (by simp; omega)
    rw [lastLoop_of_succ_eq (show (k : ℕ) + 1 = n by omega), hw, crossingCount_ofWord, hr]
    simp [crossingLabelSum, labelBelow, left, right, two_mul, pairIndicator_comm z (f ⟨k + 1, _⟩)]
    rfl
  | d + 1, k, hk, f => by
    have h : (k : ℕ) + 1 < n := by omega
    set a := natGen (n + 1) k
    have ha : toPerm a = Equiv.swap k.castSucc ⟨k + 1, by omega⟩ := toPerm_natGen n k.isLt
    have hcount := crossingCount_conj (lastLoop n ⟨k + 1, h⟩) a (f := f ∘ toPerm a⁻¹)
      (fun p => by rw [toPerm_lastLoop, Equiv.Perm.one_apply]) z
    rw [lastLoop_eq_conj_succ h]
    rw [show (f ∘ ⇑(toPerm a⁻¹)) ∘ ⇑(toPerm a) = f from funext fun p => by simp] at hcount
    rw [hcount, crossingCount_lastLoop z d ⟨k + 1, h⟩ (by simp only; omega)]
    simp only [Function.comp_apply, map_inv, ha, Equiv.swap_inv]
    rw [show (⟨k + 1, h⟩ : Fin n).castSucc = (⟨k + 1, by omega⟩ : Fin (n + 1)) from rfl,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (x := Fin.last n)
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))]

/-- The crossings of two labels along a loop of the outer strand. -/
theorem crossingCount_outerLoop (f : Fin (n + 2) → κ) (z : Sym2 κ)
    (η : FreeGroup (Fin n) →* Multiplicative ℤ)
    (hη : ∀ i, (η (FreeGroup.of i)).toAdd =
      pairIndicator z (f i.castSucc.castSucc) (f (Fin.last (n + 1))))
    (u : FreeGroup (Fin n)) :
    crossingCount (outerLoop n u) f z = 2 * (η u).toAdd := by
  have hmul : ∀ x y, crossingCount (outerLoop n (x * y)) f z =
      crossingCount (outerLoop n x) f z + crossingCount (outerLoop n y) f z := fun x y => by
    rw [map_mul, crossingCount_mul, toPerm_outerLoop, Equiv.Perm.coe_one, Function.comp_id]
  have hone : crossingCount (outerLoop n 1) f z = 0 := by
    rw [map_one, ← ofWord_nil, crossingCount_ofWord]; rfl
  induction u using FreeGroup.induction_on with
  | C1 => rw [hone, map_one]; rfl
  | of i =>
    rw [outerLoop_of, hη,
      crossingCount_lastLoop z (n - i) i.castSucc (by simp) f]
  | inv_of i ih =>
    have := hmul (FreeGroup.of i) (FreeGroup.of i)⁻¹
    rw [mul_inv_cancel, hone, ih] at this
    simp only [map_inv, toAdd_inv] at this ⊢
    linarith
  | mul x y hx hy => rw [hmul, hx, hy, map_mul, toAdd_mul]; ring

/-- The framing numbers of a slide move with those before it along the permutation. -/
theorem slideFraming_sub_apply_toPerm (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n))
    (φ : Fin (n + 2) → ℤ) (p : Fin (n + 2)) :
    slideFraming X u φ (toPerm (inclusion (n + 1).le_succ X) p) -
        φ (toPerm (inclusion (n + 1).le_succ X) p) = slideFraming X u φ p - φ p := by
  induction p using Fin.lastCases with
  | last => rw [toPerm_inclusion_last]
  | cast p =>
    classical
    rw [toPerm_inclusion_castSucc]
    simp only [slideFraming, Fin.lastCases_castSucc, add_sub_cancel_left]
    split_ifs with h₁ h₂ h₂ <;> simp_all [Equiv.Perm.sameCycle_apply_right]

section SlideWord

variable {X : BraidGroup (n + 1)} {u : FreeGroup (Fin n)} {v : BraidWord (n + 1 + 1)}
  (hv : ofWord v = inclusion (n + 1).le_succ X * outerLoop n u) (o : Bool) (N : ℕ)

include hv

theorem toPerm_slideWord : toPerm (ofWord v) = toPerm (inclusion (n + 1).le_succ X) := by
  rw [hv, map_mul, toPerm_outerLoop, mul_one]

theorem toPerm_slideWord_last : toPerm (ofWord v) (Fin.last (n + 1)) = Fin.last (n + 1) := by
  rw [toPerm_slideWord hv, toPerm_inclusion_last]

/-- The last strand and its kinks close to one component. -/
theorem sameCycle_slideWord_last_iff (q : Fin (n + 1 + N + 1)) :
    (toPerm (ofWord (addKinks v o N))).SameCycle
        (Fin.castLE (by omega) (Fin.last (n + 1))) q ↔ n + 1 ≤ (q : ℕ) := by
  have hlast := toPerm_slideWord_last hv
  refine ⟨fun h => ?_, fun h => ((addKinks v o N).componentAt_eq_iff _ _).1
    ((apply_addKinks_of_invariant hlast o N
      fun q => (addKinks v o N).componentAt_toPerm q).1 q h).symm⟩
  have := apply_eq_of_sameCycle (f := fun q : Fin (n + 1 + N + 1) => decide ((q : ℕ) < n + 1))
    (fun q => decide_eq_decide.2 (toPerm_addKinks_lt_iff hlast o N q)) h
  simpa using this

/-- The component of the neighbour consists of the cycle of its position. -/
theorem sameCycle_slideWord_neighbour_iff (p : Fin (n + 1)) :
    (toPerm (ofWord (addKinks v o N))).SameCycle
        (Fin.castLE (by omega) (toPerm X (Fin.last n)).castSucc)
        (Fin.castLE (by omega : n + 1 + 1 ≤ n + 1 + N + 1) p.castSucc) ↔
      (toPerm X).SameCycle (Fin.last n) p := by
  have hlast := toPerm_slideWord_last hv
  refine ⟨fun h => ?_, fun h => ?_⟩
  · set S : Fin (n + 1 + 1) → Prop :=
      Fin.lastCases False fun p => (toPerm X).SameCycle (Fin.last n) p
    have hS : ∀ p, S (toPerm (ofWord v) p) = S p := fun p => by
      rw [toPerm_slideWord hv]
      induction p using Fin.lastCases with
      | last => rw [toPerm_inclusion_last]
      | cast p => simp [S, toPerm_inclusion_castSucc, Equiv.Perm.sameCycle_apply_right]
    have := apply_eq_of_sameCycle
      (f := fun q : Fin (n + 1 + N + 1) => S ⟨min (q : ℕ) (n + 1), by omega⟩)
      (apply_min_toPerm_addKinks hlast o hS N) h
    have hmin : ∀ x : Fin (n + 1), (⟨min (Fin.castLE (by omega : n + 1 + 1 ≤ n + 1 + N + 1)
        x.castSucc : ℕ) (n + 1), by omega⟩ : Fin (n + 1 + 1)) = x.castSucc :=
      fun x => Fin.ext (by have := x.isLt; simp)
    simp only [hmin, S, Fin.lastCases_castSucc, Equiv.Perm.sameCycle_apply_right] at this
    exact this.mp (Equiv.Perm.SameCycle.refl _ _)
  · refine ((addKinks v o N).componentAt_eq_iff _ _).1 (apply_eq_of_sameCycle
      (f := fun p : Fin (n + 1) => (addKinks v o N).componentAt (Fin.castLE (by omega) p.castSucc))
      (fun p => ?_) (Equiv.Perm.sameCycle_apply_left.2 h))
    have := (apply_addKinks_of_invariant hlast o N
      fun q => (addKinks v o N).componentAt_toPerm q).2 p.castSucc
    rwa [toPerm_slideWord hv, toPerm_inclusion_castSucc] at this

theorem componentAt_slideWord_ne (p : Fin (n + 1)) :
    (addKinks v o N).componentAt (Fin.castLE (by omega) p.castSucc) ≠
      (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1))) := fun h => by
  have := (sameCycle_slideWord_last_iff hv o N _).1
    (((addKinks v o N).componentAt_eq_iff _ _).1 h.symm)
  simp at this
  omega

/-- The crossings of a pair of labels with the label of the last strand among them. -/
theorem crossingCount_slideWord (z : Sym2 (Fin (addKinks v o N).closedLink.numComponents))
    (η : FreeGroup (Fin n) →* Multiplicative ℤ)
    (hz : (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1))) ∈ z)
    (hη : ∀ i, (η (FreeGroup.of i)).toAdd = pairIndicator z
      ((addKinks v o N).componentAt (Fin.castLE (by omega) i.castSucc.castSucc))
      ((addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1))))) :
    crossingCount (ofWord (addKinks v o N)) (addKinks v o N).componentAt z = 2 * (η u).toAdd +
      N * (if o then 1 else -1) * pairIndicator z
        ((addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1))))
        ((addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) := by
  have hlast := toPerm_slideWord_last hv
  rw [crossingCount_addKinks hlast o z N fun q => (addKinks v o N).componentAt_toPerm q]
  nth_rw 1 [hv]
  rw [crossingCount_mul, crossingCount_inclusion,
    crossingCount_eq_zero_of_forall_ne X
      (((addKinks v o N).componentAt ∘ Fin.castLE _) ∘ Fin.castSucc) hz
      fun p => componentAt_slideWord_ne hv o N p, zero_add, mul_assoc]
  refine congrArg₂ (· + ·) ?_ rfl
  refine (crossingCount_outerLoop _ z η (fun i => ?_) u)
  have e : ∀ p, (((addKinks v o N).componentAt ∘ Fin.castLE (by omega)) ∘
      toPerm (inclusion (n + 1).le_succ X)) p =
        (addKinks v o N).componentAt (Fin.castLE (by omega : n + 1 + 1 ≤ n + 1 + N + 1) p) :=
    fun p => by
      have := (apply_addKinks_of_invariant hlast o N
        fun q => (addKinks v o N).componentAt_toPerm q).2 p
      rwa [toPerm_slideWord hv] at this
  rw [hη i, e, e]

theorem crossingCount_slideWord_self :
    crossingCount (ofWord (addKinks v o N)) (addKinks v o N).componentAt
      s((addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1))),
        (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) =
      N * (if o then 1 else -1) := by
  rw [crossingCount_slideWord hv o N _ 1 (by simp) fun i => ?_]
  · simp [pairIndicator]
  · rw [pairIndicator, if_neg]
    · rfl
    · exact fun h => componentAt_slideWord_ne hv o N i.castSucc (by
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h)

theorem crossingCount_slideWord_neighbour :
    crossingCount (ofWord (addKinks v o N)) (addKinks v o N).componentAt
      s((addKinks v o N).componentAt (Fin.castLE (by omega) (toPerm X (Fin.last n)).castSucc),
        (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) =
      2 * (loopWinding X u).toAdd := by
  rw [crossingCount_slideWord hv o N _ (loopWinding X) (by simp) fun i => ?_]
  · have hne : s((addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1))),
          (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) ≠
        s((addKinks v o N).componentAt (Fin.castLE (by omega) (toPerm X (Fin.last n)).castSucc),
          (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) := fun h => by
      refine componentAt_slideWord_ne hv o N (toPerm X (Fin.last n)) ?_
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩ <;> exact h.symm
    rw [pairIndicator, if_neg hne, mul_zero, add_zero]
  · rw [loopWinding, FreeGroup.lift_apply_of, toAdd_ofAdd, pairIndicator]
    have hiff : (toPerm X).SameCycle (Fin.last n) i.castSucc ↔
        s((addKinks v o N).componentAt (Fin.castLE (by omega) i.castSucc.castSucc),
          (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) =
        s((addKinks v o N).componentAt (Fin.castLE (by omega) (toPerm X (Fin.last n)).castSucc),
          (addKinks v o N).componentAt (Fin.castLE (by omega) (Fin.last (n + 1)))) := by
      rw [← sameCycle_slideWord_neighbour_iff hv o N i.castSucc,
        ← (addKinks v o N).componentAt_eq_iff, Sym2.congr_left]
      exact eq_comm
    split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd (hiff.1 h₁) h₂ |
      exact absurd (hiff.2 h₂) h₁

end SlideWord

/-- The letters of the cable of a word with a crossing of the last strand over its neighbour and
back, and of its part above the second crossing. -/
theorem blockLetters_crossingWord (Xw : BraidWord (n + 1)) (lw : BraidWord (n + 2)) :
    blockLetters (((Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2)) : BraidWord (n + 2)) ++
        ([((⟨n, by omega⟩ : Fin (n + 2 - 1)), false)] : BraidWord (n + 2)) : BraidWord (n + 2))
        (pairSizes (n + 1)) =
      blockLetters (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) : BraidWord (n + 2))
          (pairSizes (n + 1)) ++ [(n, false), (n + 1, false)] ∧
    blockLetters ((((Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2)) : BraidWord (n + 2)) ++
        ([((⟨n, by omega⟩ : Fin (n + 2 - 1)), false)] : BraidWord (n + 2)) : BraidWord (n + 2)) ++
        ((((⟨n, by omega⟩ : Fin (n + 2 - 1)), true) :: lw) : BraidWord (n + 2)) : BraidWord (n + 2))
        (pairSizes (n + 1)) =
      (blockLetters (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) : BraidWord (n + 2))
          (pairSizes (n + 1)) ++ [(n, false), (n + 1, false)]) ++
        ([(n + 1, true), (n, true)] ++ blockLetters lw (pairSizes (n + 1))) := by
  let e : Fin (n + 2 - 1) := ⟨n, by omega⟩
  set Xw' : BraidWord (n + 2) := Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2)
  set s₀ : Fin (n + 2) → ℕ := pairSizes (n + 1)
  set π := toPerm (ofWord Xw')
  have hπ : ∀ p : Fin (n + 2), ((π p : ℕ) < n + 1 ↔ (p : ℕ) < n + 1) := fun p => by
    rw [show π = toPerm (inclusion (n + 1).le_succ (ofWord Xw)) from
      congrArg toPerm (ofWord_map_inclusion _ _ _ fun _ => rfl)]
    induction p using Fin.lastCases with
    | last => rw [toPerm_inclusion_last]
    | cast p => rw [toPerm_inclusion_castSucc]; simp [Fin.is_le]
  have hs₀ : ∀ p, s₀ (π p) = s₀ p := fun p => if_congr (hπ p) rfl rfl
  have hel : left e = (Fin.last n).castSucc := Fin.ext rfl
  have her : right e = Fin.last (n + 1) := Fin.ext rfl
  have hl1 : s₀ (left e) = 1 := if_pos (Nat.lt_succ_self n)
  have hr2 : s₀ (right e) = 2 := if_neg (lt_irrefl (n + 1))
  have hst : blockStart s₀ (left e) = n := blockStart_pairSizes_of_le (Nat.le_succ n)
  have hpre : blockLetters (Xw' ++ ([(e, false)] : BraidWord (n + 2)) : BraidWord (n + 2)) s₀ =
      blockLetters Xw' s₀ ++ [(n, false), (n + 1, false)] := by
    rw [blockLetters_append, show s₀ ∘ π = s₀ from funext hs₀]
    show _ ++ (blockGrid s₀ (e, false) ++ []) = _
    rw [List.append_nil, blockGrid, hl1, hr2, hst]
    simp [gridLetters, rowLetters, List.range_succ]
  have hu : toPerm (ofWord (Xw' ++ ([(e, false)] : BraidWord (n + 2)) : BraidWord (n + 2))) =
      π * Equiv.swap (left e) (right e) := by
    rw [ofWord_append, map_mul, toPerm_ofWord_singleton]
  have hs₁ : s₀ ∘ toPerm (ofWord (Xw' ++ ([(e, false)] : BraidWord (n + 2)) : BraidWord (n + 2))) =
      s₀ ∘ Equiv.swap (left e) (right e) := funext fun p => by
    rw [hu]
    exact hs₀ _
  have hst₁ : blockStart (s₀ ∘ Equiv.swap (left e) (right e)) (left e) = n := by
    rw [blockStart, Finset.sum_congr rfl fun q hq =>
      show (s₀ ∘ Equiv.swap (left e) (right e)) q = s₀ q from
        congrArg s₀ (Equiv.swap_apply_of_ne_of_ne (ne_of_lt (Finset.mem_Iio.1 hq))
          (ne_of_lt ((Finset.mem_Iio.1 hq).trans (show left e < right e from Nat.lt_succ_self n))))]
    exact hst
  refine ⟨hpre, ?_⟩
  rw [blockLetters_append, hpre, hs₁]
  refine congrArg _ ?_
  show blockGrid (s₀ ∘ Equiv.swap (left e) (right e)) (e, true) ++
    blockLetters lw ((s₀ ∘ Equiv.swap (left e) (right e)) ∘ Equiv.swap (left e) (right e)) = _
  rw [show (s₀ ∘ Equiv.swap (left e) (right e)) ∘ Equiv.swap (left e) (right e) = s₀ from
    funext fun p => by simp, blockGrid, hst₁]
  simp [hl1, hr2, gridLetters, rowLetters, List.range_succ]

/-- The cable of the word with one letter of the crossing deleted, and kinks of the twist. -/
theorem exists_lettersValue_erase {X : BraidGroup (n + 1)} {u : FreeGroup (Fin n)}
    {Xw : BraidWord (n + 1)} (hXw : ofWord Xw = X) {lw : BraidWord (n + 2)}
    (hlc : cableValue (n + 3) lw (Function.update (fun _ => 1) (Fin.last (n + 1)) 2) =
      natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ (pairLoop n u) *
        (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹)
    (L₁ : List (ℕ × Bool))
    (hL₁ : L₁ = blockLetters (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) :
      BraidWord (n + 2)) (pairSizes (n + 1)) ++ [(n, false), (n + 1, false)])
    {c : ℕ} (h1 : L₁.length ≤ c) (h2 : c < L₁.length + 2) (r : ℤ) :
    ∃ (Y : BraidGroup (n + 3)) (b : Bool) (D : BraidGroup (n + 3)),
      toPerm Y ⟨n + 1 + cond b 1 0, by cases b <;> simp⟩ = ⟨n, by omega⟩ ∧
      toPerm D = toPerm (inclusion (show n + 1 ≤ n + 3 by omega) X) * toPerm Y ∧
      lettersValue (n + 3)
        ((L₁ ++ ([(n + 1, true), (n, true)] ++ blockLetters lw (pairSizes (n + 1)))).eraseIdx c) =
          D ∧
      D * natGen (n + 3) (n + 1) ^ (2 * r) = inclusion (show n + 1 ≤ n + 3 by omega) X * Y *
        (natGen (n + 3) n * natGen (n + 3) (n + 1) *
          inclusion (n + 2).le_succ (pairLoop n u * natGen (n + 2) n ^ (2 * r)) *
          (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹) ∧
      Y = if b then (natGen (n + 3) n)⁻¹ * (natGen (n + 3) (n + 1))⁻¹ * natGen (n + 3) n
        else (natGen (n + 3) n)⁻¹ := by
  set δ := natGen (n + 3) n * natGen (n + 3) (n + 1)
  set X₃ := inclusion (show n + 1 ≤ n + 3 by omega) X
  set s₀ : Fin (n + 2) → ℕ := pairSizes (n + 1)
  have hs₀ : s₀ = Function.update (fun _ => 1) (Fin.last (n + 1)) 2 := funext fun p => by
    induction p using Fin.lastCases with
    | last => simp [s₀, pairSizes]
    | cast p =>
      rw [Function.update_of_ne (Fin.castSucc_ne_last p)]
      exact if_pos p.isLt
  have hcX : lettersValue (n + 3) L₁ =
      X₃ * ((natGen (n + 3) n)⁻¹ * (natGen (n + 3) (n + 1))⁻¹) := by
    rw [hL₁, lettersValue_append, show X₃ = inclusion (show n + 1 ≤ n + 3 by omega)
      (cableValue (n + 1) Xw fun _ => 1) from by
        rw [cableValue_of_forall_eq_one _ _ fun _ => rfl, hXw],
      ← cableValue_map_inclusion (show n + 1 ≤ n + 3 by omega) (widenLetter (n + 1).le_succ)
        (fun _ => rfl) (n + 1).le_succ Xw (fun _ => 1) s₀ (fun p => if_pos p.isLt) (by simp)]
    simp [cableValue, lettersValue, letterElement]
  have hδ : SemiconjBy δ (natGen (n + 3) n) (natGen (n + 3) (n + 1)) := by
    show δ * _ = _ * δ
    simp only [δ]
    rw [← mul_assoc, natGen_braid (n := n + 3) (i := n) (by omega)]
  have e : δ⁻¹ * natGen (n + 3) (n + 1) ^ (2 * r) = natGen (n + 3) n ^ (2 * r) * δ⁻¹ :=
    (hδ.inv_symm_left.zpow_right _).eq
  have hD : ∀ Y, X₃ * Y * cableValue (n + 3) lw s₀ * natGen (n + 3) (n + 1) ^ (2 * r) =
      X₃ * Y * (δ * inclusion (n + 2).le_succ (pairLoop n u * natGen (n + 2) n ^ (2 * r)) *
        δ⁻¹) := fun Y => by
    rw [hs₀, hlc, map_mul (inclusion (n + 2).le_succ), map_zpow,
      inclusion_natGen _ (show n < n + 2 - 1 by omega)]
    simp only [mul_assoc]
    rw [e]
  have hperm : ∀ Y, toPerm (X₃ * Y * cableValue (n + 3) lw s₀) = toPerm X₃ * toPerm Y :=
    fun Y => by
      rw [hs₀, hlc, map_mul, map_mul, map_mul, map_mul,
        toPerm_inclusion _ _ (toPerm_pairLoop u)]
      simp
  obtain ⟨d, rfl⟩ : ∃ d, c = L₁.length + d := ⟨_, (Nat.add_sub_of_le h1).symm⟩
  have hd2 : d < 2 := by omega
  rw [List.eraseIdx_append_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.eraseIdx_append_of_lt_length (by simp; omega), lettersValue_append, lettersValue_append,
    hcX]
  interval_cases d
  · refine ⟨(natGen (n + 3) n)⁻¹ * (natGen (n + 3) (n + 1))⁻¹ * natGen (n + 3) n, true, _, ?_,
      hperm _, ?_, hD _, rfl⟩
    · simp only [map_mul, map_inv, Equiv.Perm.mul_apply, cond_true]
      rw [toPerm_natGen (n + 2) (show n < n + 2 by omega),
        toPerm_natGen (n + 2) (show n + 1 < n + 2 by omega), Equiv.swap_inv, Equiv.swap_inv,
        show Equiv.swap (⟨n, by omega⟩ : Fin (n + 3)) ⟨n + 1, by omega⟩
            (⟨n + 1 + 1, by omega⟩ : Fin (n + 3)) = ⟨n + 1 + 1, by omega⟩ from
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp only; omega))
            (Fin.ne_of_val_ne (by simp only; omega)),
        Equiv.swap_apply_right, Equiv.swap_apply_right]
    · simp [lettersValue, letterElement, cableValue, mul_assoc]
  · refine ⟨(natGen (n + 3) n)⁻¹, false, _, ?_, hperm _, ?_, hD _, rfl⟩
    · simp only [map_inv, cond_false]
      rw [toPerm_natGen (n + 2) (show n < n + 2 by omega), Equiv.swap_inv]
      exact Equiv.swap_apply_right _ _
    · simp [lettersValue, letterElement, cableValue, mul_assoc]

/-- The numbers of the slide, position by position. -/
theorem apply_of_slideBlocks {X : BraidGroup (n + 1)} {u : FreeGroup (Fin n)}
    {v : BraidWord (n + 1 + 1)} (hv : ofWord v = inclusion (n + 1).le_succ X * outerLoop n u)
    (o : Bool) (N : ℕ) {φ : Fin (n + 2) → ℤ}
    (hφ : ∀ p, φ (toPerm (inclusion (n + 1).le_succ X) p) = φ p)
    (hle : n + 1 + 1 ≤ n + 1 + N + 1) {col : Fin (n + 1 + 2 * N + 2) → Bool}
    {ψ : Fin (n + 1 + 2 * N + 2) → ℤ}
    (hval : ∀ P : Fin (n + 1 + 2 * N + 2), ∃ q : Fin (n + 1 + N + 1),
      blockStart (pairSizes (n + 1)) q ≤ P ∧
      (P : ℕ) < blockStart (pairSizes (n + 1)) q + pairSizes (n + 1) q ∧
      if (toPerm (ofWord (addKinks v o N))).SameCycle (Fin.castLE hle (Fin.last (n + 1))) q then
        ψ P = if col P then φ ⟨min (Fin.castLE hle (Fin.last (n + 1)) : ℕ) (n + 1), by omega⟩
          else φ ⟨min (Fin.castLE hle (toPerm X (Fin.last n)).castSucc : ℕ) (n + 1), by omega⟩ +
            (φ ⟨min (Fin.castLE hle (Fin.last (n + 1)) : ℕ) (n + 1), by omega⟩ +
              2 * (loopWinding X u).toAdd)
      else col P = false ∧ ψ P = φ ⟨min (q : ℕ) (n + 1), by omega⟩ +
        if (toPerm (ofWord (addKinks v o N))).SameCycle
            (Fin.castLE hle (toPerm X (Fin.last n)).castSucc) q
        then φ ⟨min (Fin.castLE hle (Fin.last (n + 1)) : ℕ) (n + 1), by omega⟩ +
          2 * (loopWinding X u).toAdd else 0) :
    (∀ (p : Fin (n + 1 + 2 * N + 2)) (hp : (p : ℕ) < n + 1),
        col p = false ∧ ψ p = slideFraming X u φ (Fin.castSucc ⟨p, hp⟩)) ∧
      ∀ p : Fin (n + 1 + 2 * N + 2), n + 1 ≤ (p : ℕ) →
        ψ p = if col p then φ (Fin.last (n + 1))
          else slideFraming X u φ (Fin.last n).castSucc := by
  classical
  have hJ := sameCycle_slideWord_last_iff hv o N
  have hT : φ ⟨min (Fin.castLE hle (Fin.last (n + 1)) : ℕ) (n + 1), by omega⟩ =
      φ (Fin.last (n + 1)) := congrArg φ (Fin.ext (by simp))
  rw [hT] at hval
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨q, h₁, h₂, h₃⟩ := hval p
    by_cases hq : n + 1 ≤ (q : ℕ)
    · have := le_blockStart_pairSizes hq
      omega
    · rw [blockStart_pairSizes_of_le (by omega)] at h₁ h₂
      rw [pairSizes, if_pos (by omega)] at h₂
      obtain rfl : q = Fin.castLE hle (Fin.castSucc ⟨p, hp⟩) := Fin.ext (by simp; omega)
      rw [if_neg fun h => hq ((hJ _).1 h)] at h₃
      refine ⟨h₃.1, h₃.2.trans ?_⟩
      rw [slideFraming, Fin.lastCases_castSucc]
      refine congrArg₂ (· + ·) (congrArg φ (Fin.ext (by simp; omega))) ?_
      have hiff := sameCycle_slideWord_neighbour_iff hv o N ⟨p, hp⟩
      split_ifs with h h' h' <;> first | rfl | exact absurd (hiff.1 h) h' |
        exact absurd (hiff.2 h') h
  · obtain ⟨q, h₁, h₂, h₃⟩ := hval p
    by_cases hq : n + 1 ≤ (q : ℕ)
    · rw [if_pos ((hJ _).2 hq)] at h₃
      have hRn : φ ⟨min (Fin.castLE hle (toPerm X (Fin.last n)).castSucc : ℕ) (n + 1), by omega⟩ =
          φ (Fin.last n).castSucc := by
        have h := hφ (Fin.last n).castSucc
        rw [toPerm_inclusion_castSucc] at h
        exact (congrArg φ (Fin.ext (by simp))).trans h
      rw [h₃, hRn, slideFraming, Fin.lastCases_castSucc,
        if_pos (Equiv.Perm.SameCycle.refl _ _)]
    · rw [blockStart_pairSizes_of_le (by omega), pairSizes, if_pos (by omega)] at h₂
      omega

/-- Numbers on a doubled chain that give one copy the value `r` and let the other follow the
neighbour. -/
theorem comp_castLE_eq_snoc {E : List (ℕ × Bool)} (hE : ∀ x ∈ E, x.1 + 2 ≤ n + 1 + 2) (o : Bool)
    (N : ℕ) {col : Fin (n + 1 + 2 * N + 2) → Bool}
    (hcol : ∀ P, col (toPerm (lettersValue _ (E ++ doubledKinks (n + 1) o N)) P) = col P)
    {ψ : Fin (n + 1 + 2 * N + 2) → ℤ} {ψs : Fin (n + 1) → ℤ} {r : ℤ}
    (hlow : ∀ (p : Fin (n + 1 + 2 * N + 2)) (hp : (p : ℕ) < n + 1),
      col p = false ∧ ψ p = ψs ⟨p, hp⟩)
    (hhigh : ∀ p : Fin (n + 1 + 2 * N + 2), n + 1 ≤ (p : ℕ) →
      ψ p = if col p then r else ψs (Fin.last n))
    {P₀ : Fin (n + 1 + 2 * N + 2)} (hP₀ : col P₀ = true) (b : Bool)
    (hb : (toPerm (lettersValue (n + 1 + 2) E)
      ⟨n + 1 + cond b 1 0, by cases b <;> simp⟩ : ℕ) < n + 1) :
    ψ ∘ Fin.castLE (by omega : n + 1 + 2 ≤ n + 1 + 2 * N + 2) =
      if b then Fin.snoc (Fin.snoc ψs r) (ψs (Fin.last n))
      else Fin.snoc (Fin.snoc ψs (ψs (Fin.last n))) r := by
  obtain ⟨hside, hbase⟩ := apply_doubledKinks_of_invariant hE o N hcol
  set x₁ : Fin (n + 1 + 2 * N + 2) := ⟨n + 1, by omega⟩
  set x₂ : Fin (n + 1 + 2 * N + 2) := ⟨n + 2, by omega⟩
  have hsome : col x₁ = true ∨ col x₂ = true := by
    have hp : n + 1 ≤ (P₀ : ℕ) := by
      by_contra h
      simp [(hlow P₀ (by omega)).1] at hP₀
    rw [hside P₀ hp] at hP₀
    rcases Nat.mod_two_eq_zero_or_one ((P₀ : ℕ) - (n + 1)) with h | h
    · exact .inl ((congrArg col (Fin.ext (by simp [x₁, h]))).trans hP₀)
    · exact .inr ((congrArg col (Fin.ext (by simp [x₂, h]))).trans hP₀)
  have hb : col (if b then x₂ else x₁) = false := by
    rw [show (if b then x₂ else x₁) = Fin.castLE (by omega)
        (⟨n + 1 + cond b 1 0, by cases b <;> simp⟩ : Fin (n + 1 + 2)) from by cases b <;> rfl,
      ← hbase]
    exact (hlow _ hb).1
  funext x
  induction x using Fin.lastCases with
  | last =>
    refine (hhigh x₂ (by simp [x₂])).trans ?_
    cases b
    · rw [hsome.resolve_left (by simpa using hb)]; simp
    · rw [show col x₂ = false from hb]; simp
  | cast x =>
    induction x using Fin.lastCases with
    | last =>
      refine (hhigh x₁ (by simp [x₁])).trans ?_
      cases b
      · rw [show col x₁ = false from hb]; simp
      · rw [hsome.resolve_right (by simpa using hb)]; simp
    | cast x =>
      refine ((hlow _ x.isLt).2).trans ?_
      cases b <;> simp

/-- **SLIDE.** Sliding over the last strand keeps the classes: the slide is drawn at a crossing
of that strand with its neighbour. -/
theorem closureClass_pairSlide (n : ℕ) (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n))
    (φ : Fin (n + 2) → ℤ) :
    closureClass (inclusion (n + 1).le_succ X * pairLoop n u *
        natGen (n + 2) n ^ (2 * φ (Fin.last (n + 1)))) (slideFraming X u φ) =
      closureClass (inclusion (n + 1).le_succ X * outerLoop n u) φ := by
  classical
  set ιX := inclusion (n + 1).le_succ X with hιX
  set r := φ (Fin.last (n + 1)) with hr
  have hpR : toPerm (ιX * outerLoop n u) = toPerm ιX := by simp [toPerm_outerLoop]
  have hpL : toPerm (ιX * pairLoop n u * natGen (n + 2) n ^ (2 * r)) = toPerm ιX := by
    rw [map_mul, map_mul, toPerm_pairLoop, toPerm_natGen_zpow_two_mul, mul_one, mul_one]
  by_cases hφ : ∀ p, φ (toPerm ιX p) = φ p
  swap
  · push Not at hφ
    obtain ⟨p, hp⟩ := hφ
    refine (closureClass_of_not fun ⟨c, h⟩ => hp ?_).trans
      (closureClass_of_not fun ⟨c, h⟩ => hp ?_).symm
    · have := h.apply_toPerm p
      rw [hpL] at this
      linarith [slideFraming_sub_apply_toPerm X u φ p]
    · have := h.apply_toPerm p
      rwa [hpR] at this
  -- the word
  obtain ⟨Xw, hXw⟩ := ofWord_surjective X
  obtain ⟨lw, hlw, hlc⟩ := exists_word_cableValue_outerLoop u
  let e : Fin (n + 2 - 1) := ⟨n, by omega⟩
  let u₁ : BraidWord (n + 2) :=
    (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) : BraidWord (n + 2)) ++
      ([(e, false)] : BraidWord (n + 2))
  obtain ⟨v, hvdef⟩ : ∃ v : BraidWord (n + 1 + 1),
      v = u₁ ++ ((e, true) :: lw : BraidWord (n + 2)) := ⟨_, rfl⟩
  have hu₁ : ofWord u₁ = ιX * (σ e)⁻¹ := by
    show ofWord (List.append _ _ : BraidWord (n + 2)) = _
    rw [List.append_eq, ofWord_append, ofWord_cons, ofWord_nil, mul_one, hιX, ← hXw,
      ofWord_map_inclusion (n + 1).le_succ Xw (widenLetter _) fun _ => rfl]
    rfl
  have hv : ofWord v = ιX * outerLoop n u := by
    rw [hvdef, ofWord_append, ofWord_cons, hu₁, hlw]
    simp [mul_assoc]
  set N := r.natAbs
  set o := decide (0 ≤ r)
  have hN : (N : ℤ) * (if o then 1 else -1) = r := by
    simp only [N, o, decide_eq_true_eq]
    split_ifs <;> omega
  obtain ⟨t, ht⟩ := exists_addKinks_eq v o N
  have hle : n + 1 + 1 ≤ n + 1 + N + 1 := by omega
  set u₁' : BraidWord (n + 1 + N + 1) := u₁.map fun l => (widenLetter hle l.1, l.2) with hu₁'
  have hsplit : addKinks v o N = u₁' ++ ((widenLetter hle e, true) ::
      (lw.map fun l => (widenLetter hle l.1, l.2)) ++ t :) := by
    rw [ht, hvdef, hu₁']
    simp
  have hlen : u₁'.length < (addKinks v o N).length := by rw [hsplit]; simp
  set c₀ : Fin (addKinks v o N).length := ⟨u₁'.length, hlen⟩
  have hget : (addKinks v o N).get c₀ = (widenLetter hle e, true) := by
    rw [List.get_eq_getElem]
    simp [c₀, hsplit]
  have htake : (addKinks v o N).take c₀ = u₁' := by simp [c₀, hsplit]
  have htop : ∀ p, topOf (addKinks v o N) c₀ (Fin.castLE hle p) =
      Fin.castLE hle (toPerm ιX (Equiv.swap (left e) (right e) p)) := fun p => by
    rw [topOf, htake, hu₁', show ofWord (u₁.map fun l => (widenLetter hle l.1, l.2) : BraidWord _)
      = inclusion hle (ofWord u₁) from ofWord_map_inclusion hle _ _ fun _ => rfl,
      (toPerm_inclusion_apply hle _).1, hu₁, map_mul, map_inv, toPerm_σ, Equiv.swap_inv]
    rfl
  have hT : topOf (addKinks v o N) c₀ (left ((addKinks v o N).get c₀).1) =
      Fin.castLE hle (Fin.last (n + 1)) := by
    rw [hget, show left (widenLetter hle e) = Fin.castLE hle (left e) from Fin.ext rfl, htop,
      Equiv.swap_apply_left, show right e = Fin.last (n + 1) from Fin.ext rfl, hιX,
      toPerm_inclusion_last]
  have hR : topOf (addKinks v o N) c₀ (right ((addKinks v o N).get c₀).1) =
      Fin.castLE hle (toPerm X (Fin.last n)).castSucc := by
    rw [hget, show right (widenLetter hle e) = Fin.castLE hle (right e) from Fin.ext rfl, htop,
      Equiv.swap_apply_right, show left e = (Fin.last n).castSucc from Fin.ext rfl, hιX,
      toPerm_inclusion_castSucc]
  set a : Fin (n + 1 + N + 1) → ℤ := fun q => φ ⟨min (q : ℕ) (n + 1), by omega⟩ with hadef
  have haT : a (Fin.castLE hle (Fin.last (n + 1))) = r := congrArg φ (Fin.ext (by simp))
  have hvlast := toPerm_slideWord_last hv
  have ha : ∀ q, a (toPerm (ofWord (addKinks v o N)) q) = a q :=
    apply_min_toPerm_addKinks hvlast o (fun p => by rw [toPerm_slideWord hv]; exact hφ p) N
  have hJ := sameCycle_slideWord_last_iff hv o N
  have hs : ∀ q : Fin (n + 1 + N + 1), pairSizes (n + 1) q =
      if (toPerm (ofWord (addKinks v o N))).SameCycle (Fin.castLE hle (Fin.last (n + 1))) q
      then 2 else 1 := fun q => by
    rw [pairSizes, if_congr (hJ q) rfl rfl]
    split_ifs <;> omega
  -- the slide
  obtain ⟨c, hc1, hc2, hM⟩ := exists_closureClass_slide (addKinks v o N) c₀ _ _ hT hR a
    (by rw [crossingCount_slideWord_self hv o N, hN, haT]) _
    (crossingCount_slideWord_neighbour hv o N) (exists_drawn_slide _ c₀ (by rw [hget]) (by
      rw [hT, hR]
      exact (componentAt_slideWord_ne hv o N _).symm) a ha) ha (pairSizes (n + 1)) hs
  obtain ⟨col, ψ, hcol, hψ, ⟨P₀, hP₀⟩, hval, hcls⟩ := hM (n + 1 + 2 * N + 2) (by
    refine (Fin.sum_univ_add (a := n + 1) (b := N + 1) _).trans ?_
    rw [Finset.sum_congr rfl (g := fun _ => 1) fun q _ =>
        show pairSizes (n + 1) (Fin.castAdd (N + 1) q) = 1 from if_pos q.isLt,
      Finset.sum_congr rfl (g := fun _ => 2) fun q _ =>
        show pairSizes (n + 1) (Fin.natAdd (n + 1) q) = 2 from
          if_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
    simp
    omega)
  -- the letters
  set L₁ := blockLetters (Xw.map fun l => (widenLetter (n + 1).le_succ l.1, l.2) :
    BraidWord (n + 2)) (pairSizes (n + 1)) ++ [(n, false), (n + 1, false)] with hL₁
  have htakeL : blockLetters ((addKinks v o N).take c₀) (pairSizes (n + 1)) = L₁ := by
    rw [htake, hu₁', blockLetters_map_widenLetter, hL₁]
    exact (blockLetters_crossingWord Xw lw).1
  rw [htakeL] at hc1 hc2
  obtain ⟨Y, b, D, hYp, hDp, hED, hDr, hY⟩ := exists_lettersValue_erase hXw hlc L₁ hL₁ hc1 hc2 r
  set E := (L₁ ++ ([(n + 1, true), (n, true)] ++
    blockLetters lw (pairSizes (n + 1)))).eraseIdx c with hE
  have hcable : blockLetters v (pairSizes (n + 1)) = L₁ ++ ([(n + 1, true), (n, true)] ++
      blockLetters lw (pairSizes (n + 1))) := by
    rw [hvdef]; exact (blockLetters_crossingWord Xw lw).2
  have herase : (blockLetters (addKinks v o N) (pairSizes (n + 1))).eraseIdx c =
      E ++ doubledKinks (n + 1) o N := by
    rw [blockLetters_addKinks hvlast o N, hcable, List.eraseIdx_append_of_lt_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hEbound : ∀ x ∈ E, x.1 + 2 ≤ n + 1 + 2 := fun x hx => by
    rw [hE, ← hcable] at hx
    refine (add_two_le_of_mem_blockLetters (List.mem_of_mem_eraseIdx hx)).trans ?_
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (g := fun _ => 1) fun q _ =>
      show pairSizes (n + 1) (Fin.castSucc q) = 1 from if_pos q.isLt]
    simp [pairSizes]
  rw [herase] at hcol hψ hcls
  have hstep := closureClass_doubledKinks hEbound o N 0 ψ hψ
  simp only [mul_zero, pow_zero, mul_one, zero_add] at hstep
  have htw : letterElement (n + 3) (n + 1, o) ^ (2 * N) = natGen (n + 3) (n + 1) ^ (2 * r) := by
    rw [← hN]
    cases o <;> simp [letterElement, ← zpow_natCast]
  -- the numbers
  set ψs : Fin (n + 1) → ℤ := fun p => slideFraming X u φ p.castSucc with hψsdef
  have hψs : ψs ∘ toPerm X = ψs := funext fun p => by
    have h₁ := slideFraming_sub_apply_toPerm X u φ p.castSucc
    have h₂ := hφ p.castSucc
    rw [hιX, toPerm_inclusion_castSucc] at h₂
    rw [toPerm_inclusion_castSucc] at h₁
    show slideFraming X u φ _ = slideFraming X u φ _
    linarith
  obtain ⟨hlow, hhigh⟩ := apply_of_slideBlocks hv o N (φ := φ) (by simpa using hφ) hle hval
  have hnums := comp_castLE_eq_snoc hEbound o N hcol (ψs := ψs) (r := r) hlow hhigh hP₀ b
    (by rw [show lettersValue (n + 1 + 2) E = D from hED, hDp, Equiv.Perm.mul_apply, hYp,
      show (⟨n, by omega⟩ : Fin (n + 3)) = Fin.castLE (by omega) (Fin.last n) from rfl,
      (toPerm_inclusion_apply (show n + 1 ≤ n + 3 by omega) X).1 (Fin.last n)]
        exact (toPerm X (Fin.last n)).isLt)
  set P := pairLoop n u * natGen (n + 2) n ^ (2 * r)
  have hP : toPerm P = 1 := by simp [P, toPerm_pairLoop, toPerm_natGen_zpow_two_mul]
  have hPb : Commute P (natGen (n + 2) n) :=
    (pairLoop_commute_natGen u).mul_left ((Commute.refl _).zpow_left _)
  have hfinal : slideFraming X u φ = Fin.snoc ψs r := funext fun p => by
    induction p using Fin.lastCases with
    | last => simp [slideFraming, hr]
    | cast p => simp [ψs]
  calc closureClass (ιX * pairLoop n u * natGen (n + 2) n ^ (2 * r)) (slideFraming X u φ)
      = closureClass (ιX * P) (Fin.snoc ψs r) := by rw [hfinal, mul_assoc]
    _ = closureClass (inclusion (show n + 1 ≤ n + 3 by omega) X * Y *
          (natGen (n + 3) n * natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ P *
            (natGen (n + 3) n * natGen (n + 3) (n + 1))⁻¹))
          (ψ ∘ Fin.castLE (by omega)) := by
        rw [hnums, hY]
        cases b
        · exact (closureClass_pairBraid X P hP hPb ψs hψs r).symm
        · exact (closureClass_pairBraid' X P hP hPb ψs hψs r).symm
    _ = closureClass (lettersValue (n + 3) E * letterElement (n + 3) (n + 1, o) ^ (2 * N))
          (ψ ∘ Fin.castLE (by omega)) := by rw [hED, htw, hDr]
    _ = closureClass (ofWord (addKinks v o N)) a := (hcls.trans hstep).symm
    _ = closureClass (ofWord v) φ := closureClass_addKinks v o φ N
    _ = closureClass (ιX * outerLoop n u) φ := by rw [hv]

end BraidGroup

end Canon

end
