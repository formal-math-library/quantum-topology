import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.NormalForm

/-!
# Permuting the pairs of a short-circuit closure

A braid that moves the pairs joined by the maxima of a short-circuit closure in parallel is
absorbed by the maxima, and every permutation of the pairs is made by one; likewise for the
minima.

## Main definitions

* `Canon.SlicedTangle.TopFree`, `Canon.SlicedTangle.BottomFree`: words absorbed by the maxima, by
  the minima of a short-circuit closure.
* `Canon.SlicedTangle.MovesPairs`: a permutation of the places that moves pairs in parallel.

## Main results

* `Canon.SlicedTangle.exists_topFree`, `Canon.SlicedTangle.exists_bottomFree`
-/

namespace Canon.SlicedTangle

open CodeValue (Word)

variable {k : ℕ}

/-- The braid word is absorbed by the maxima of a short-circuit closure. -/
def TopFree (k : ℕ) (w : BraidWord (2 * k + 1)) : Prop :=
  braidEnds (shortCircuitLine k) w = shortCircuitLine k ∧
    PlainIsotopic (shortCircuitLine k) [downEnd]
      (braidSlices (shortCircuitLine k) w ++ shortCircuitTop k) (shortCircuitTop k)

/-- The braid word is absorbed by the minima of a short-circuit closure. -/
def BottomFree (k : ℕ) (w : BraidWord (2 * k + 1)) : Prop :=
  braidEnds (shortCircuitLine k) w = shortCircuitLine k ∧
    PlainIsotopic [downEnd] (shortCircuitLine k)
      (shortCircuitBottom k ++ braidSlices (shortCircuitLine k) w) (shortCircuitBottom k)

theorem topFree_nil : TopFree k [] :=
  ⟨rfl, by simpa [braidSlices] using PlainIsotopic.refl (isPath_shortCircuitTop k)⟩

theorem bottomFree_nil : BottomFree k [] :=
  ⟨rfl, by simpa [braidSlices] using PlainIsotopic.refl (isPath_shortCircuitBottom k)⟩

theorem TopFree.append {v w : BraidWord (2 * k + 1)} (hv : TopFree k v) (hw : TopFree k w) :
    TopFree k (v ++ w) := by
  refine ⟨by rw [braidEnds_append, hw.1, hv.1], ?_⟩
  rw [braidSlices_append, hw.1, List.append_assoc]
  exact ((PlainIsotopic.refl ((isPath_braidSlices _ w).trans_eq hw.1)).append hv.2).trans hw.2

theorem BottomFree.append {v w : BraidWord (2 * k + 1)} (hv : BottomFree k v)
    (hw : BottomFree k w) : BottomFree k (v ++ w) := by
  refine ⟨by rw [braidEnds_append, hw.1, hv.1], ?_⟩
  rw [braidSlices_append, hw.1, ← List.append_assoc]
  exact (hw.2.append (.refl ((isPath_braidSlices _ v).trans_eq hv.1))).trans hv.2

/-- The permutation moves the pairs of places `e + 2 * j`, `e + 2 * j + 1` in parallel, as `σ`
says, and fixes the other places. -/
def MovesPairs (e : ℕ) (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin (2 * k + 1))) : Prop :=
  (∀ x : Fin (2 * k + 1), (x : ℕ) < e ∨ e + 2 * k ≤ x → π x = x) ∧
    ∀ (j : Fin k) (b : Fin 2) (x : Fin (2 * k + 1)), (x : ℕ) = e + 2 * j + b →
      (π x : ℕ) = e + 2 * (σ j : ℕ) + b

theorem movesPairs_one (e : ℕ) : MovesPairs (k := k) e 1 1 :=
  ⟨fun _ _ => rfl, fun _ _ _ h => h⟩

theorem MovesPairs.mul {e : ℕ} {σ τ : Equiv.Perm (Fin k)} {π ρ : Equiv.Perm (Fin (2 * k + 1))}
    (h : MovesPairs e σ π) (h' : MovesPairs e τ ρ) : MovesPairs e (σ * τ) (π * ρ) :=
  ⟨fun x hx => by rw [Equiv.Perm.mul_apply, h'.1 x hx, h.1 x hx], fun j b x hx =>
    h.2 (τ j) b (ρ x) (h'.2 j b x hx)⟩

/-- Two neighbouring pairs of strands carried across one another. -/
def swapPairsWord : BraidWord 4 := [(1, true), (0, true), (2, true), (1, true)]

theorem toPerm_swapPairsWord :
    BraidGroup.toPerm (BraidGroup.ofWord swapPairsWord) = Equiv.swap 0 2 * Equiv.swap 1 3 := by
  simp only [swapPairsWord, BraidGroup.ofWord_cons, BraidGroup.ofWord_nil, map_mul, map_one,
    cond_true, BraidGroup.toPerm_σ]
  decide

theorem movesPairs_shiftWord {e i : ℕ} (hi : i + 1 < k)
    (h : e + 2 * i + 4 ≤ 2 * k + 1) :
    MovesPairs e (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)
      (BraidGroup.toPerm (BraidGroup.ofWord (shiftWord (e + 2 * i) h swapPairsWord))) := by
  rw [ofWord_shiftWord, BraidGroup.toPerm_shift, toPerm_swapPairsWord]
  set ι := BraidGroup.shiftPlace (e + 2 * i) h
  refine ⟨fun x hx => Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ?_, fun j b x hx => ?_⟩
  · rintro ⟨y, rfl⟩
    simp [ι] at hx
    omega
  by_cases hj : (j : ℕ) = i ∨ (j : ℕ) = i + 1
  · rcases hj with hj | hj
    · obtain rfl : x = ι ⟨b, b.2.trans_le (by decide)⟩ := Fin.ext (by simp [ι, hx, hj])
      rw [Equiv.Perm.viaEmbedding_apply]
      obtain rfl : j = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext hj
      fin_cases b <;> simp [ι, Equiv.swap_apply_def] <;> omega
    · obtain rfl : x = ι ⟨2 + b, Nat.add_lt_add_left b.2 2⟩ := Fin.ext (by simp [ι, hx, hj]; omega)
      rw [Equiv.Perm.viaEmbedding_apply]
      obtain rfl : j = ⟨i + 1, hi⟩ := Fin.ext hj
      fin_cases b <;> simp [ι, Equiv.swap_apply_def]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem, Equiv.swap_apply_of_ne_of_ne, hx]
    · exact fun e' => hj (Or.inl (congrArg Fin.val e'))
    · exact fun e' => hj (Or.inr (congrArg Fin.val e'))
    · rintro ⟨y, rfl⟩
      simp [ι] at hx
      omega

/-- Words closed under composition that contain the exchanges of neighbouring pairs make every
permutation of the pairs. -/
theorem exists_movesPairs {e : ℕ} (he : e ≤ 1) {P : BraidWord (2 * k + 1) → Prop} (h1 : P [])
    (hmul : ∀ v w, P v → P w → P (v ++ w))
    (hgen : ∀ i (h : e + 2 * i + 4 ≤ 2 * k + 1), i + 1 < k →
      P (shiftWord (e + 2 * i) h swapPairsWord)) (σ : Equiv.Perm (Fin k)) :
    ∃ T, P T ∧ MovesPairs e σ (BraidGroup.toPerm (BraidGroup.ofWord T)) := by
  rcases k with _ | n
  · refine ⟨[], h1, ?_⟩
    rw [BraidGroup.ofWord_nil, map_one, Subsingleton.elim σ 1]
    exact movesPairs_one e
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | one =>
    refine ⟨[], h1, ?_⟩
    rw [BraidGroup.ofWord_nil, map_one]
    exact movesPairs_one e
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have h : e + 2 * (i : ℕ) + 4 ≤ 2 * (n + 1) + 1 := by omega
    exact ⟨_, hgen i h (by omega), movesPairs_shiftWord (by omega) h⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨T, hT, mT⟩ := ihx
    obtain ⟨S, hS, mS⟩ := ihy
    exact ⟨T ++ S, hmul _ _ hT hS, by simpa using mT.mul mS⟩

theorem braidSlices_swapPairsWord (a : TangleEnd Unit) :
    braidSlices (Coupon := NoCoupon Unit) (pairEnds [a, a]) swapPairsWord =
        braidWord true (pairEnds [a]) (pairEnds [a]) ∧
      braidEnds (pairEnds [a, a]) swapPairsWord = pairEnds [a, a] := by
  simp [pairEnds, swapPairsWord, braidSlices, braidEnds, crossingAt, swapAt, braidWord, passRight,
    Slice.whisker]

/-- Every permutation of the pairs of maxima is made by a word that they absorb. -/
theorem exists_topFree (σ : Equiv.Perm (Fin k)) :
    ∃ T, TopFree k T ∧ MovesPairs 1 σ (BraidGroup.toPerm (BraidGroup.ofWord T)) := by
  refine exists_movesPairs le_rfl topFree_nil (fun _ _ => TopFree.append) (fun i h hi => ?_) σ
  obtain ⟨r, rfl⟩ : ∃ r, k = i + (2 + r) := ⟨k - i - 2, by omega⟩
  set A := List.replicate i downEnd
  set B := List.replicate r downEnd
  have hA := ((absorbed_braidWord true [downEnd] [downEnd]).append_right B).append_left A
  have hk : List.replicate (i + (2 + r)) downEnd = A ++ ([downEnd] ++ [downEnd] ++ B) := by
    simp [A, B, List.replicate_add, List.replicate_succ]
  have hl : ([downEnd] ++ pairEnds A).length = 1 + 2 * i := by simp [A]; omega
  have hL : shortCircuitLine (i + (2 + r)) =
      ([downEnd] ++ pairEnds A) ++ (pairEnds [downEnd, downEnd] ++ pairEnds B) := by
    rw [shortCircuitLine_eq_top, hk]
    simp [pairEnds_append, pairEnds]
  have hq : ∀ (q : ℕ) (hq : q + 4 ≤ 2 * (i + (2 + r)) + 1), q = ([downEnd] ++ pairEnds A).length →
      braidEnds (shortCircuitLine (i + (2 + r))) (shiftWord q hq swapPairsWord) =
          shortCircuitLine (i + (2 + r)) ∧
        braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine (i + (2 + r)))
            (shiftWord q hq swapPairsWord) =
          (braidWord true (pairEnds [downEnd]) (pairEnds [downEnd])).map
            (Slice.whisker · ([downEnd] ++ pairEnds A) (pairEnds B)) := by
    rintro q hq rfl
    rw [hL, braidEnds_shiftWord (length_pairEnds [downEnd, downEnd]),
      braidSlices_shiftWord (length_pairEnds [downEnd, downEnd]),
      (braidSlices_swapPairsWord downEnd).1, (braidSlices_swapPairsWord downEnd).2]
    exact ⟨rfl, rfl⟩
  obtain ⟨e₁, e₂⟩ := hq _ h hl.symm
  refine ⟨e₁, ?_⟩
  rw [e₂, shortCircuitTop_eq, hk]
  have := (hA.2.whisker [downEnd] []).cast (s' := shortCircuitLine (i + (2 + r)))
    (t' := [downEnd]) (by simp [shortCircuitLine_eq_top, hk]) (by simp)
  simpa [List.map_append, Function.comp_def, Slice.whisker_whisker] using this

/-- Every permutation of the pairs of minima is made by a word that they absorb. -/
theorem exists_bottomFree (σ : Equiv.Perm (Fin k)) :
    ∃ B, BottomFree k B ∧ MovesPairs 0 σ (BraidGroup.toPerm (BraidGroup.ofWord B)) := by
  refine exists_movesPairs zero_le_one bottomFree_nil (fun _ _ => BottomFree.append)
    (fun i h hi => ?_) σ
  obtain ⟨r, rfl⟩ : ∃ r, k = i + (2 + r) := ⟨k - i - 2, by omega⟩
  set A := List.replicate i upEnd
  set B := List.replicate r upEnd
  have hA := ((absorbedBelow_braidWord true [upEnd] [upEnd]).append_right B).append_left A
  have hk : List.replicate (i + (2 + r)) upEnd = A ++ ([upEnd] ++ [upEnd] ++ B) := by
    simp [A, B, List.replicate_add, List.replicate_succ]
  have hl : (pairEnds A).length = 0 + 2 * i := by simp [A]
  have hL : shortCircuitLine (i + (2 + r)) =
      pairEnds A ++ (pairEnds [upEnd, upEnd] ++ (pairEnds B ++ [downEnd])) := by
    rw [shortCircuitLine_eq_bottom, hk]
    simp [pairEnds_append, pairEnds]
  have hq : ∀ (q : ℕ) (hq : q + 4 ≤ 2 * (i + (2 + r)) + 1), q = (pairEnds A).length →
      braidEnds (shortCircuitLine (i + (2 + r))) (shiftWord q hq swapPairsWord) =
          shortCircuitLine (i + (2 + r)) ∧
        braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine (i + (2 + r)))
            (shiftWord q hq swapPairsWord) =
          (braidWord true (pairEnds [upEnd]) (pairEnds [upEnd])).map
            (Slice.whisker · (pairEnds A) (pairEnds B ++ [downEnd])) := by
    rintro q hq rfl
    rw [hL, braidEnds_shiftWord (length_pairEnds [upEnd, upEnd]),
      braidSlices_shiftWord (length_pairEnds [upEnd, upEnd]),
      (braidSlices_swapPairsWord upEnd).1, (braidSlices_swapPairsWord upEnd).2]
    exact ⟨rfl, rfl⟩
  obtain ⟨e₁, e₂⟩ := hq _ h hl.symm
  refine ⟨e₁, ?_⟩
  have hb := plainIsotopic_shortCircuitBottom (i + (2 + r))
  rw [hk] at hb
  have h₁ := (hA.2.whisker [] [downEnd]).cast (s' := [downEnd])
    (t' := shortCircuitLine (i + (2 + r))) (by simp) (by simp [shortCircuitLine_eq_bottom, hk])
  have h₂ := hb.symm.append (.refl ((isPath_braidSlices (Coupon := NoCoupon Unit) _
    (shiftWord _ h swapPairsWord)).trans_eq e₁))
  rw [e₂] at h₂ ⊢
  simp only [List.map_append, List.map_map, Function.comp_def, Slice.whisker_whisker,
    List.nil_append, List.append_nil] at h₁ h₂ ⊢
  exact h₂.trans (h₁.trans hb)

end Canon.SlicedTangle
