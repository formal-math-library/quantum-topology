import Canon.Lemmas.StateCircles.Bigon

/-!
# Two parallel strands joined at one end pass through a diagram

Setting of `Canon.Lemmas.StateCircles.Bigon`.  Two strands of a diagram run side by side: the
ends `z 0, z 1, …` lie on the first, each pointing ahead along the strand at its crossing, and
`z' 0, z' 1, …` on the second; the two strands start from a common arc, and at every step the
strand that they cross runs from the one to the other along an arc.  Then the Kauffman state sum
does not change when both strands are made to pass straight through all the crossings they meet
(`StateCircles.stateSumAt_ladder`): the crossings are removed two at a time by the bigon move,
in the order in which they are met.  A crossing that the two strands meet for the second time,
because they cross each other or themselves, has been removed before.
-/

open Finset

namespace StateCircles

variable {H C : Type*} [DecidableEq C]

/-- The crossings met by the first `n` steps of two sequences of darts. -/
def ladderCrossings (cr : H → C) (z z' : ℕ → H) (n : ℕ) : Finset C :=
  (Finset.range n).image (fun i => cr (z i)) ∪ (Finset.range n).image (fun i => cr (z' i))

/-- The state `g₀`, changed so that both strands pass through the crossings in `S`. -/
def passOn (g₀ : C → Fin 3) (S : Finset C) : C → Fin 3 := fun c => if c ∈ S then 2 else g₀ c

theorem mem_ladderCrossings {cr : H → C} {z z' : ℕ → H} {n : ℕ} {c : C} :
    c ∈ ladderCrossings cr z z' n ↔ ∃ i < n, c = cr (z i) ∨ c = cr (z' i) := by
  unfold ladderCrossings
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

theorem ladderCrossings_succ (cr : H → C) (z z' : ℕ → H) (n : ℕ) :
    ladderCrossings cr z z' (n + 1) =
      insert (cr (z n)) (insert (cr (z' n)) (ladderCrossings cr z z' n)) := by
  ext c
  simp only [mem_ladderCrossings, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Or.inr (Or.inr ⟨i, hi, h⟩)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨i, hi, h⟩)
    · exact ⟨n, Nat.lt_succ_self n, Or.inl h⟩
    · exact ⟨n, Nat.lt_succ_self n, Or.inr h⟩
    · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩

variable {α a b : H → H} {cr : H → C}

/-- **Two parallel strands joined at one end pass through a diagram.**  Let `z i` and `z' i`,
for `i < n`, be darts at crossings of `L` such that the arc at `z i` ends opposite to `z (i + 1)`
and the arc at `z' i` opposite to `z' (i + 1)`, an arc joins the darts opposite to `z 0` and
`z' 0`, at every step an arc joins `a (z i)` to `b (z' i)` or `b (z i)` to `a (z' i)`, the
crossings of `z i` and `z' i` are different, and one of them has been met before exactly when
the other has.  Then the state sum over `L` is the state sum over the crossings of `L` that are
not met, with both strands passing through the crossings that are met. -/
theorem stateSumAt_ladder {R : Type*} [CommRing R] [Finite H] (A : Rˣ)
    (hS : IsSmoothingPair α a b cr) (hne : ∀ d, a d ≠ b d) (g₀ : C → Fin 3) (L : Finset C)
    (z z' : ℕ → H) (hcap : α (a (b (z 0))) = a (b (z' 0))) :
    ∀ n : ℕ, (∀ i < n, cr (z i) ∈ L ∧ cr (z' i) ∈ L) →
      (∀ i, i + 1 < n → α (z i) = a (b (z (i + 1))) ∧ α (z' i) = a (b (z' (i + 1)))) →
      (∀ i < n, α (a (z i)) = b (z' i) ∨ α (b (z i)) = a (z' i)) →
      (∀ i < n, cr (z i) ≠ cr (z' i)) →
      (∀ i < n, cr (z i) ∈ ladderCrossings cr z z' i ↔ cr (z' i) ∈ ladderCrossings cr z z' i) →
      stateSumAt A α a b cr g₀ L =
        stateSumAt A α a b cr (passOn g₀ (ladderCrossings cr z z' n))
          (L \ ladderCrossings cr z z' n) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _
    have e1 : ladderCrossings cr z z' 0 = ∅ := by
      unfold ladderCrossings
      simp
    have e2 : passOn g₀ (∅ : Finset C) = g₀ := by
      funext c
      simp [passOn]
    rw [e1, e2, Finset.sdiff_empty]
  | succ n ih =>
    intro hL hstep hin hne' hfresh
    rw [ih (fun i hi => hL i (Nat.lt_succ_of_lt hi)) (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hin i (Nat.lt_succ_of_lt hi)) (fun i hi => hne' i (Nat.lt_succ_of_lt hi))
      (fun i hi => hfresh i (Nat.lt_succ_of_lt hi))]
    set P := ladderCrossings cr z z' n with hP
    set y := cr (z n) with hy
    set y' := cr (z' n) with hy'
    have hPs : ladderCrossings cr z z' (n + 1) = insert y (insert y' P) :=
      ladderCrossings_succ cr z z' n
    by_cases hfr : y ∈ P
    · -- the two crossings have been met before
      have hfr' : y' ∈ P := (hfresh n (Nat.lt_succ_self n)).1 hfr
      rw [hPs, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hfr),
        Finset.insert_eq_of_mem hfr']
    · have hfr' : y' ∉ P := fun h => hfr ((hfresh n (Nat.lt_succ_self n)).2 h)
      have hα2 : ∀ x, α (α x) = x := hS.α_α
      have abab : ∀ x, a (b (a (b x))) = x := fun x => by
        rw [hS.a_b x, hS.b_b, hS.a_a]
      have hyP : ∀ c, c ∈ P → c ≠ y := fun c hc h => hfr (h ▸ hc)
      have hyP' : ∀ c, c ∈ P → c ≠ y' := fun c hc h => hfr' (h ▸ hc)
      have cab : ∀ x, cr (a (b x)) = cr x := fun x => by rw [hS.cr_a, hS.cr_b]
      have hmemP : ∀ j < n, cr (z j) ∈ P ∧ cr (z' j) ∈ P := fun j hj =>
        ⟨mem_ladderCrossings.2 ⟨j, hj, Or.inl rfl⟩, mem_ladderCrossings.2 ⟨j, hj, Or.inr rfl⟩⟩
      have hback : ∀ j, j < n → α (a (b (z (j + 1)))) = z j ∧ α (a (b (z' (j + 1)))) = z' j := by
        intro j hj
        obtain ⟨h1, h2⟩ := hstep j (Nat.succ_lt_succ hj)
        exact ⟨by rw [← h1, hα2], by rw [← h2, hα2]⟩
      have hcap' : α (a (b (z' 0))) = a (b (z 0)) := by rw [← hcap, hα2]
      -- the curve that joins the two strands behind the two crossings
      set K : Set H := {x | ∃ j, (j < n ∧ (x = z j ∨ x = z' j)) ∨
        (j ≤ n ∧ (x = a (b (z j)) ∨ x = a (b (z' j))))} with hK
      have hpassP : ∀ x, cr x ∈ P → triPairing a b cr (passOn g₀ P) x = a (b x) := fun x hx =>
        triPairing_two (by simp [passOn, hx])
      have key := stateSumAt_bigon_of_arc A hS hne (passOn g₀ P) (L \ P) (z := z n)
        (z' := z' n)
        (Finset.mem_sdiff.2 ⟨(hL n (Nat.lt_succ_self n)).1, hfr⟩)
        (Finset.mem_sdiff.2 ⟨(hL n (Nat.lt_succ_self n)).2, hfr'⟩) (hne' n (Nat.lt_succ_self n)) K
        ⟨n, Or.inr ⟨le_rfl, Or.inl rfl⟩⟩ ⟨n, Or.inr ⟨le_rfl, Or.inr rfl⟩⟩ ?_ ?_ ?_ ?_ ?_
        (hin n (Nat.lt_succ_self n))
      · rw [key, hPs]
        congr 1
        · funext c
          unfold passOn
          by_cases hc' : c = y'
          · subst hc'
            rw [Function.update_self,
              if_pos (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
          · rw [Function.update_of_ne hc']
            by_cases hc : c = y
            · subst hc
              rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
            · rw [Function.update_of_ne hc]
              by_cases hcP : c ∈ P
              · rw [if_pos hcP, if_pos (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcP))]
              · rw [if_neg hcP, if_neg]
                simp only [Finset.mem_insert, not_or]
                exact ⟨hc, hc', hcP⟩
        · ext c
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
          tauto
      · -- closed under the arcs
        rintro x ⟨j, ⟨hj, rfl | rfl⟩ | ⟨hj, rfl | rfl⟩⟩
        · exact ⟨j + 1, Or.inr ⟨hj, Or.inl (hstep j (Nat.succ_lt_succ hj)).1⟩⟩
        · exact ⟨j + 1, Or.inr ⟨hj, Or.inr (hstep j (Nat.succ_lt_succ hj)).2⟩⟩
        · rcases j with _ | j
          · exact ⟨0, Or.inr ⟨Nat.zero_le n, Or.inr hcap⟩⟩
          · exact ⟨j, Or.inl ⟨hj, Or.inl (hback j hj).1⟩⟩
        · rcases j with _ | j
          · exact ⟨0, Or.inr ⟨Nat.zero_le n, Or.inl hcap'⟩⟩
          · exact ⟨j, Or.inl ⟨hj, Or.inr (hback j hj).2⟩⟩
      · -- closed under the pairing
        rintro x ⟨j, ⟨hj, rfl | rfl⟩ | ⟨hj, rfl | rfl⟩⟩ h1 h2
        · refine ⟨fun h => (Finset.mem_sdiff.1 h).2 (hmemP j hj).1, ?_⟩
          rw [hpassP _ (hmemP j hj).1]
          exact ⟨j, Or.inr ⟨hj.le, Or.inl rfl⟩⟩
        · refine ⟨fun h => (Finset.mem_sdiff.1 h).2 (hmemP j hj).2, ?_⟩
          rw [hpassP _ (hmemP j hj).2]
          exact ⟨j, Or.inr ⟨hj.le, Or.inr rfl⟩⟩
        · rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · have hc : cr (a (b (z j))) ∈ P := by rw [cab]; exact (hmemP j hj).1
            refine ⟨fun h => (Finset.mem_sdiff.1 h).2 hc, ?_⟩
            rw [hpassP _ hc, abab]
            exact ⟨j, Or.inl ⟨hj, Or.inl rfl⟩⟩
          · exact absurd (cab (z j)) h1
        · rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · have hc : cr (a (b (z' j))) ∈ P := by rw [cab]; exact (hmemP j hj).2
            refine ⟨fun h => (Finset.mem_sdiff.1 h).2 hc, ?_⟩
            rw [hpassP _ hc, abab]
            exact ⟨j, Or.inl ⟨hj, Or.inr rfl⟩⟩
          · exact absurd (cab (z' j)) h2
      · -- no other dart at the first crossing
        rintro x ⟨j, ⟨hj, rfl | rfl⟩ | ⟨hj, rfl | rfl⟩⟩ hx
        · exact absurd hx (hyP _ (hmemP j hj).1)
        · exact absurd hx (hyP _ (hmemP j hj).2)
        · rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · rw [cab] at hx
            exact absurd hx (hyP _ (hmemP j hj).1)
          · rfl
        · rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · rw [cab] at hx
            exact absurd hx (hyP _ (hmemP j hj).2)
          · rw [cab] at hx
            exact absurd hx.symm (hne' j (Nat.lt_succ_self j))
      · -- no other dart at the second crossing
        rintro x ⟨j, ⟨hj, rfl | rfl⟩ | ⟨hj, rfl | rfl⟩⟩ hx
        · exact absurd hx (hyP' _ (hmemP j hj).1)
        · exact absurd hx (hyP' _ (hmemP j hj).2)
        · rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · rw [cab] at hx
            exact absurd hx (hyP' _ (hmemP j hj).1)
          · rw [cab] at hx
            exact absurd hx (hne' j (Nat.lt_succ_self j))
        · rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · rw [cab] at hx
            exact absurd hx (hyP' _ (hmemP j hj).2)
          · rfl
      · -- the two strands are joined behind the crossings
        intro τ hτ
        have hτz : ∀ j < n, τ (z j) = a (b (z j)) ∧ τ (z' j) = a (b (z' j)) := by
          intro j hj
          have n1 : cr (z j) ≠ y := hyP _ (hmemP j hj).1
          have n2 : cr (z j) ≠ y' := hyP' _ (hmemP j hj).1
          have n3 : cr (z' j) ≠ y := hyP _ (hmemP j hj).2
          have n4 : cr (z' j) ≠ y' := hyP' _ (hmemP j hj).2
          exact ⟨(hτ _ ⟨j, Or.inl ⟨hj, Or.inl rfl⟩⟩ n1 n2).trans (hpassP _ (hmemP j hj).1),
            (hτ _ ⟨j, Or.inl ⟨hj, Or.inr rfl⟩⟩ n3 n4).trans (hpassP _ (hmemP j hj).2)⟩
        have chain : ∀ j, j ≤ n → circleSetoid α τ (a (b (z j))) (a (b (z 0))) ∧
            circleSetoid α τ (a (b (z' j))) (a (b (z' 0))) := by
          intro j
          induction j with
          | zero => exact fun _ => ⟨Setoid.refl' _ _, Setoid.refl' _ _⟩
          | succ j ihj =>
            intro hj
            obtain ⟨i1, i2⟩ := ihj (Nat.le_of_succ_le hj)
            have hj' : j < n := hj
            constructor
            · refine Setoid.trans' _ (circleSetoid_apply_left α τ _) ?_
              rw [(hback j hj').1]
              refine Setoid.trans' _ (circleSetoid_apply_right α τ _) ?_
              rw [(hτz j hj').1]
              exact i1
            · refine Setoid.trans' _ (circleSetoid_apply_left α τ _) ?_
              rw [(hback j hj').2]
              refine Setoid.trans' _ (circleSetoid_apply_right α τ _) ?_
              rw [(hτz j hj').2]
              exact i2
        obtain ⟨c1, c2⟩ := chain n le_rfl
        refine Setoid.trans' _ c1 (Setoid.trans' _ ?_ (Setoid.symm' _ c2))
        have := circleSetoid_apply_left α τ (a (b (z 0)))
        rwa [hcap] at this

end StateCircles
