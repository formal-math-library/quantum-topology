import Canon.Lemmas.StateCircles.CableCut
import Canon.Lemmas.StateCircles.Ladder

/-!
# Two neighbouring copies of a cut cable joined by a cap

In the setting of `Canon.Lemmas.StateCircles.CableCut`, for a base diagram of a knot: the copies
`j` and `j + 1` of the strand, followed from the far side of the grid at `d₀` once around the
knot, are two parallel strands in the sense of `StateCircles.stateSumAt_ladder`.

* `StateCircles.Cable.exists_strand_period`: the strand of a knot diagram passes every dart of
  its direction exactly once.
* `StateCircles.Cable.rail`: the darts along a copy of the strand.
* `StateCircles.Cable.stateSumAt_cutEdge_rails`: two neighbouring copies joined by a cap pass
  through the closed-up cable.
* `StateCircles.Cable.mem_ladderCrossings_rail`: the crossings they meet.
-/

namespace StateCircles

namespace Cable

open Equiv

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) (m : ℕ) {out : H → Bool}
  (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)

section Period

include ho_α ho_ab

/-- The strand permutation of the base diagram preserves the out flag. -/
theorem out_baseStrandPerm (d : H) : out (baseStrandPerm h d) = out d := by
  rw [baseStrandPerm_apply, ho_ab, ho_α, Bool.not_not]

/-- Every power of the strand permutation of the base diagram preserves the out flag. -/
theorem out_baseStrandPerm_pow (q : ℕ) (d : H) : out ((baseStrandPerm h ^ q) d) = out d := by
  induction q with
  | zero => rfl
  | succ q ih => rw [pow_succ', Perm.mul_apply, out_baseStrandPerm h ho_α ho_ab, ih]

omit ho_α ho_ab in
/-- The strand of a knot diagram that starts opposite to `d₀` passes every dart of its direction
exactly once before it comes back through the arc at `d₀`. -/
theorem exists_strand_period [Finite H]
    (hK : ∀ d d', out d = out d' → (baseStrandPerm h).SameCycle d d') (d₀ : H) :
    ∃ Q : ℕ, 0 < Q ∧ (baseStrandPerm h ^ (Q - 1)) (a (b d₀)) = α d₀ ∧
      (∀ q q', q < Q → q' < Q →
        (baseStrandPerm h ^ q) (a (b d₀)) = (baseStrandPerm h ^ q') (a (b d₀)) → q = q') ∧
      ∀ d, out d = out (a (b d₀)) → ∃ q < Q, (baseStrandPerm h ^ q) (a (b d₀)) = d := by
  have hper : Function.IsPeriodicPt (baseStrandPerm h) (orderOf (baseStrandPerm h))
      (a (b d₀)) := by
    show (baseStrandPerm h)^[orderOf (baseStrandPerm h)] (a (b d₀)) = a (b d₀)
    rw [Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hpos : 0 < Function.minimalPeriod (baseStrandPerm h) (a (b d₀)) :=
    hper.minimalPeriod_pos (orderOf_pos _)
  have hmin : (baseStrandPerm h ^ Function.minimalPeriod (baseStrandPerm h) (a (b d₀)))
      (a (b d₀)) = a (b d₀) := by
    rw [← Perm.iterate_eq_pow]
    exact Function.isPeriodicPt_minimalPeriod _ _
  refine ⟨Function.minimalPeriod (baseStrandPerm h) (a (b d₀)), hpos, ?_, ?_, ?_⟩
  · apply (baseStrandPerm h).injective
    rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, hmin, baseStrandPerm_apply,
      h.α_α]
  · intro q q' hq hq' e
    exact Function.iterate_injOn_Iio_minimalPeriod hq hq' e
  · intro d hd
    obtain ⟨i, hi⟩ := (hK (a (b d₀)) d hd.symm).exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod (baseStrandPerm h) (a (b d₀)), Nat.mod_lt _ hpos, ?_⟩
    rw [← Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hi]

end Period

/-- The dart pointing ahead at the `i`-th crossing on the `j`-th copy of the strand that starts
at the far side of the grid at `d₀`. -/
def rail (out : H → Bool) (d₀ : H) (j : Fin m) (i : ℕ) : H × Fin m × Fin m :=
  ((baseStrandPerm h ^ (i / m)) (a (b d₀)),
    strandIdx t out m ((baseStrandPerm h ^ (i / m)) (a (b d₀))) j,
    ⟨m - 1 - i % m, by have := j.pos; omega⟩)

/-- The rail at step `q * m + c`, with `c < m`, is at the `q`th point of the strand. -/
theorem rail_mul_add (d₀ : H) (j : Fin m) (q c : ℕ) (hc : c < m) :
    rail h m out d₀ j (q * m + c) = ((baseStrandPerm h ^ q) (a (b d₀)),
      strandIdx t out m ((baseStrandPerm h ^ q) (a (b d₀))) j, ⟨m - 1 - c, by omega⟩) := by
  have h1 : (q * m + c) / m = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, Nat.add_zero]
  have h2 : (q * m + c) % m = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold rail
  refine Prod.ext (by rw [h1]) (Prod.ext (by rw [h1]) (Fin.ext ?_))
  simp only
  rw [h2]

/-- The rail at step `i` is the rail at step `i / m * m + i % m`. -/
theorem rail_eq (d₀ : H) (j : Fin m) (i : ℕ) :
    rail h m out d₀ j i = rail h m out d₀ j (i / m * m + i % m) := by
  rw [Nat.div_add_mod']

include ho_ab in
/-- A copy of the strand starts opposite to the end of the copy of the arc at `d₀`. -/
theorem rail_zero (d₀ : H) (j : Fin m) :
    rail h m out d₀ j 0 = pairA a m (pairB b m (strandDart t out m (d₀, j))) := by
  have hm := j.pos
  have e := rail_mul_add h m (out := out) d₀ j 0 0 hm
  rw [Nat.zero_mul, Nat.zero_add, pow_zero, Perm.one_apply] at e
  rw [e, strandIdx_ab h m ho_ab]
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  show m - 1 - 0 = ((⟨0, hm⟩ : Fin m).rev : ℕ)
  rw [Fin.val_rev]
  simp

include ho_α ho_ab in
/-- One step along the strand leads from a dart of a copy to the next one. -/
theorem strandPerm_rail (d₀ : H) (j : Fin m) (i : ℕ) :
    strandPerm h m (rail h m out d₀ j i) = rail h m out d₀ j (i + 1) := by
  have hm := j.pos
  have hlt := Nat.mod_lt i hm
  rw [rail_eq h m d₀ j i, rail_mul_add h m d₀ j _ _ hlt]
  by_cases hc : i % m + 1 < m
  · have e : i + 1 = i / m * m + (i % m + 1) := by
      have := Nat.div_add_mod' i m
      omega
    rw [e, rail_mul_add h m d₀ j _ _ hc, strandPerm_of_ne_zero h m _ _ _ (by simp only; omega)]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    simp only
    omega
  · have e : i + 1 = (i / m + 1) * m + 0 := by
      have := Nat.div_add_mod' i m
      rw [Nat.add_mul]
      omega
    rw [e, rail_mul_add h m d₀ j _ _ hm, strandPerm_of_eq_zero h m _ _ _ (by simp only; omega)]
    have e1 : (baseStrandPerm h ^ (i / m + 1)) (a (b d₀)) =
        a (b (α ((baseStrandPerm h ^ (i / m)) (a (b d₀))))) := by
      rw [pow_succ', Perm.mul_apply, baseStrandPerm_apply]
    rw [e1]
    refine Prod.ext rfl (Prod.ext ?_ (Fin.ext ?_))
    · have e2 := strandIdx_flip_rev h m ho_α ho_ab ((baseStrandPerm h ^ (i / m)) (a (b d₀)))
        (strandIdx t out m ((baseStrandPerm h ^ (i / m)) (a (b d₀))) j)
      rw [strandIdx_strandIdx] at e2
      have e3 := congrArg (strandIdx t out m
        (a (b (α ((baseStrandPerm h ^ (i / m)) (a (b d₀))))))) e2
      rw [strandIdx_strandIdx] at e3
      exact e3
    · simp

section Ladder

omit h in
/-- Away from the sides of the grids the cut cable has the arcs of the cable. -/
theorem cutEdge_of_ne_zero (d₀ : H) (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m)
    (x : H × Fin m × Fin m) (hx : (x.2.2 : ℕ) ≠ 0) :
    cutEdge α a b t out m d₀ κ x = edge α a b t m x := by
  refine rewire_of_forall_ne _ κ fun p hp => hx ?_
  rw [← hp]
  rcases p with i | i <;> rfl

variable (d₀ : H) {Q : ℕ} (hlast : (baseStrandPerm h ^ (Q - 1)) (a (b d₀)) = α d₀)
  (hinj : ∀ q q', q < Q → q' < Q →
    (baseStrandPerm h ^ q) (a (b d₀)) = (baseStrandPerm h ^ q') (a (b d₀)) → q = q')

include hlast in
/-- A copy of the strand ends at the other end of the copy of the arc at `d₀`. -/
theorem rail_last (hQ : 0 < Q) (j : Fin m) :
    rail h m out d₀ j (Q * m - 1) = strandDart t out m (α d₀, j) := by
  have hm := j.pos
  have e : Q * m - 1 = (Q - 1) * m + (m - 1) := by
    obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  rw [e, rail_mul_add h m d₀ j _ _ (by omega), hlast]
  refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
  show m - 1 - (m - 1) = 0
  omega

include ho_α ho_ab hlast hinj in
/-- Before its last crossing a copy of the strand does not meet the cut. -/
theorem cutDart_ne_rail (j : Fin m) (i : ℕ) (hi : i + 1 < Q * m) (p : Fin m ⊕ Fin m) :
    cutDart α t out m d₀ p ≠ rail h m out d₀ j i := by
  have hm := j.pos
  have hlt := Nat.mod_lt i hm
  have hq : i / m < Q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [rail_eq h m d₀ j i, rail_mul_add h m d₀ j _ _ hlt]
  intro e
  rcases p with i₀ | i₀
  · have e1 : d₀ = (baseStrandPerm h ^ (i / m)) (a (b d₀)) := congrArg Prod.fst e
    have e2 := out_baseStrandPerm_pow h ho_α ho_ab (i / m) (a (b d₀))
    rw [← e1, ho_ab] at e2
    cases hh : out d₀ <;> rw [hh] at e2 <;> simp at e2
  · have e1 : α d₀ = (baseStrandPerm h ^ (i / m)) (a (b d₀)) := congrArg Prod.fst e
    have e3 : (0 : ℕ) = m - 1 - i % m := congrArg (fun x => (x.2.2 : ℕ)) e
    have hQ : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hq
    have e4 : i / m = Q - 1 := hinj _ _ hq (by omega) (by rw [← e1, hlast])
    have := Nat.div_add_mod' i m
    rw [e4] at this
    have e5 : (Q - 1) * m + m = Q * m := by
      obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    omega

include ho_α ho_ab hlast hinj in
/-- Before the last crossing, the arc of the cut cable at a dart of a copy of the strand ends
opposite to the next dart of the copy. -/
theorem cutEdge_rail (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m) (j : Fin m) (i : ℕ)
    (hi : i + 1 < Q * m) :
    cutEdge α a b t out m d₀ κ (rail h m out d₀ j i) =
      pairA a m (pairB b m (rail h m out d₀ j (i + 1))) := by
  have e1 : cutEdge α a b t out m d₀ κ (rail h m out d₀ j i) =
      edge α a b t m (rail h m out d₀ j i) :=
    rewire_of_forall_ne _ κ fun p => cutDart_ne_rail h m ho_α ho_ab d₀ hlast hinj j i hi p
  rw [e1, ← strandPerm_rail h m ho_α ho_ab, strandPerm_apply, pairA_pairB_pairA_pairB h]

include h in
/-- Two neighbouring copies of the strand are joined, at every step, by an arc inside the grid. -/
theorem edge_rung (j j' : Fin m) (hjj' : (j' : ℕ) = j + 1) (i : ℕ) :
    (((pairA a m (rail h m out d₀ j i)).2.2 : ℕ) ≠ 0 ∧
        edge α a b t m (pairA a m (rail h m out d₀ j i)) = pairB b m (rail h m out d₀ j' i)) ∨
      (((pairB b m (rail h m out d₀ j i)).2.2 : ℕ) ≠ 0 ∧
        edge α a b t m (pairB b m (rail h m out d₀ j i)) = pairA a m (rail h m out d₀ j' i)) := by
  have hm := j.pos
  have hj' := j'.isLt
  unfold rail
  generalize (baseStrandPerm h ^ (i / m)) (a (b d₀)) = d
  generalize (⟨m - 1 - i % m, by omega⟩ : Fin m) = s
  by_cases hx : xor (out d) (t d) = true
  · right
    have e1 : strandIdx t out m d j = j := if_pos hx
    have e2 : strandIdx t out m d j' = j' := if_pos hx
    rw [e1, e2]
    have hne : ((pairB b m (d, j, s)).2.2 : ℕ) ≠ 0 := by
      show ((j.rev : Fin m) : ℕ) ≠ 0
      rw [Fin.val_rev]
      omega
    refine ⟨hne, ?_⟩
    have e3 : edge α a b t m (pairB b m (d, j, s)) =
        (a (b (b d)), s.rev.rev, ⟨m - (j.rev : ℕ), by rw [Fin.val_rev]; omega⟩) := dif_neg hne
    rw [e3, h.b_b, Fin.rev_rev]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    show m - (j.rev : ℕ) = j'
    rw [Fin.val_rev]
    omega
  · left
    have e1 : strandIdx t out m d j = j.rev := if_neg hx
    have e2 : strandIdx t out m d j' = j'.rev := if_neg hx
    rw [e1, e2]
    have hne : ((pairA a m (d, j.rev, s)).2.2 : ℕ) ≠ 0 := by
      show ((j.rev : Fin m) : ℕ) ≠ 0
      rw [Fin.val_rev]
      omega
    refine ⟨hne, ?_⟩
    have e3 : edge α a b t m (pairA a m (d, j.rev, s)) =
        (a (b (a d)), s.rev, ⟨m - (j.rev : ℕ), by rw [Fin.val_rev]; omega⟩) := dif_neg hne
    rw [e3, h.a_b, h.a_a]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    show m - (j.rev : ℕ) = ((j'.rev.rev : Fin m) : ℕ)
    rw [Fin.rev_rev, Fin.val_rev]
    omega

include h in
/-- Two neighbouring copies of the strand are joined, at every step, by an arc of the cut
cable. -/
theorem cutEdge_rung (κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m) (j j' : Fin m)
    (hjj' : (j' : ℕ) = j + 1) (i : ℕ) :
    cutEdge α a b t out m d₀ κ (pairA a m (rail h m out d₀ j i)) =
        pairB b m (rail h m out d₀ j' i) ∨
      cutEdge α a b t out m d₀ κ (pairB b m (rail h m out d₀ j i)) =
        pairA a m (rail h m out d₀ j' i) :=
  (edge_rung h m d₀ j j' hjj' i).imp
    (fun e => (cutEdge_of_ne_zero m d₀ κ _ e.1).trans e.2)
    fun e => (cutEdge_of_ne_zero m d₀ κ _ e.1).trans e.2

variable {C : Type*} {cr : H × Fin m × Fin m → C}
  (hS : IsSmoothingPair (edge α a b t m) (pairA a m) (pairB b m) cr)

include h hS in
/-- Different copies of the strand are at different crossings at every step. -/
theorem cr_rail_ne (j j' : Fin m) (hjj' : j ≠ j') (i : ℕ) :
    cr (rail h m out d₀ j i) ≠ cr (rail h m out d₀ j' i) := by
  intro e
  rcases hS.fibre _ _ e with e1 | e1 | e1 | e1
  · have e2 : strandIdx t out m _ j = strandIdx t out m _ j' := congrArg (fun x => x.2.1) e1
    have e3 := congrArg (strandIdx t out m ((baseStrandPerm h ^ (i / m)) (a (b d₀)))) e2
    rw [strandIdx_strandIdx, strandIdx_strandIdx] at e3
    exact hjj' e3
  · exact h.a_ne _ (congrArg Prod.fst e1).symm
  · exact h.b_ne _ (congrArg Prod.fst e1).symm
  · exact ab_ne h _ (congrArg Prod.fst e1).symm

include ho_α ho_ab hinj hS in
/-- If the crossing of a copy of the strand at some step has been met before by a copy, so has
the crossing of any other copy at that step. -/
theorem exists_cr_rail_eq (j₁ j₂ j₃ : Fin m) (i i' : ℕ) (hi : i < Q * m) (hi' : i' < i)
    (e : cr (rail h m out d₀ j₁ i) = cr (rail h m out d₀ j₃ i')) :
    ∃ i'' < i, cr (rail h m out d₀ j₂ i) = cr (rail h m out d₀ j₃ i'') := by
  have hm := j₁.pos
  have hlt := Nat.mod_lt i hm
  have hlt' := Nat.mod_lt i' hm
  have hq : i / m < Q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hqq' : i' / m ≤ i / m := Nat.div_le_div_right hi'.le
  have hdm := Nat.div_add_mod' i m
  have hdm' := Nat.div_add_mod' i' m
  rw [rail_eq h m d₀ j₁ i, rail_mul_add h m d₀ j₁ _ _ hlt, rail_eq h m d₀ j₃ i',
    rail_mul_add h m d₀ j₃ _ _ hlt'] at e
  rw [rail_eq h m d₀ j₂ i, rail_mul_add h m d₀ j₂ _ _ hlt]
  have key : ∀ q', q' < i / m → ∀ c'' < m, q' * m + c'' < i := by
    intro q' hq' c'' hc''
    have h1 : (q' + 1) * m ≤ i / m * m := Nat.mul_le_mul_right m hq'
    rw [Nat.add_mul] at h1
    omega
  set dq := (baseStrandPerm h ^ (i / m)) (a (b d₀)) with hdq
  set dq' := (baseStrandPerm h ^ (i' / m)) (a (b d₀)) with hdq'
  rcases hS.fibre _ _ e.symm with e1 | e1 | e1 | e1
  · exfalso
    have e2 : dq' = dq := congrArg Prod.fst e1
    have e3 : m - 1 - i' % m = m - 1 - i % m := congrArg (fun x => (x.2.2 : ℕ)) e1
    have e4 : i' / m = i / m := hinj _ _ (by omega) hq e2
    rw [e4] at hdm'
    omega
  · have e2 : dq' = a dq := congrArg Prod.fst e1
    have e3 : strandIdx t out m dq' j₃ = ⟨m - 1 - i % m, by omega⟩ :=
      congrArg (fun x => x.2.1) e1
    have hne : i' / m ≠ i / m := by
      intro e4
      rw [hdq', e4, ← hdq] at e2
      exact h.a_ne _ e2.symm
    have hr := (strandIdx t out m dq j₂).isLt
    refine ⟨i' / m * m + (m - 1 - (strandIdx t out m dq j₂ : ℕ)),
      key _ (by omega) _ (by omega), ?_⟩
    rw [rail_mul_add h m d₀ j₃ _ _ (by omega), ← hdq', e3, e2, ← hS.cr_a]
    refine congrArg cr (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    show (strandIdx t out m dq j₂ : ℕ) = m - 1 - (m - 1 - (strandIdx t out m dq j₂ : ℕ))
    omega
  · have e2 : dq' = b dq := congrArg Prod.fst e1
    have e3 : strandIdx t out m dq' j₃ = (⟨m - 1 - i % m, by omega⟩ : Fin m).rev :=
      congrArg (fun x => x.2.1) e1
    have hne : i' / m ≠ i / m := by
      intro e4
      rw [hdq', e4, ← hdq] at e2
      exact h.b_ne _ e2.symm
    have hr := (strandIdx t out m dq j₂).isLt
    refine ⟨i' / m * m + (strandIdx t out m dq j₂ : ℕ), key _ (by omega) _ hr, ?_⟩
    rw [rail_mul_add h m d₀ j₃ _ _ hr, ← hdq', e3, e2, ← hS.cr_b]
    refine congrArg cr (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    show ((strandIdx t out m dq j₂).rev : ℕ) = m - 1 - (strandIdx t out m dq j₂ : ℕ)
    rw [Fin.val_rev]
    omega
  · exfalso
    have e2 : dq' = a (b dq) := congrArg Prod.fst e1
    have e3 := out_baseStrandPerm_pow h ho_α ho_ab (i' / m) (a (b d₀))
    have e4 := out_baseStrandPerm_pow h ho_α ho_ab (i / m) (a (b d₀))
    rw [← hdq] at e4
    rw [← hdq', e2, ho_ab, e4] at e3
    cases hh : out (a (b d₀)) <;> rw [hh] at e3 <;> simp at e3

end Ladder

section Assemble

variable (d₀ : H) {Q : ℕ} (hlast : (baseStrandPerm h ^ (Q - 1)) (a (b d₀)) = α d₀)
  (hinj : ∀ q q', q < Q → q' < Q →
    (baseStrandPerm h ^ q) (a (b d₀)) = (baseStrandPerm h ^ q') (a (b d₀)) → q = q')
  (hsurj : ∀ d, out d = out (a (b d₀)) → ∃ q < Q, (baseStrandPerm h ^ q) (a (b d₀)) = d)
  {C : Type*} [DecidableEq C] {cr : H × Fin m × Fin m → C}
  (hS : IsSmoothingPair (edge α a b t m) (pairA a m) (pairB b m) cr)

include ho_α ho_ab hlast hinj hS in
/-- **Two neighbouring copies of a knot, joined by a cap, pass through the cut cable.**  If the
pairing `κ` of the ends joins the ends at `d₀` of the copies `j` and `j + 1`, the state sum of
the closed-up cable is the state sum over the crossings that are not on these copies, with both
strands passing through the crossings on them. -/
theorem stateSumAt_cutEdge_rails [Finite H] [Fintype C] {R : Type*} [CommRing R] (A : Rˣ)
    (g : C → Fin 3) {κ : Fin m ⊕ Fin m → Fin m ⊕ Fin m} (hκ : ∀ p, κ (κ p) = p)
    (hκne : ∀ p, κ p ≠ p) (j j' : Fin m) (hjj' : (j' : ℕ) = j + 1)
    (hcap : κ (Sum.inl j) = Sum.inl j') :
    stateSumAt A (cutEdge α a b t out m d₀ κ) (pairA a m) (pairB b m) cr g Finset.univ =
      stateSumAt A (cutEdge α a b t out m d₀ κ) (pairA a m) (pairB b m) cr
        (passOn g (ladderCrossings cr (rail h m out d₀ j) (rail h m out d₀ j') (Q * m)))
        (Finset.univ \ ladderCrossings cr (rail h m out d₀ j) (rail h m out d₀ j') (Q * m)) := by
  have hS' : IsSmoothingPair (cutEdge α a b t out m d₀ κ) (pairA a m) (pairB b m) cr :=
    hS.rewire (cutDart_injective h m d₀)
      (fun p => ⟨p.swap, edge_cutDart h m ho_α ho_ab d₀ p⟩) hκ hκne
  refine stateSumAt_ladder A hS' (pairA_ne_pairB h m) g Finset.univ _ _ ?_ (Q * m)
    (fun i _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) ?_ ?_ ?_ ?_
  · rw [rail_zero h m ho_ab, rail_zero h m ho_ab, pairA_pairB_pairA_pairB h,
      pairA_pairB_pairA_pairB h]
    exact (rewire_att _ (cutDart_injective h m d₀) κ (Sum.inl j)).trans
      (congrArg (cutDart α t out m d₀) hcap)
  · intro i hi
    exact ⟨cutEdge_rail h m ho_α ho_ab d₀ hlast hinj κ j i hi,
      cutEdge_rail h m ho_α ho_ab d₀ hlast hinj κ j' i hi⟩
  · intro i _
    exact cutEdge_rung h m d₀ κ j j' hjj' i
  · intro i _
    exact cr_rail_ne h m d₀ hS j j' (fun e => by rw [e] at hjj'; omega) i
  · intro i hi
    constructor
    · intro hmem
      obtain ⟨i', hi', e | e⟩ := mem_ladderCrossings.1 hmem
      · obtain ⟨i'', hi'', e'⟩ :=
          exists_cr_rail_eq h m ho_α ho_ab d₀ hinj hS j j' j i i' hi hi' e
        exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inl e'⟩
      · obtain ⟨i'', hi'', e'⟩ :=
          exists_cr_rail_eq h m ho_α ho_ab d₀ hinj hS j j' j' i i' hi hi' e
        exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inr e'⟩
    · intro hmem
      obtain ⟨i', hi', e | e⟩ := mem_ladderCrossings.1 hmem
      · obtain ⟨i'', hi'', e'⟩ :=
          exists_cr_rail_eq h m ho_α ho_ab d₀ hinj hS j' j j i i' hi hi' e
        exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inl e'⟩
      · obtain ⟨i'', hi'', e'⟩ :=
          exists_cr_rail_eq h m ho_α ho_ab d₀ hinj hS j' j j' i i' hi hi' e
        exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inr e'⟩

include ho_ab hsurj in
/-- Every dart on the row of the `j`-th copy of the strand of a knot is a dart of the copy
followed from `d₀`, or opposite to one. -/
theorem exists_rail_eq (j : Fin m) (x : H × Fin m × Fin m)
    (hx : strandIdx t out m x.1 x.2.1 = j) :
    ∃ i < Q * m, x = rail h m out d₀ j i ∨ x = pairA a m (pairB b m (rail h m out d₀ j i)) := by
  obtain ⟨d, r, s⟩ := x
  have hm := j.pos
  have hs := s.isLt
  have hr : r = strandIdx t out m d j := by
    have e := congrArg (strandIdx t out m d) hx
    rwa [strandIdx_strandIdx] at e
  have key : ∀ q < Q, ∀ c < m, q * m + c < Q * m := by
    intro q hq c hc
    have h1 : (q + 1) * m ≤ Q * m := Nat.mul_le_mul_right m hq
    rw [Nat.add_mul] at h1
    omega
  by_cases ho : out d = out (a (b d₀))
  · obtain ⟨q, hq, rfl⟩ := hsurj d ho
    refine ⟨q * m + (m - 1 - s), key q hq _ (by omega), Or.inl ?_⟩
    rw [rail_mul_add h m d₀ j _ _ (by omega), hr]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    show (s : ℕ) = m - 1 - (m - 1 - s)
    omega
  · have ho' : out (a (b d)) = out (a (b d₀)) := by
      rw [ho_ab]
      cases h1 : out d <;> cases h2 : out (a (b d₀)) <;> simp_all
    obtain ⟨q, hq, hqd⟩ := hsurj (a (b d)) ho'
    refine ⟨q * m + (s : ℕ), key q hq _ hs, Or.inr ?_⟩
    rw [rail_mul_add h m d₀ j _ _ hs, hqd, hr, strandIdx_ab h m ho_ab]
    show (d, strandIdx t out m d j, s) =
      (a (b (a (b d))), (strandIdx t out m d j).rev.rev, (⟨m - 1 - s, by omega⟩ : Fin m).rev)
    rw [ab_ab h, Fin.rev_rev]
    refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
    rw [Fin.val_rev]
    show (s : ℕ) = m - (m - 1 - s + 1)
    omega

include ho_ab hsurj hS in
/-- The crossings met by two copies of the strand of a knot are the crossings on their rows. -/
theorem mem_ladderCrossings_rail (j j' : Fin m) (c : C) :
    c ∈ ladderCrossings cr (rail h m out d₀ j) (rail h m out d₀ j') (Q * m) ↔
      ∃ x, cr x = c ∧
        (strandIdx t out m x.1 x.2.1 = j ∨ strandIdx t out m x.1 x.2.1 = j') := by
  rw [mem_ladderCrossings]
  constructor
  · rintro ⟨i, _, rfl | rfl⟩
    · exact ⟨_, rfl, Or.inl (strandIdx_strandIdx t out m _ j)⟩
    · exact ⟨_, rfl, Or.inr (strandIdx_strandIdx t out m _ j')⟩
  · rintro ⟨x, rfl, hx | hx⟩
    · obtain ⟨i, hi, e | e⟩ := exists_rail_eq h m ho_ab d₀ hsurj j x hx
      · exact ⟨i, hi, Or.inl (congrArg cr e)⟩
      · exact ⟨i, hi, Or.inl (by rw [e, hS.cr_a, hS.cr_b])⟩
    · obtain ⟨i, hi, e | e⟩ := exists_rail_eq h m ho_ab d₀ hsurj j' x hx
      · exact ⟨i, hi, Or.inr (congrArg cr e)⟩
      · exact ⟨i, hi, Or.inr (by rw [e, hS.cr_a, hS.cr_b])⟩

end Assemble

end Cable

end StateCircles
