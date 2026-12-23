import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricCells
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The rings of flags round the edges of a signed gluing

Round an edge the flags alternate: the moves `2` and `3` lead from one to the next and return
after an even number of steps, and the move `0` gives the same ring from the other end of the
edge. The signs keep the two ends apart, so no edge is glued to itself reversed.

## Main definitions

* `Canon.TetrahedralGluing.ringFlag`: the flags round an edge from a chosen one;
* `Canon.TetrahedralGluing.ringEquiv`: all flags as an edge, a place in its ring and an end;
* `Canon.TetrahedralGluing.spokeEquiv`, `wedgeEquiv`, `fanEquiv`, `edgeEndEquiv`: the cells met
  in going round the edges.
-/

noncomputable section

namespace Canon

namespace TetrahedralGluing

open Function

variable (T : TetrahedralGluing)

/-- Two steps round an edge. -/
def ringStep : Equiv.Perm T.Flag where
  toFun x := T.move 3 (T.move 2 x)
  invFun x := T.move 2 (T.move 3 x)
  left_inv x := by simp [move_move]
  right_inv x := by simp [move_move]

/-- A chosen flag on an edge. -/
def edgeBase (E : T.Edge) : T.Flag := (E.out.1, edgeOrder E.out.2)

theorem flagEdge_edgeBase (E : T.Edge) : T.flagEdge (T.edgeBase E) = E := by
  rw [flagEdge, edgeBase, orderEdge_edgeOrder]
  exact Quot.out_eq E

/-- Half the number of steps round an edge. -/
def halfRing (E : T.Edge) : ℕ := minimalPeriod T.ringStep (T.edgeBase E)

theorem halfRing_pos (E : T.Edge) : 0 < T.halfRing E :=
  minimalPeriod_pos_of_mem_periodicPts (T.ringStep.injective.mem_periodicPts _)

/-- The number of steps round an edge. -/
def ringSize (E : T.Edge) : ℕ := 2 * T.halfRing E

instance (E : T.Edge) : NeZero (T.ringSize E) :=
  ⟨(Nat.mul_pos (by norm_num) (T.halfRing_pos E)).ne'⟩

theorem two_le_ringSize (E : T.Edge) : 2 ≤ T.ringSize E :=
  Nat.le_mul_of_pos_right 2 (T.halfRing_pos E)

/-- The flag after `k` steps. -/
def ringFlag (E : T.Edge) (k : ℕ) : T.Flag :=
  if Even k then T.ringStep^[k / 2] (T.edgeBase E)
  else T.move 2 (T.ringStep^[k / 2] (T.edgeBase E))

/-- The move that leads from the place `k` to the next. -/
def ringMove (k : ℕ) : Fin 4 := if Even k then 2 else 3

theorem ringFlag_succ (E : T.Edge) (k : ℕ) :
    T.ringFlag E (k + 1) = T.move (ringMove k) (T.ringFlag E k) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [ringMove, if_pos hk, ringFlag, if_neg (Nat.not_even_iff_odd.2 hk.add_one), ringFlag,
      if_pos hk]
    obtain ⟨m, rfl⟩ := hk
    rw [show (m + m + 1) / 2 = (m + m) / 2 by omega]
  · rw [ringMove, if_neg (Nat.not_even_iff_odd.2 hk), ringFlag, if_pos hk.add_one, ringFlag,
      if_neg (Nat.not_even_iff_odd.2 hk)]
    obtain ⟨m, rfl⟩ := hk
    rw [show (2 * m + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 by omega, iterate_succ_apply']
    rfl

theorem move_ringMove_succ (E : T.Edge) (k : ℕ) :
    T.move (ringMove k) (T.ringFlag E (k + 1)) = T.ringFlag E k := by
  rw [ringFlag_succ, move_move]

theorem ringFlag_add_ringSize (E : T.Edge) (k : ℕ) :
    T.ringFlag E (k + T.ringSize E) = T.ringFlag E k := by
  have h : ∀ i, T.ringStep^[i + T.halfRing E] (T.edgeBase E) = T.ringStep^[i] (T.edgeBase E) :=
    fun i => by rw [iterate_add_apply, halfRing, iterate_minimalPeriod]
  have heven : Even (k + T.ringSize E) ↔ Even k := by simp [ringSize, parity_simps]
  simp only [ringFlag, heven, show (k + T.ringSize E) / 2 = k / 2 + T.halfRing E by
    rw [ringSize]; omega, h]

theorem ringFlag_mod (E : T.Edge) (k : ℕ) :
    T.ringFlag E (k % T.ringSize E) = T.ringFlag E k := by
  have h : ∀ m i, T.ringFlag E (i + T.ringSize E * m) = T.ringFlag E i := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun i => by rw [Nat.mul_succ, ← add_assoc, ringFlag_add_ringSize, ih]
  conv_rhs => rw [← Nat.mod_add_div k (T.ringSize E), h]

theorem flagEdge_ringFlag (E : T.Edge) (k : ℕ) : T.flagEdge (T.ringFlag E k) = E := by
  induction k with
  | zero => simpa [ringFlag] using T.flagEdge_edgeBase E
  | succ k ih =>
    rw [ringFlag_succ, flagEdge_move T (by unfold ringMove; split_ifs <;> decide), ih]

theorem ringMove_eq (k : ℕ) : ringMove k = 2 ∨ ringMove k = 3 := by
  unfold ringMove
  split_ifs <;> simp

theorem move_zero_ne_move (x : T.Flag) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    T.move 0 x ≠ T.move j x := by
  rcases hj with rfl | rfl
  · intro e
    simp only [move_of_ne T (show (0 : Fin 4) ≠ 3 by decide),
      move_of_ne T (show (2 : Fin 4) ≠ 3 by decide), Prod.mk.injEq, true_and, mul_right_inj] at e
    exact absurd e (by decide)
  · intro e
    refine T.partner_ne (x.1, x.2 3) ?_
    rw [← partner_move_three, ← e, move_of_ne T (show (0 : Fin 4) ≠ 3 by decide)]
    simp [Equiv.swap_apply_def]

/-- The ring from the other end of an edge keeps off the ring in steps of odd length. -/
theorem move_zero_ne_ringFlag (E : T.Edge) : ∀ d k,
    T.move 0 (T.ringFlag E k) ≠ T.ringFlag E (k + (2 * d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro k
    rw [mul_zero, zero_add, ringFlag_succ]
    exact T.move_zero_ne_move _ (ringMove_eq k)
  | succ d ih =>
    intro k e
    refine ih (k + 1) ?_
    rw [ringFlag_succ, move_zero_comm T (ringMove_eq k), e,
      show k + 1 + (2 * d + 1) = k + (2 * d + 2) by omega,
      show k + (2 * (d + 1) + 1) = k + (2 * d + 2) + 1 by omega,
      show ringMove k = ringMove (k + (2 * d + 2)) by simp [ringMove, parity_simps],
      move_ringMove_succ]

variable {σ : T.Tetrahedron → ℤˣ} (hσ : T.IsSigned σ)
include hσ

theorem flagSign_ringFlag (E : T.Edge) (k : ℕ) :
    T.flagSign σ (T.ringFlag E k) = (-1) ^ k * T.flagSign σ (T.edgeBase E) := by
  induction k with
  | zero => simp [ringFlag]
  | succ k ih => rw [ringFlag_succ, flagSign_move hσ, ih, pow_succ]; simp

theorem even_iff_of_ringFlag_eq {E : T.Edge} {k l : ℕ}
    (h : T.ringFlag E k = T.ringFlag E l) : Even k ↔ Even l := by
  have e := congrArg (T.flagSign σ) h
  rw [flagSign_ringFlag T hσ, flagSign_ringFlag T hσ, mul_left_inj] at e
  rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd l with hl | hl <;>
    simp [hk, hl, hk.neg_one_pow, hl.neg_one_pow] at e ⊢
  simp [Nat.not_even_iff_odd.2 hk, Nat.not_even_iff_odd.2 hl]

/-- The flags round an edge before the first return are different. -/
theorem ringFlag_injOn (E : T.Edge) {k l : ℕ} (hk : k < T.ringSize E) (hl : l < T.ringSize E)
    (h : T.ringFlag E k = T.ringFlag E l) : k = l := by
  have hp := T.even_iff_of_ringFlag_eq hσ h
  have hh : T.ringStep^[k / 2] (T.edgeBase E) = T.ringStep^[l / 2] (T.edgeBase E) := by
    by_cases hk' : Even k
    · simpa [ringFlag, hk', hp.1 hk'] using h
    · simp only [ringFlag, if_neg hk', if_neg (mt hp.2 hk')] at h
      simpa [move_move] using congrArg (T.move 2) h
  rw [ringSize] at hk hl
  have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := T.ringStep) (x := T.edgeBase E)
    (show k / 2 < T.halfRing E by omega) (show l / 2 < T.halfRing E by omega)).1 hh
  rw [Nat.even_iff, Nat.even_iff] at hp
  omega

theorem move_zero_ne_ringFlag' (E : T.Edge) (k l : ℕ) :
    T.move 0 (T.ringFlag E k) ≠ T.ringFlag E l := by
  intro e
  have es := congrArg (T.flagSign σ) e
  rw [flagSign_move hσ, flagSign_ringFlag T hσ, flagSign_ringFlag T hσ, ← neg_mul,
    mul_left_inj] at es
  obtain ⟨m, hm⟩ : ∃ m, k ≤ l + T.ringSize E * m := ⟨k, by
    have := Nat.le_mul_of_pos_left k (Nat.lt_of_lt_of_le Nat.two_pos (T.two_le_ringSize E))
    omega⟩
  have hodd : Odd (l + T.ringSize E * m - k) := by
    rw [Nat.odd_sub hm]
    have : Even (T.ringSize E * m) := ((even_two_mul _).mul_right m)
    rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd l with hl | hl <;>
      simp [hk.neg_one_pow, hl.neg_one_pow] at es ⊢ <;>
      simp [Nat.even_add, Nat.odd_add, this, hk, hl, Nat.not_even_iff_odd.2,
        Nat.not_odd_iff_even.2]
  obtain ⟨d, hd⟩ := hodd
  refine T.move_zero_ne_ringFlag E d k (e.trans ?_)
  rw [show k + (2 * d + 1) = l + T.ringSize E * m by omega, ← ringFlag_mod T E (_ + _),
    Nat.add_mul_mod_self_left, ringFlag_mod]

/-- The flag at a place and an end. -/
def ringPoint (p : Σ E : T.Edge, Fin (T.ringSize E) × Bool) : T.Flag :=
  if p.2.2 then T.move 0 (T.ringFlag p.1 p.2.1) else T.ringFlag p.1 p.2.1

omit hσ in
theorem ringFlag_fin_succ (E : T.Edge) (k : Fin (T.ringSize E)) :
    T.ringFlag E ((k + 1 : Fin (T.ringSize E)) : ℕ) = T.ringFlag E (k + 1) := by
  rw [Fin.val_add, ringFlag_mod]
  congr 1
  simp [Nat.one_mod_eq_one.2 (show T.ringSize E ≠ 1 by linarith [T.two_le_ringSize E])]

omit hσ in
theorem ringFlag_fin_pred (E : T.Edge) (k : Fin (T.ringSize E)) :
    T.ringFlag E (((k - 1 : Fin (T.ringSize E)) : ℕ) + 1) = T.ringFlag E k := by
  rw [← ringFlag_fin_succ, sub_add_cancel]

omit hσ in
theorem even_fin_succ (E : T.Edge) (k : Fin (T.ringSize E)) :
    Even ((k + 1 : Fin (T.ringSize E)) : ℕ) ↔ ¬Even (k : ℕ) := by
  have hdvd : 2 ∣ T.ringSize E := ⟨_, rfl⟩
  rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (show T.ringSize E ≠ 1 by
    linarith [T.two_le_ringSize E]), Nat.even_iff, Nat.mod_mod_of_dvd _ hdvd, Nat.even_iff]
  omega

/-- **All flags:** an edge, a place in its ring and an end. -/
def ringEquiv : (Σ E : T.Edge, Fin (T.ringSize E) × Bool) ≃ T.Flag :=
  Equiv.ofBijective T.ringPoint <| by
    constructor
    · rintro ⟨E, k, b⟩ ⟨E', l, b'⟩ e
      have hE : ∀ E k b, T.flagEdge (T.ringPoint ⟨E, k, b⟩) = E := fun E k b => by
        cases b <;> simp [ringPoint, flagEdge_move, flagEdge_ringFlag]
      obtain rfl : E = E' := by rw [← hE E k b, ← hE E' l b', e]
      cases b <;> cases b' <;> simp only [ringPoint] at e
      · rw [Fin.ext (T.ringFlag_injOn hσ E k.2 l.2 (by simpa using e))]
      · exact absurd (by simpa using e.symm) (T.move_zero_ne_ringFlag' hσ E l k)
      · exact absurd (by simpa using e) (T.move_zero_ne_ringFlag' hσ E k l)
      · rw [Fin.ext (T.ringFlag_injOn hσ E k.2 l.2
          ((Function.LeftInverse.injective (T.move_move 0)) (by simpa using e)))]
    · intro f
      set E := T.flagEdge f with hEdef
      let R : T.Flag → Prop := fun g => ∃ k b, T.ringPoint ⟨E, k, b⟩ = g
      have hbase : R (T.edgeBase E) := ⟨0, false, by simp [ringPoint, ringFlag]⟩
      have hclosed : ∀ j ∈ ({0, 2, 3} : Finset (Fin 4)), ∀ g, R g → R (T.move j g) := by
        rintro j hj _ ⟨k, b, rfl⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨k, !b, by cases b <;> simp [ringPoint, move_move]⟩
        have hj' : j = 2 ∨ j = 3 := by simpa using hj
        by_cases hjk : j = ringMove k
        · refine ⟨k + 1, b, ?_⟩
          cases b <;> simp [ringPoint, ringFlag_fin_succ, ringFlag_succ, ← hjk,
            move_zero_comm T hj']
        · have hp : j = ringMove ((k - 1 : Fin (T.ringSize E)) : ℕ) := by
            have h := T.even_fin_succ E (k - 1)
            rw [sub_add_cancel] at h
            revert hjk
            rcases hj' with rfl | rfl <;> by_cases hk : Even (k : ℕ) <;>
              simp_all [ringMove]
          refine ⟨k - 1, b, ?_⟩
          have e : T.move j (T.ringFlag E k) = T.ringFlag E (k - 1 : Fin (T.ringSize E)) := by
            rw [← T.ringFlag_fin_pred E k, hp, move_ringMove_succ]
          cases b <;> simp [ringPoint, e, ← move_zero_comm T hj']
      have hiff : ∀ j ∈ ({0, 2, 3} : Finset (Fin 4)), ∀ g, R (T.move j g) ↔ R g :=
        fun j hj g => ⟨fun h => by simpa [move_move] using hclosed j hj _ h, hclosed j hj g⟩
      have hc : T.cell {0, 2, 3} (T.edgeBase E) = T.cell {0, 2, 3} f :=
        T.cellEquivEdge.injective (T.flagEdge_edgeBase E)
      have : R f := (Eq.mp (congrArg (Cell.lift R fun j hj g => propext (hiff j hj g)) hc)) hbase
      obtain ⟨k, b, e⟩ := this
      exact ⟨⟨E, k, b⟩, e⟩

/-- The flag at a place, seen from the first end. -/
def placeFlag (p : Σ E : T.Edge, Fin (T.ringSize E)) : T.Flag := T.ringFlag p.1 p.2

theorem ringEquiv_apply (p : Σ E : T.Edge, Fin (T.ringSize E) × Bool) :
    T.ringEquiv hσ p = T.ringPoint p := rfl

theorem move_zero_ringEquiv (E : T.Edge) (k : Fin (T.ringSize E)) (b : Bool) :
    T.move 0 (T.ringEquiv hσ ⟨E, k, b⟩) = T.ringEquiv hσ ⟨E, k, !b⟩ := by
  cases b <;> simp [ringEquiv_apply, ringPoint, move_move]

theorem move_ringEquiv (E : T.Edge) (k : Fin (T.ringSize E)) (b : Bool) :
    T.move (ringMove k) (T.ringEquiv hσ ⟨E, k, b⟩) = T.ringEquiv hσ ⟨E, k + 1, b⟩ := by
  cases b <;>
    simp [ringEquiv_apply, ringPoint, ringFlag_fin_succ, ringFlag_succ,
      move_zero_comm T (ringMove_eq k)]

/-- A function of the coordinates that a move keeps. -/
theorem comp_ringEquiv_symm_move {α : Type*} (g : (Σ E : T.Edge, Fin (T.ringSize E) × Bool) → α)
    {j : Fin 4} (hj : j = 2 ∨ j = 3)
    (h : ∀ E (k : Fin (T.ringSize E)) b, ringMove k = j → g ⟨E, k + 1, b⟩ = g ⟨E, k, b⟩)
    (x : T.Flag) :
    g ((T.ringEquiv hσ).symm (T.move j x)) = g ((T.ringEquiv hσ).symm x) := by
  obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hσ).surjective x
  by_cases hjk : ringMove k = j
  · rw [← hjk, move_ringEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h E k b hjk]
  · have hp : ringMove ((k - 1 : Fin (T.ringSize E)) : ℕ) = j := by
      have h := T.even_fin_succ E (k - 1)
      rw [sub_add_cancel] at h
      revert hjk
      rcases hj with rfl | rfl <;> by_cases hk : Even (k : ℕ) <;> simp_all [ringMove]
    have h1 := T.move_ringEquiv hσ E (k - 1) b
    rw [sub_add_cancel, hp] at h1
    have h2 := h E (k - 1) b hp
    rw [sub_add_cancel] at h2
    rw [← h1, move_move, h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h2]

theorem comp_ringEquiv_symm_move_zero {α : Type*}
    (g : (Σ E : T.Edge, Fin (T.ringSize E) × Bool) → α)
    (h : ∀ E (k : Fin (T.ringSize E)) b, g ⟨E, k, !b⟩ = g ⟨E, k, b⟩) (x : T.Flag) :
    g ((T.ringEquiv hσ).symm (T.move 0 x)) = g ((T.ringEquiv hσ).symm x) := by
  obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hσ).surjective x
  rw [move_zero_ringEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

/-- The wedges round the edges are the cells over `{0}`. -/
def wedgeEquiv : T.Cell {0} ≃ Σ E : T.Edge, Fin (T.ringSize E) where
  toFun := Cell.lift
    (fun x => (⟨((T.ringEquiv hσ).symm x).1, ((T.ringEquiv hσ).symm x).2.1⟩ :
      Σ E, Fin (T.ringSize E)))
    fun j hj x => by
      obtain rfl := Finset.mem_singleton.1 hj
      exact T.comp_ringEquiv_symm_move_zero hσ
        (fun p => (⟨p.1, p.2.1⟩ : Σ E, Fin (T.ringSize E))) (fun _ _ _ => rfl) x
  invFun p := T.cell {0} (T.placeFlag p)
  left_inv := by
    rintro ⟨x⟩
    obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hσ).surjective x
    show T.cell _ (T.placeFlag ⟨((T.ringEquiv hσ).symm _).1, _⟩) = T.cell _ _
    rw [Equiv.symm_apply_apply]
    cases b
    · rfl
    · exact (cell_move T (Finset.mem_singleton_self 0) _).symm
  right_inv p := by
    show (⟨((T.ringEquiv hσ).symm (T.placeFlag p)).1, _⟩ : Σ E, Fin (T.ringSize E)) = p
    rw [show T.placeFlag p = T.ringEquiv hσ ⟨p.1, p.2, false⟩ from rfl, Equiv.symm_apply_apply]

/-- The place of the spoke of the sort `j` at a wedge: the wedge's own or the next one's. -/
def spokePlace (j : Fin 4) (p : Σ E : T.Edge, Fin (T.ringSize E) × Bool) :
    Σ E : T.Edge, Fin (T.ringSize E) :=
  ⟨p.1, if ringMove p.2.1 = j then p.2.1 + 1 else p.2.1⟩

omit hσ in
theorem spokePlace_step (j : Fin 4) {E : T.Edge} {k : Fin (T.ringSize E)} (b : Bool)
    (h : ringMove k = j) :
    T.spokePlace j ⟨E, k + 1, b⟩ = T.spokePlace j ⟨E, k, b⟩ := by
  have hne : ringMove ((k + 1 : Fin (T.ringSize E)) : ℕ) ≠ j := by
    rw [← h]
    by_cases hk : Even (k : ℕ) <;> simp [ringMove, even_fin_succ, hk]
  simp [spokePlace, h, hne]

/-- The spokes round the edges: the cells over `{0, 2}` and `{0, 3}`, a spoke standing before its
place. -/
def spokeEquiv : T.Cell {0, 2} ⊕ T.Cell {0, 3} ≃ Σ E : T.Edge, Fin (T.ringSize E) where
  toFun := Sum.elim
    (Cell.lift (fun x => T.spokePlace 2 ((T.ringEquiv hσ).symm x)) fun j hj x => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact T.comp_ringEquiv_symm_move_zero hσ _ (fun _ _ _ => rfl) x
      · obtain rfl := Finset.mem_singleton.1 hj
        exact T.comp_ringEquiv_symm_move hσ _ (.inl rfl)
          (fun _ _ b h => T.spokePlace_step 2 b h) x)
    (Cell.lift (fun x => T.spokePlace 3 ((T.ringEquiv hσ).symm x)) fun j hj x => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact T.comp_ringEquiv_symm_move_zero hσ _ (fun _ _ _ => rfl) x
      · obtain rfl := Finset.mem_singleton.1 hj
        exact T.comp_ringEquiv_symm_move hσ _ (.inr rfl)
          (fun _ _ b h => T.spokePlace_step 3 b h) x)
  invFun p := if Even (p.2 : ℕ) then .inr (T.cell {0, 3} (T.placeFlag p))
    else .inl (T.cell {0, 2} (T.placeFlag p))
  left_inv := by
    have key : ∀ (J : Finset (Fin 4)) (j : Fin 4) (E : T.Edge) (k : Fin (T.ringSize E)) (b : Bool),
        0 ∈ J → j ∈ J → T.cell J (T.placeFlag (T.spokePlace j ⟨E, k, b⟩)) =
          T.cell J (T.ringEquiv hσ ⟨E, k, b⟩) := by
      intro J j E k b h0 hj
      have hb : T.cell J (T.ringEquiv hσ ⟨E, k, b⟩) = T.cell J (T.ringFlag E k) := by
        cases b
        · rfl
        · exact cell_move T h0 _
      rw [hb]
      simp only [spokePlace, placeFlag]
      split_ifs with h
      · rw [ringFlag_fin_succ, ringFlag_succ, h, cell_move T hj]
      · rfl
    rintro (⟨⟨x⟩⟩ | ⟨⟨x⟩⟩) <;> obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hσ).surjective x
    · have hp : ¬Even ((T.spokePlace 2 ⟨E, k, b⟩).2 : ℕ) := by
        by_cases hk : Even (k : ℕ) <;> simp [spokePlace, ringMove, hk, even_fin_succ]
      show (fun p : Σ E, Fin (T.ringSize E) => if Even (p.2 : ℕ) then
          (Sum.inr (T.cell {0, 3} (T.placeFlag p)) : T.Cell {0, 2} ⊕ T.Cell {0, 3})
          else Sum.inl (T.cell {0, 2} (T.placeFlag p)))
        (T.spokePlace 2 ((T.ringEquiv hσ).symm _)) = _
      rw [(T.ringEquiv hσ).symm_apply_apply ⟨E, k, b⟩]
      refine (if_neg hp).trans ?_
      exact congrArg Sum.inl (key {0, 2} 2 E k b (by decide) (by decide))
    · have hp : Even ((T.spokePlace 3 ⟨E, k, b⟩).2 : ℕ) := by
        by_cases hk : Even (k : ℕ) <;> simp [spokePlace, ringMove, hk, even_fin_succ]
      show (fun p : Σ E, Fin (T.ringSize E) => if Even (p.2 : ℕ) then
          (Sum.inr (T.cell {0, 3} (T.placeFlag p)) : T.Cell {0, 2} ⊕ T.Cell {0, 3})
          else Sum.inl (T.cell {0, 2} (T.placeFlag p)))
        (T.spokePlace 3 ((T.ringEquiv hσ).symm _)) = _
      rw [(T.ringEquiv hσ).symm_apply_apply ⟨E, k, b⟩]
      refine (if_pos hp).trans ?_
      exact congrArg Sum.inr (key {0, 3} 3 E k b (by decide) (by decide))
  right_inv := by
    rintro ⟨E, k⟩
    by_cases hk : Even (k : ℕ)
    · simp only [if_pos hk]
      show T.spokePlace 3 ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, false⟩)) = _
      rw [Equiv.symm_apply_apply]
      simp [spokePlace, ringMove, hk]
    · simp only [if_neg hk]
      show T.spokePlace 2 ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, false⟩)) = _
      rw [Equiv.symm_apply_apply]
      simp [spokePlace, ringMove, hk]

/-- The two triangles at each spoke: the cells over `{2}` and `{3}`. -/
def fanEquiv : T.Cell {2} ⊕ T.Cell {3} ≃ Σ E : T.Edge, Fin (T.ringSize E) × Bool where
  toFun := Sum.elim
    (Cell.lift (fun x => (⟨_, (T.spokePlace 2 ((T.ringEquiv hσ).symm x)).2,
        ((T.ringEquiv hσ).symm x).2.2⟩ : Σ E, Fin (T.ringSize E) × Bool)) fun j hj x => by
      obtain rfl := Finset.mem_singleton.1 hj
      exact T.comp_ringEquiv_symm_move hσ
        (fun p => (⟨_, (T.spokePlace 2 p).2, p.2.2⟩ : Σ E, Fin (T.ringSize E) × Bool))
        (.inl rfl) (fun E k b h => congrArg
          (fun q : Σ E, Fin (T.ringSize E) => (⟨q.1, q.2, b⟩ : Σ E, Fin (T.ringSize E) × Bool))
          (T.spokePlace_step 2 b h)) x)
    (Cell.lift (fun x => (⟨_, (T.spokePlace 3 ((T.ringEquiv hσ).symm x)).2,
        ((T.ringEquiv hσ).symm x).2.2⟩ : Σ E, Fin (T.ringSize E) × Bool)) fun j hj x => by
      obtain rfl := Finset.mem_singleton.1 hj
      exact T.comp_ringEquiv_symm_move hσ
        (fun p => (⟨_, (T.spokePlace 3 p).2, p.2.2⟩ : Σ E, Fin (T.ringSize E) × Bool))
        (.inr rfl) (fun E k b h => congrArg
          (fun q : Σ E, Fin (T.ringSize E) => (⟨q.1, q.2, b⟩ : Σ E, Fin (T.ringSize E) × Bool))
          (T.spokePlace_step 3 b h)) x)
  invFun p := if Even (p.2.1 : ℕ) then .inr (T.cell {3} (T.ringEquiv hσ p))
    else .inl (T.cell {2} (T.ringEquiv hσ p))
  left_inv := by
    have key : ∀ (J : Finset (Fin 4)) (j : Fin 4) (E : T.Edge) (k : Fin (T.ringSize E)) (b : Bool),
        j ∈ J → T.cell J (T.ringEquiv hσ ⟨E, (T.spokePlace j ⟨E, k, b⟩).2, b⟩) =
          T.cell J (T.ringEquiv hσ ⟨E, k, b⟩) := by
      intro J j E k b hj
      simp only [spokePlace]
      split_ifs with h
      · rw [← move_ringEquiv T hσ, h, cell_move T hj]
      · rfl
    rintro (⟨⟨x⟩⟩ | ⟨⟨x⟩⟩) <;> obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hσ).surjective x
    · have hp : ¬Even ((T.spokePlace 2 ⟨E, k, b⟩).2 : ℕ) := by
        by_cases hk : Even (k : ℕ) <;> simp [spokePlace, ringMove, hk, even_fin_succ]
      show (fun p : Σ E, Fin (T.ringSize E) × Bool => if Even (p.2.1 : ℕ) then
          (Sum.inr (T.cell {3} (T.ringEquiv hσ p)) : T.Cell {2} ⊕ T.Cell {3})
          else Sum.inl (T.cell {2} (T.ringEquiv hσ p)))
        ⟨_, (T.spokePlace 2 ((T.ringEquiv hσ).symm _)).2, ((T.ringEquiv hσ).symm _).2.2⟩ = _
      rw [(T.ringEquiv hσ).symm_apply_apply ⟨E, k, b⟩]
      refine (if_neg hp).trans ?_
      exact congrArg Sum.inl (key {2} 2 E k b (by decide))
    · have hp : Even ((T.spokePlace 3 ⟨E, k, b⟩).2 : ℕ) := by
        by_cases hk : Even (k : ℕ) <;> simp [spokePlace, ringMove, hk, even_fin_succ]
      show (fun p : Σ E, Fin (T.ringSize E) × Bool => if Even (p.2.1 : ℕ) then
          (Sum.inr (T.cell {3} (T.ringEquiv hσ p)) : T.Cell {2} ⊕ T.Cell {3})
          else Sum.inl (T.cell {2} (T.ringEquiv hσ p)))
        ⟨_, (T.spokePlace 3 ((T.ringEquiv hσ).symm _)).2, ((T.ringEquiv hσ).symm _).2.2⟩ = _
      rw [(T.ringEquiv hσ).symm_apply_apply ⟨E, k, b⟩]
      refine (if_pos hp).trans ?_
      exact congrArg Sum.inr (key {3} 3 E k b (by decide))
  right_inv := by
    rintro ⟨E, k, b⟩
    by_cases hk : Even (k : ℕ)
    · simp only [if_pos hk]
      show (⟨_, (T.spokePlace 3 ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, b⟩))).2, _⟩ :
        Σ E, Fin (T.ringSize E) × Bool) = _
      rw [Equiv.symm_apply_apply]
      simp [spokePlace, ringMove, hk]
    · simp only [if_neg hk]
      show (⟨_, (T.spokePlace 2 ((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨E, k, b⟩))).2, _⟩ :
        Σ E, Fin (T.ringSize E) × Bool) = _
      rw [Equiv.symm_apply_apply]
      simp [spokePlace, ringMove, hk]

/-- The cells over `{2, 3}` are the ends of the edges. -/
def edgeEndEquiv : T.Cell {2, 3} ≃ T.Edge × Bool where
  toFun := Cell.lift (fun x => (((T.ringEquiv hσ).symm x).1, ((T.ringEquiv hσ).symm x).2.2))
    fun j hj x => T.comp_ringEquiv_symm_move hσ (fun p => (p.1, p.2.2))
      (by simpa using hj) (fun _ _ _ _ => rfl) x
  invFun p := T.cell {2, 3} (T.ringEquiv hσ ⟨p.1, 0, p.2⟩)
  left_inv := by
    rintro ⟨x⟩
    obtain ⟨⟨E, k, b⟩, rfl⟩ := (T.ringEquiv hσ).surjective x
    show (fun p : T.Edge × Bool => T.cell {2, 3} (T.ringEquiv hσ ⟨p.1, 0, p.2⟩))
      (((T.ringEquiv hσ).symm _).1, ((T.ringEquiv hσ).symm _).2.2) = _
    rw [Equiv.symm_apply_apply]
    have h : ∀ (n : ℕ) (hn : n < T.ringSize E), T.cell {2, 3} (T.ringEquiv hσ ⟨E, ⟨n, hn⟩, b⟩) =
        T.cell {2, 3} (T.ringEquiv hσ ⟨E, 0, b⟩) := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        have e : (⟨n + 1, hn⟩ : Fin (T.ringSize E)) = ⟨n, (Nat.lt_succ_self n).trans hn⟩ + 1 :=
          Fin.ext (by
            rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hn])
        rw [e, ← move_ringEquiv T hσ, cell_move T (by
          rcases ringMove_eq n with h | h <;> simp [h]), ih]
    exact (h k k.2).symm
  right_inv p := by
    show (((T.ringEquiv hσ).symm (T.ringEquiv hσ ⟨p.1, 0, p.2⟩)).1, _) = p
    rw [Equiv.symm_apply_apply]

end TetrahedralGluing

end Canon
