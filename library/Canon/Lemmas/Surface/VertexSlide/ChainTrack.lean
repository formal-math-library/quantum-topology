/-
Tracking the curves of two normal systems whose itineraries differ by inserted chains of states.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsItinerary
import Canon.Lemmas.Surface.VertexSlide.TrackPartner

/-!
# Tracking inserted chains of states between two normal systems

Let `N` and `N'` be two families of numbers of points on the sides of the faces of a
triangulated surface.  The numbers `N'` arise from `N` by *inserting chains*
(`Surface.IsChainInsertion`) when a map `Φ` of states and, for every state `P`, a chain
`ch P 0 = Φ P, ch P 1, …, ch P (len P - 1)` of states are given such that every itinerary step
of `N` from `P` to `P'` becomes the chain of itinerary steps of `N'` from `Φ P` through the chain
of `P` to `Φ P'`, the states of the chains are all different, and they exhaust the states of
`N'`.

If two cut normal curve systems have the numbers `N` and `N'`, then their curves correspond one
to one, and the curve of the second system which belongs to a curve of the first runs, forwards
or backwards, through the chains of the states of the first curve, one after the other.

## Main definitions

* `Surface.IsChainInsertion`: the numbers `N'` arise from the numbers `N` by inserting chains.

## Main statements

* `Surface.IdealTriangulation.IsCutCurveOf.exists_chain_partner`: the curve of the second
  system which follows the chains of the states of a cut curve of the first.
* `Surface.IdealTriangulation.IsNormalSystem.exists_equiv_chain_partner`: the curves of the two
  systems correspond one to one.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- There is a sequence of integers, indexed by the integers, with prescribed differences. -/
theorem exists_forall_add_one_eq_add (d : ℤ → ℤ) :
    ∃ J : ℤ → ℤ, J 0 = 0 ∧ ∀ κ, J (κ + 1) = J κ + d κ := by
  refine ⟨fun κ => Int.inductionOn' (motive := fun _ => ℤ) κ 0 0 (fun k _ v => v + d k)
    (fun k _ v => v - d (k - 1)), Int.inductionOn'_self, fun κ => ?_⟩
  rcases le_or_gt 0 κ with h | h
  · exact Int.inductionOn'_add_one h
  · have h1 : κ + 1 ≤ 0 := h
    have h2 := Int.inductionOn'_sub_one (motive := fun _ => ℤ) (zero := (0 : ℤ))
      (succ := fun k _ v => v + d k) (pred := fun k _ v => v - d (k - 1)) h1
    simp only [add_sub_cancel_right] at h2
    simp only [h2]
    ring

/-- Every integer lies in exactly one of the intervals cut out by a sequence of integers with
positive differences: it is the sum of a member of the sequence and a natural number smaller
than the difference to the next member. -/
theorem exists_eq_add_of_forall_add_one_eq_add {J : ℤ → ℤ} {d : ℤ → ℕ}
    (hJ : ∀ κ, J (κ + 1) = J κ + d κ) (hd : ∀ κ, 0 < d κ) (j : ℤ) :
    ∃ (κ : ℤ) (l : ℕ), l < d κ ∧ j = J κ + l := by
  have hmono : Monotone fun κ => J κ - κ := monotone_int_of_le_succ fun κ => by
    have h1 := hd κ
    have h2 := hJ κ
    omega
  have hbdd : ∃ b, ∀ z, J z ≤ j → z ≤ b := by
    refine ⟨max 0 (j - J 0), fun z hz => ?_⟩
    rcases le_or_gt z 0 with h | h
    · exact le_max_of_le_left h
    · have h1 := hmono h.le
      simp only at h1
      exact le_max_of_le_right (by omega)
  have hinh : ∃ z, J z ≤ j := by
    refine ⟨min 0 (j - J 0), ?_⟩
    have h1 := hmono (min_le_left 0 (j - J 0))
    have h2 := min_le_right 0 (j - J 0)
    simp only at h1
    omega
  obtain ⟨κ, hκ, hmax⟩ := Int.exists_greatest_of_bdd hbdd hinh
  have h1 : ¬ J (κ + 1) ≤ j := fun h => by
    have h2 := hmax _ h
    omega
  rw [hJ] at h1
  refine ⟨κ, (j - J κ).toNat, ?_, ?_⟩ <;> omega

/-- The numbers `N'` of points on the sides of the faces arise from the numbers `N` by
*inserting chains* of states.  Every state `P` has a chain `ch P 0`, …, `ch P (len P - 1)` of
states, which starts with the state `ch P 0 = Φ P`, the state `P` as a state of `N'`; the map
`Φ` is compatible with the passage to the other side of an edge.  For every itinerary step of
`N` from a state `P` to a state `P'`, the states of the chain of `P`, followed by `Φ P'`, are
consecutive itinerary steps of `N'`.  The states of the chains of the states of `N` are all
different, and every state of `N'` is one of them. -/
structure IsChainInsertion (side : F → Fin 3 → E) (N N' : F → Fin 3 → ℕ)
    (Φ : F × Fin 3 × ℕ → F × Fin 3 × ℕ) (len : F × Fin 3 × ℕ → ℕ)
    (ch : F × Fin 3 × ℕ → ℕ → F × Fin 3 × ℕ) : Prop where
  pos : ∀ P, 0 < len P
  zero : ∀ P, ch P 0 = Φ P
  lt : ∀ P, P.2.2 < N P.1 P.2.1 → (Φ P).2.2 < N' (Φ P).1 (Φ P).2.1
  rev : ∀ P, P.2.2 < N P.1 P.2.1 → stateRev side N' (Φ P) = Φ (stateRev side N P)
  step : ∀ P P', P.2.2 < N P.1 P.2.1 → IsItineraryStep side N P P' → ∀ l < len P,
    IsItineraryStep side N' (ch P l) (if l + 1 < len P then ch P (l + 1) else Φ P')
  inj : ∀ P Q l l', P.2.2 < N P.1 P.2.1 → Q.2.2 < N Q.1 Q.2.1 → l < len P → l' < len Q →
    ch P l = ch Q l' → P = Q ∧ l = l'
  cover : ∀ P', P'.2.2 < N' P'.1 P'.2.1 →
    ∃ P l, P.2.2 < N P.1 P.2.1 ∧ l < len P ∧ ch P l = P'

namespace IsChainInsertion

variable {side : F → Fin 3 → E} {N N' : F → Fin 3 → ℕ} {Φ : F × Fin 3 × ℕ → F × Fin 3 × ℕ}
  {len : F × Fin 3 × ℕ → ℕ} {ch : F × Fin 3 × ℕ → ℕ → F × Fin 3 × ℕ}

/-- Different states of `N` are different states of `N'`. -/
theorem injOn (hI : IsChainInsertion side N N' Φ len ch) {P Q : F × Fin 3 × ℕ}
    (hP : P.2.2 < N P.1 P.2.1) (hQ : Q.2.2 < N Q.1 Q.2.1) (h : Φ P = Φ Q) : P = Q := by
  rw [← hI.zero P, ← hI.zero Q] at h
  exact (hI.inj P Q 0 0 hP hQ (hI.pos P) (hI.pos Q) h).1

/-- The later states of a chain are not states of `N` as states of `N'`. -/
theorem ne (hI : IsChainInsertion side N N' Φ len ch) {P Q : F × Fin 3 × ℕ} {l : ℕ}
    (hP : P.2.2 < N P.1 P.2.1) (hQ : Q.2.2 < N Q.1 Q.2.1) (hl0 : 0 < l) (hl : l < len P) :
    ch P l ≠ Φ Q := by
  intro h
  rw [← hI.zero Q] at h
  have h1 := (hI.inj P Q l 0 hP hQ hl (hI.pos Q) h).2
  omega

/-- The chain of a state, followed by the next state of `N` as a state of `N'`, is a chain of
itinerary steps of `N'`. -/
theorem step_ite (hI : IsChainInsertion side N N' Φ len ch) {P P' : F × Fin 3 × ℕ}
    (hP : P.2.2 < N P.1 P.2.1) (hPP' : IsItineraryStep side N P P') (l : ℕ) (hl : l < len P) :
    IsItineraryStep side N' (if l < len P then ch P l else Φ P')
      (if l + 1 < len P then ch P (l + 1) else Φ P') := by
  rw [if_pos hl]
  exact hI.step P P' hP hPP' l hl

end IsChainInsertion

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E} {C : Set S}
  {δ : ℝ → S} {M : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
  [ChartedSpace (EuclideanHalfSpace 2) S] {n n' : ℕ} {γ : Fin n → ℝ → S}
  {γ' : Fin n' → ℝ → S}
  {K : Fin n → ℕ} {T : Fin n → ℤ → ℝ} {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3}
  {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {K' : Fin n' → ℕ} {T' : Fin n' → ℤ → ℝ} {G' : Fin n' → ℤ → F} {A' B' : Fin n' → ℤ → Fin 3}
  {Y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}
  {Φ : F × Fin 3 × ℕ → F × Fin 3 × ℕ} {len : F × Fin 3 × ℕ → ℕ}
  {ch : F × Fin 3 × ℕ → ℕ → F × Fin 3 × ℕ}

/-- **A chain of itinerary steps stays in one curve.**  If the first state of a chain of
itinerary steps of the numbers of points of a cut normal curve system is a state in one of the
curves, then so are the others. -/
theorem IsNormalSystem.isStateIn_of_chain (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    {i' : Fin n'} {L : ℕ} {Q : ℕ → F × Fin 3 × ℕ}
    (h0 : lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i')) (Q 0))
    (hQ : ∀ l < L, IsItineraryStep lam.side
      (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) (Q l) (Q (l + 1)))
    (l : ℕ) (hl : l ≤ L) : lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' i')) (Q l) := by
  have hv := h0.lt (subset_iUnion (fun i => range (γ' i)) i')
    (IsNormalSystem.finite_sideParams hcs')
  obtain ⟨i'', ε, t', f', a', b', y', hε, h', e0⟩ := hn'.exists_isCutCurveOf hcs' hv
  have hin := h'.isStateIn_cutState 0
  rw [range_mul_eq hε, e0] at hin
  obtain rfl : i'' = i' := hn'.eq_of_isStateIn hcs' hin h0
  have e1 := IsItineraryStep.eq_of_chain lam.sideLeTwo h'.step e0.symm hQ l hl
  rw [e1, ← range_mul_eq hε]
  exact h'.isStateIn_cutState _

/-- **The curve which follows the chains of a cut curve.**  Let the numbers of points of a cut
normal curve system arise from the numbers of points of a subset `C` by inserting chains, and
let `δ` be a cut curve of `C`.  Then a curve of the system, run forwards or backwards, is a cut
curve whose pieces have, one after the other, the states of the chains of the states of `δ`:
the chain of the piece `κ` of `δ` starts at the piece `J κ`, and one period of `δ` is one period
of this curve. -/
theorem IsCutCurveOf.exists_chain_partner
    (hI : IsChainInsertion lam.side (fun g k => (lam.sideParams C g k).ncard)
      (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) Φ len ch)
    (h : lam.IsCutCurveOf C δ M t f a b y) (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i)) :
    ∃ (i' : Fin n') (ε : ℝ) (t' : ℤ → ℝ) (f' : ℤ → F) (a' b' : ℤ → Fin 3)
      (y' : ℤ → ℝ → Fin 3 → ℝ) (J : ℤ → ℤ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (γ' i)) (fun s => γ' i' (ε * s)) (K' i') t' f' a' b' y' ∧
      (∀ κ, J (κ + M) = J κ + K' i') ∧
      ∀ κ, J (κ + 1) = J κ + len (lam.cutState C t f a y κ) ∧
        ∀ l < len (lam.cutState C t f a y κ),
          lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ + l) =
            ch (lam.cutState C t f a y κ) l := by
  obtain ⟨i', ε, t', f', a', b', y', hε, h', h0⟩ :=
    hn'.exists_isCutCurveOf hcs' (hI.lt _ (h.cutState_lt 0))
  obtain ⟨J, hJ0, hJ⟩ :=
    exists_forall_add_one_eq_add fun κ => (len (lam.cutState C t f a y κ) : ℤ)
  -- following one chain
  have hchain : ∀ κ, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ) =
      Φ (lam.cutState C t f a y κ) → ∀ l ≤ len (lam.cutState C t f a y κ),
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ + l) =
        if l < len (lam.cutState C t f a y κ) then ch (lam.cutState C t f a y κ) l
        else Φ (lam.cutState C t f a y (κ + 1)) := fun κ hκ l hl =>
    (IsItineraryStep.eq_of_chain lam.sideLeTwo h'.step
      (A := fun l => if l < len (lam.cutState C t f a y κ) then ch (lam.cutState C t f a y κ) l
        else Φ (lam.cutState C t f a y (κ + 1)))
      ((if_pos (hI.pos _)).trans ((hI.zero _).trans hκ.symm))
      (hI.step_ite (h.cutState_lt κ) (h.step κ)) l hl).symm
  have hfollow : ∀ κ, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ) =
      Φ (lam.cutState C t f a y κ) → ∀ l < len (lam.cutState C t f a y κ),
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ + l) =
        ch (lam.cutState C t f a y κ) l := fun κ hκ l hl => by
    rw [hchain κ hκ l hl.le, if_pos hl]
  have hnext : ∀ κ, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ) =
      Φ (lam.cutState C t f a y κ) →
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J (κ + 1)) =
        Φ (lam.cutState C t f a y (κ + 1)) := fun κ hκ => by
    rw [hJ, hchain κ hκ _ le_rfl, if_neg (lt_irrefl _)]
  have hnat : ∀ κ : ℕ, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ) =
      Φ (lam.cutState C t f a y κ) := by
    intro κ
    induction κ with
    | zero =>
      rw [Nat.cast_zero, hJ0]
      exact h0
    | succ κ ih =>
      rw [Nat.cast_succ]
      exact hnext _ ih
  -- the period of the first curve
  have hper : ∀ κ, lam.cutState C t f a y (κ + M) = lam.cutState C t f a y κ := fun κ => by
    have h1 := h.cut.cutState_add_mul (C := C) κ 1
    rwa [one_mul] at h1
  have hmono : StrictMono J := strictMono_int_of_lt_succ fun κ => by
    have h1 := hI.pos (lam.cutState C t f a y κ)
    have h2 := hJ κ
    omega
  have hJM : ∀ κ, J (κ + M) = J κ + J M := by
    have hD : ∀ κ, J (κ + 1 + M) - J (κ + 1) = J (κ + M) - J κ := fun κ => by
      rw [show κ + 1 + (M : ℤ) = κ + M + 1 by ring, hJ, hJ, hper]
      ring
    have hc : ∀ κ, J (κ + M) - J κ = J (0 + M) - J 0 := by
      intro κ
      induction κ using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [hD, ih]
      | pred i ih =>
        have h1 := hD (-(i : ℤ) - 1)
        rw [sub_add_cancel] at h1
        rw [← h1, ih]
    intro κ
    have h1 := hc κ
    rw [zero_add, hJ0] at h1
    linarith
  -- one period of the first curve is a multiple of the period of the second
  have e1 : lam.cutState (⋃ i, range (γ' i)) t' f' a' y' 0 =
      lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J M) := by
    have h2 := hper 0
    rw [zero_add] at h2
    rw [hnat M, h2]
    exact h0
  obtain ⟨K₀, hK₀⟩ := h'.cut.exists_eq_add_mul_of_cutState_eq h'.subset h'.finite h'.inj e1
  rw [zero_add] at hK₀
  have hM'pos : (0 : ℤ) < K' i' := by exact_mod_cast h'.cut.pos
  have hMpos : (0 : ℤ) < M := by exact_mod_cast h.cut.pos
  have hJMpos : 0 < J M := by
    have h1 := hmono hMpos
    rwa [hJ0] at h1
  -- it is exactly one period
  have hK₁ : K₀ = 1 := by
    by_contra hne
    have h2 : 2 ≤ K₀ := by
      have h3 : 0 < K₀ := by
        by_contra h4
        have h5 : K₀ * (K' i' : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) hM'pos.le
        omega
      omega
    have hlt : (K' i' : ℤ) < J M := by
      rw [hK₀]
      nlinarith
    obtain ⟨κ, l, hl, hκl⟩ :=
      exists_eq_add_of_forall_add_one_eq_add hJ (fun _ => hI.pos _) (K' i' : ℤ)
    have hκ0 : 0 ≤ κ := by
      by_contra h3
      have h4 : J (κ + 1) ≤ J 0 := hmono.monotone (by omega)
      rw [hJ, hJ0] at h4
      omega
    have hκM : κ < M := by
      by_contra h3
      have h4 : J M ≤ J κ := hmono.monotone (not_lt.1 h3)
      omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hκ0
    have e2 : lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (K' i') =
        Φ (lam.cutState C t f a y 0) := by
      have h3 := h'.cut.cutState_add_mul (C := ⋃ i, range (γ' i)) 0 1
      rw [show (0 : ℤ) + 1 * (K' i' : ℕ) = (K' i' : ℕ) by ring] at h3
      rw [h3]
      exact h0
    rw [hκl, hfollow k (hnat k) l hl] at e2
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [hI.zero] at e2
      have e3 := hI.injOn (h.cutState_lt k) (h.cutState_lt 0) e2
      obtain ⟨K₂, hK₂⟩ :=
        h.cut.exists_eq_add_mul_of_cutState_eq h.subset h.finite h.inj e3.symm
      rw [zero_add] at hK₂
      have h4 : (k : ℤ) = 0 :=
        Int.eq_zero_of_abs_lt_dvd ⟨K₂, by rw [hK₂]; ring⟩ (abs_lt.2 ⟨by omega, hκM⟩)
      rw [h4, hJ0] at hκl
      simp only [Nat.cast_zero, add_zero] at hκl
      omega
    · exact hI.ne (h.cutState_lt k) (h.cutState_lt 0) hl0 hl e2
  rw [hK₁, one_mul] at hK₀
  rw [hK₀] at hJM
  -- all the pieces
  have hall : ∀ κ, lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ) =
      Φ (lam.cutState C t f a y κ) := fun κ => by
    obtain ⟨K₂, k, hk⟩ := exists_natCast_eq_add_mul h.cut.pos κ
    have hJk : ∀ c : ℕ, ∀ κ, J (κ + c * M) = J κ + c * K' i' := by
      intro c
      induction c with
      | zero => intro κ; simp
      | succ c ih =>
        intro κ
        rw [show κ + ((c + 1 : ℕ) : ℤ) * M = κ + c * M + M by push_cast; ring, hJM, ih]
        push_cast
        ring
    have hJK : ∀ K₃ : ℤ, J (κ + K₃ * M) = J κ + K₃ * K' i' := by
      intro K₃
      rcases le_total 0 K₃ with h3 | h3
      · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h3
        exact hJk c κ
      · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h3)
        have h4 := hJk c (κ + K₃ * M)
        rw [show κ + K₃ * (M : ℤ) + (c : ℤ) * M = κ by rw [← hc]; ring] at h4
        rw [h4, ← hc]
        ring
    have h4 := hnat k
    rw [hk, hJK, h'.cut.cutState_add_mul, h.cut.cutState_add_mul] at h4
    exact h4
  exact ⟨i', ε, t', f', a', b', y', J, hε, h', hJM, fun κ => ⟨hJ κ, hfollow κ (hall κ)⟩⟩

/-- **The curves of two normal systems which differ by inserted chains correspond one to
one.**  Let the numbers of points of a cut normal curve system `γ'` arise from those of a cut
normal curve system `γ` by inserting chains, on a triangulated surface without boundary sides.
Then there is a bijection between the curves of the two systems such that the curve of the
second system which belongs to a curve `γ i` of the first, run forwards or backwards, is a cut
curve whose pieces have, one after the other, the states of the chains of the states of `γ i`:
the chain of the piece `κ` starts at the piece `J κ`, and one period of `γ i` is one period of
this curve. -/
theorem IsNormalSystem.exists_equiv_chain_partner
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (hn : lam.IsNormalSystem γ)
    (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (K i) (T i) (G i) (A i) (B i) (Y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (K' i) (T' i) (G' i) (A' i) (B' i) (Y' i))
    (hI : IsChainInsertion lam.side (fun g k => (lam.sideParams (⋃ i, range (γ i)) g k).ncard)
      (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) Φ len ch) :
    ∃ τ : Fin n ≃ Fin n', ∀ i, ∃ (ε : ℝ) (t' : ℤ → ℝ) (f' : ℤ → F) (a' b' : ℤ → Fin 3)
      (y' : ℤ → ℝ → Fin 3 → ℝ) (J : ℤ → ℤ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutCurveOf (⋃ i, range (γ' i)) (fun s => γ' (τ i) (ε * s)) (K' (τ i)) t' f' a' b'
        y' ∧
      (∀ κ, J (κ + K i) = J κ + K' (τ i)) ∧
      ∀ κ, J (κ + 1) = J κ +
          len (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ) ∧
        ∀ l < len (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ),
          lam.cutState (⋃ i, range (γ' i)) t' f' a' y' (J κ + l) =
            ch (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ) l := by
  have hfin := IsNormalSystem.finite_sideParams hcs
  have hfin' := IsNormalSystem.finite_sideParams hcs'
  have hsub : ∀ i, range (γ i) ⊆ ⋃ i, range (γ i) := fun i =>
    subset_iUnion (fun i => range (γ i)) i
  have hsub' : ∀ i, range (γ' i) ⊆ ⋃ i, range (γ' i) := fun i =>
    subset_iUnion (fun i => range (γ' i)) i
  have hsym := ncard_sideParams_partner hb (⋃ i, range (γ i)) (lam := lam)
  have hsym' := ncard_sideParams_partner hb (⋃ i, range (γ' i)) (lam := lam)
  choose τ ε t' f' a' b' y' J hε h' hJM hJ using fun i =>
    (hn.isCutCurveOf hcs i).exists_chain_partner hI hn' hcs'
  -- the states of the chains of a curve are states in its partner
  have hin : ∀ i κ, lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' (τ i)))
      (Φ (lam.cutState (⋃ i, range (γ i)) (T i) (G i) (A i) (Y i) κ)) := fun i κ => by
    have h1 := (h' i).isStateIn_cutState (J i κ)
    have h2 := (hJ i κ).2 0 (hI.pos _)
    rw [Nat.cast_zero, add_zero] at h2
    rwa [range_mul_eq (hε i), h2, hI.zero] at h1
  -- the images of the states in a curve are states in its partner
  have hin2 : ∀ i P, lam.IsStateIn (⋃ i, range (γ i)) (range (γ i)) P →
      lam.IsStateIn (⋃ i, range (γ' i)) (range (γ' (τ i))) (Φ P) := fun i P hP => by
    obtain ⟨κ, rfl | rfl⟩ := (hcs i).exists_cutState_of_isStateIn (hsub i) hfin hP
    · exact hin i κ
    · rw [← hI.rev _ ((hn.isCutCurveOf hcs i).cutState_lt κ)]
      exact (hin i κ).stateRev hb (hsub' _) hfin'
  have hinj : Function.Injective τ := by
    intro i₁ i₂ he
    have h1 := hin i₂ 0
    rw [← he, ← range_mul_eq (hε i₁)] at h1
    obtain ⟨j, hj⟩ := (h' i₁).cut.exists_cutState_of_isStateIn (h' i₁).subset hfin' h1
    obtain ⟨κ, l, hl, rfl⟩ := exists_eq_add_of_forall_add_one_eq_add
      (fun κ => (hJ i₁ κ).1) (fun _ => hI.pos _) j
    rw [(hJ i₁ κ).2 l hl] at hj
    have hv₁ := (hn.isCutCurveOf hcs i₁).cutState_lt κ
    have hv₂ := (hn.isCutCurveOf hcs i₂).cutState_lt 0
    rcases hj with hj | hj
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · rw [hI.zero] at hj
        have e := hI.injOn hv₂ hv₁ hj
        exact hn.eq_of_isStateIn hcs
          ((hcs i₁).isStateIn_cutState (⋃ i, range (γ i)) κ)
          (e ▸ (hcs i₂).isStateIn_cutState (⋃ i, range (γ i)) 0)
      · exact absurd hj.symm (hI.ne hv₁ hv₂ hl0 hl)
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · rw [hI.zero, hI.rev _ hv₁] at hj
        have e := hI.injOn hv₂ (stateRev_lt hsym hv₁) hj
        exact hn.eq_of_isStateIn hcs
          (((hcs i₁).isStateIn_cutState (⋃ i, range (γ i)) κ).stateRev hb (hsub i₁) hfin)
          (e ▸ (hcs i₂).isStateIn_cutState (⋃ i, range (γ i)) 0)
      · have hv' := (h' i₁).cutState_lt (J i₁ κ + l)
        rw [(hJ i₁ κ).2 l hl] at hv'
        have e := congrArg (stateRev lam.side
          (fun g k => (lam.sideParams (⋃ i, range (γ' i)) g k).ncard)) hj
        rw [stateRev_stateRev lam.sideLeTwo hb hsym' hv', hI.rev _ hv₂] at e
        exact absurd e.symm (hI.ne hv₁ (stateRev_lt hsym hv₂) hl0 hl)
  have hsurj : Function.Surjective τ := by
    intro i'
    have hR := (hcs' i').isStateIn_cutState (⋃ i, range (γ' i)) 0
    obtain ⟨P, l, hP, hl, e⟩ := hI.cover _ (hR.lt (hsub' i') hfin')
    obtain ⟨i, hi⟩ := IsNormalSystem.exists_isStateIn hcs hP
    refine ⟨i, ?_⟩
    obtain ⟨i₀, ε₀, t₀, f₀, a₀, b₀, y₀, -, h₀, e₀⟩ := hn.exists_isCutCurveOf hcs hP
    have hstep := h₀.step 0
    rw [e₀] at hstep
    have h2 := hn'.isStateIn_of_chain hcs' (i' := τ i) (L := len P)
      (Q := fun l => if l < len P then ch P l else Φ _)
      (by rw [if_pos (hI.pos P), hI.zero]; exact hin2 i P hi) (hI.step_ite hP hstep) l hl.le
    rw [if_pos hl] at h2
    rw [e] at h2
    exact hn'.eq_of_isStateIn hcs' h2 hR
  exact ⟨Equiv.ofBijective τ ⟨hinj, hsurj⟩, fun i =>
    ⟨ε i, t' i, f' i, a' i, b' i, y' i, J i, hε i, h' i, hJM i, hJ i⟩⟩

end IdealTriangulation

end Surface
