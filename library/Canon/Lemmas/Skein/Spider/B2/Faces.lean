/-
The faces of B2 webs.
-/
import Canon.Lemmas.Skein.Spider.B2.Encode
import Canon.Lemmas.Skein.Spider.Shading

/-!
# The faces of B2 webs

A B2 web without lower ends, tetravalent vertices allowed, is drawn in the lower half plane. It is
non-elliptic exactly when it has no internal double edge and each face of the drawing that does not
touch the real line has at least four sides.

The sides are counted by the vertices on the boundary of a face. In a normal form this boundary runs
along chords and turns at vertices, where two chords cross or share a merge. So it is a closed walk
in a graph on the chords, and this graph has no triangle.

## Main results

* `Skein.B2.isNonElliptic_iff_four_vertices`: non-elliptic webs and their internal faces.
-/

namespace Skein.B2

open PlanarWebSignature WebDrawing Strand

/-! ### Vertices with two capped legs -/

/-- The shadings of a vertex whose first two legs are capped. -/
theorem shaded_joinOp {v : extendedSignature.Vertex} {m : ℕ}
    (hv : (extendedSignature.legs v).length = m + 2) {k : ℕ} {g h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded Piece.touch (joinOp v k) g h n p) : Continues k 2 m g h ∧
      (∀ r ≤ 2, g (k + r) = true → 1 ≤ n) ∧ (∀ r ≤ m, h (k + r) = true → 1 ≤ n) ∧
        (p → (∃ j, g j = true) ∨ ∃ j, h j = true) := by
  simp only [joinOp, shaded_cons_iff, shaded_nil_iff, Piece.dom, Piece.cod, List.length_nil,
    List.length_cons, hv] at hs
  obtain ⟨g₁, _, _, h₁, ⟨g₂, _, _, h₂, ⟨_, _, _, h₃, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩, rfl, e₃⟩, rfl,
    e₄⟩ := hs
  have a₁ : g₁ (k + 3) = g (k + 1) :=
    (h₂.2 (k + 1) le_rfl).symm.trans ((h₂.1 _ le_rfl).trans (h₁.1 _ (by omega)))
  have a₂ : ∀ r, g₁ (k + 4 + r) = h (k + r) := fun r =>
    ((h₃.2 (k + r) (by omega)).trans ((h₂.2 _ (by omega)).trans (congrArg g₁ (by omega)))).symm
  have a₃ : ∀ j ≤ k, h j = g j := fun j hj => (h₃.1 j hj).trans ((h₂.1 j (by omega)).trans
    (h₁.1 j (by omega)))
  have a₄ : ∀ j, k ≤ j → h (j + m) = g (j + 2) := fun j hj => by
    have e := h₁.2 (j + 2) (by omega)
    have e' := a₂ (j + m - k)
    rw [show k + (j + m - k) = j + m by omega, show k + 4 + (j + m - k) = j + 2 + (m + 2) by omega]
      at e'
    exact e'.symm.trans e
  have key : ∀ r ≤ m + 2, g₁ (k + 2 + r) = true →
      1 ≤ Piece.touch (k + 2) g₁ (.vertex v : extendedSignature.Piece) := fun r hr hg =>
    (Piece.touch_eq_one_iff.2 ⟨⟨v, rfl⟩, k + 2 + r, by omega, by simp [Piece.cod, hv, hr], hg⟩).ge
  refine ⟨⟨a₃, a₄⟩, fun r hr hg => ?_, fun r hr hh => ?_, fun hp => ?_⟩
  · refine le_add_right ?_
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · exact key 2 (by omega) ((a₂ 0).trans ((a₃ _ le_rfl).trans hg))
    · exact key 1 (by omega) (a₁.trans hg)
    · exact key 0 (by omega) ((h₁.1 _ le_rfl).trans hg)
  · refine le_add_right (key (r + 2) (by omega) ?_)
    rw [show k + 2 + (r + 2) = k + 4 + r by omega, a₂, hh]
  · have e₅ : (∃ j, g₁ j = true) → (∃ j, g j = true) ∨ ∃ j, h j = true := fun ⟨j, hj⟩ => by
      rcases le_or_gt j (k + 2) with hl | hl
      · exact .inl ⟨j, (h₁.1 j hl).symm.trans hj⟩
      · obtain rfl | hl : j = k + 3 ∨ k + 4 ≤ j := by omega
        · exact .inl ⟨_, a₁.symm.trans hj⟩
        · exact .inr ⟨k + (j - (k + 4)), (a₂ _).symm.trans (by rwa [Nat.add_sub_cancel' hl])⟩
    have e₆ : (∃ j, g₂ j = true) → ∃ j, g₁ j = true := fun ⟨j, hj⟩ => by
      rcases le_or_gt j (k + 1) with hl | hl
      · exact ⟨j, (h₂.1 j hl).symm.trans hj⟩
      · exact ⟨j + 2, (h₂.2 j hl.le).symm.trans hj⟩
    rw [e₄, e₃, e₂, e₁] at hp
    rcases hp with hp | hp | hp | hp
    exacts [.inl hp, e₅ hp, e₅ (e₆ hp), .inr hp]

/-! ### Turns of the boundary -/

/-- Whether the strand number `j` has a shaded region on one of its sides only. -/
def strandParity (h : ℕ → Bool) (j : ℕ) : ZMod 2 := if h j = h (j + 1) then 0 else 1

/-- The number of pairs with the member `a`, modulo two. -/
def memberParity (K : Finset (Sym2 ℕ)) (a : ℕ) : ZMod 2 := ∑ e ∈ K, if a ∈ e then 1 else 0

/-- The parities of two strands before and after they cross. -/
theorem strandParity_cross : ∀ x₀ x₁ x₂ y : Bool,
    ((if x₀ = y then 0 else 1 : ZMod 2) =
        (if x₁ = x₂ then 0 else 1) + if (x₀ ^^ x₁ ^^ x₂ ^^ y) = true then 1 else 0) ∧
      (if y = x₂ then 0 else 1 : ZMod 2) =
        (if x₀ = x₁ then 0 else 1) + if (x₀ ^^ x₁ ^^ x₂ ^^ y) = true then 1 else 0 := by
  decide

/-- Pairs that form no triangle and have even degrees are at least four. -/
theorem four_le_card {K : Finset (Sym2 ℕ)} (hK : K.Nonempty)
    (h₀ : ∀ e ∈ K, ∀ a ∈ e, memberParity K a = 0) (h₁ : ∀ a b, s(a, b) ∈ K → a ≠ b)
    (h₂ : ∀ a b c, s(a, b) ∈ K → s(b, c) ∈ K → s(a, c) ∉ K) : 4 ≤ K.card := by
  have next {a b : ℕ} (h : s(a, b) ∈ K) : ∃ c, s(b, c) ∈ K ∧ c ≠ a := by
    by_contra! hc
    have e := h₀ _ h b (Sym2.mem_mk_right a b)
    rw [memberParity, Finset.sum_eq_single_of_mem _ h fun e he hne => if_neg fun hb => ?_] at e
    · rw [if_pos (Sym2.mem_mk_right a b)] at e
      exact absurd e (by decide)
    · obtain ⟨c, rfl⟩ := hb
      exact hne (by rw [hc c he, Sym2.eq_swap])
  obtain ⟨e, he⟩ := hK
  induction e with | _ a b
  obtain ⟨c, hc, hca⟩ := next he
  obtain ⟨d, hd, hdb⟩ := next hc
  obtain ⟨x, hx, hxc⟩ := next hd
  have hda : d ≠ a := by
    rintro rfl
    exact h₂ _ _ _ he hc (Sym2.eq_swap ▸ hd)
  have := h₁ _ _ he
  have := h₁ _ _ hc
  have := h₁ _ _ hd
  have := h₁ _ _ hx
  have hs : ({s(a, b), s(b, c), s(c, d), s(d, x)} : Finset (Sym2 ℕ)) ⊆ K := by
    simp [Finset.insert_subset_iff, he, hc, hd, hx]
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hs)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega

/-- The chord at `i` is one of the two chords at neighbouring places if it has an end there. -/
theorem IsMatching.ite_mem_pair {n : ℕ} {f N : ℕ → ℕ} (hm : IsMatching n f)
    (hN : ∀ i j, N i = N j ↔ j = i ∨ j = f i) {k : ℕ} (hn : k + 1 < n) (hk : f k ≠ k + 1) (i : ℕ) :
    (if N i ∈ s(N k, N (k + 1)) then 1 else 0 : ZMod 2) =
      (if i = k ∨ i = k + 1 then 1 else 0) + if f i = k ∨ f i = k + 1 then 1 else 0 := by
  have a₁ := hm.ne k (by omega)
  have a₂ := hm.ne (k + 1) hn
  have a₃ : f (k + 1) ≠ k := fun e => hk (by rw [← hm.invol (k + 1), e])
  simp only [Sym2.mem_iff, hN]
  by_cases c₁ : i = k
  · subst c₁
    simp [a₁, hk]
  by_cases c₂ : i = k + 1
  · subst c₂
    simp [a₂, a₃]
  simp [c₁, c₂, Ne.symm c₁, Ne.symm c₂, eq_comm (b := f i)]

/-- Crossing depends only on the two chords. -/
theorem IsMatching.crosses_of_eq {n : ℕ} {f N : ℕ → ℕ} (hm : IsMatching n f)
    (hN : ∀ i j, N i = N j ↔ j = i ∨ j = f i) {i j i' j' : ℕ} (hc : Crosses f i j)
    (e : s(N i, N j) = s(N i', N j')) : Crosses f i' j' := by
  have key {a b : ℕ} (hab : Crosses f a b) (ha : N a = N i') (hb : N b = N j') :
      Crosses f i' j' := by
    rcases (hN _ _).1 ha with rfl | rfl <;> rcases (hN _ _).1 hb with rfl | rfl <;>
      simpa [hm.crosses_apply_left, hm.crosses_apply_right] using hab
  rcases Sym2.eq_iff.1 e with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact key hc ha hb
  · exact key ((hm.crosses_comm (hm.lt_of_crosses hc).1 (hm.lt_of_crosses hc).2).1 hc) hb ha

/-- The boundary of the shaded regions of a grown web runs along chords and turns at crossings.
There are at least as many vertices as pairs `K` of chords that cross at such a turn, and the ends
of a chord tell the parity of its turns. -/
theorem Built.exists_turns {w : List Strand} {f : ℕ → ℕ} {l : Slices} (hb : Built w f l)
    {N : ℕ → ℕ} (hN : ∀ i j, N i = N j ↔ j = i ∨ j = f i) {h : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded Piece.touch l (fun _ => false) h n p) :
    ∃ K : Finset (Sym2 ℕ), K.card ≤ n ∧
      (∀ e ∈ K, ∃ i j, Crosses f i j ∧ e = s(N i, N j)) ∧
      (∀ i, memberParity K (N i) = strandParity h i + strandParity h (f i)) ∧
      (p → K = ∅ → ∃ j, h j = true) := by
  induction hb generalizing N h n p with
  | nil =>
    obtain ⟨rfl, rfl, e⟩ := shaded_nil_iff.1 hs
    exact ⟨∅, by simp, by simp, by simp [memberParity, strandParity], fun hp _ => e.1 hp⟩
  | @step w w₁ f f₁ k q l hg hp hb ih =>
    obtain ⟨m, n₁, n₂, p₁, p₂, hs₁, hs₂, rfl, hpp⟩ := shaded_append_iff.1 hs
    have hm := hg.matching
    cases hp with
    | @cup c hk hc =>
      have hn := hg.succ_lt hk
      have hk' : f (k + 1) = k := by rw [← hk, hm.invol]
      obtain ⟨K, i₂, i₃, i₄, i₅⟩ := ih (N := fun i => N (lift k i)) (fun i j => by
        rw [hN, (lift_strictMono k).injective.eq_iff, ← hm.lift_del hk,
          (lift_strictMono k).injective.eq_iff]) hs₁
      simp only [shaded_cons_iff, shaded_nil_iff, Piece.dom, Piece.cod, List.length_nil,
        List.length_cons] at hs₂
      obtain ⟨_, _, _, h₁, ⟨rfl, rfl, e₁⟩, rfl, e₂⟩ := hs₂
      have hl (i : ℕ) : h (lift k i) = m i ∧ h (lift k i + 1) = m (i + 1) := by
        unfold lift
        split_ifs with hi
        · exact ⟨h₁.1 _ hi.le, h₁.1 _ hi⟩
        · exact ⟨h₁.2 i (by omega), (congrArg h (by omega)).trans (h₁.2 (i + 1) (by omega))⟩
      have hb (i : ℕ) : strandParity h (lift k i) = strandParity m i := by
        simp only [strandParity, (hl i).1, (hl i).2]
      have hk₂ : strandParity h k + strandParity h (k + 1) = 0 := by
        have e : h (k + 1 + 1) = h k := (h₁.2 k le_rfl).trans (h₁.1 k le_rfl).symm
        simp only [strandParity, e]
        generalize h k = x, h (k + 1) = y
        revert x y
        decide
      have hK₀ (i : ℕ) (hi : i = k ∨ i = k + 1) : memberParity K (N i) = 0 :=
        Finset.sum_eq_zero fun e he => by
          obtain ⟨a, b, -, rfl⟩ := i₃ e he
          refine if_neg fun h => ?_
          have := lift_ne k a
          have := lift_ne k b
          rw [Sym2.mem_iff, hN, hN] at h
          rcases hi with rfl | rfl <;> omega
      have hm₁ : (∃ j, m j = true) → ∃ j, h j = true := fun ⟨j, hj⟩ => ⟨_, (hl j).1.trans hj⟩
      refine ⟨K, by omega, fun e he => ?_, fun i => ?_, fun hp hK => ?_⟩
      · obtain ⟨i, j, hij, rfl⟩ := i₃ e he
        exact ⟨_, _, (hm.crosses_del hk i j).1 hij, rfl⟩
      · by_cases h₂ : i = k
        · rw [hK₀ i (.inl h₂), h₂, hk, hk₂]
        by_cases h₃ : i = k + 1
        · rw [hK₀ i (.inr h₃), h₃, hk', add_comm, hk₂]
        rw [← lift_sink h₂ h₃, i₄, hb, ← hm.lift_del hk, hb]
      · rw [hpp, e₂, e₁] at hp
        rcases hp with hp | hp | hp
        exacts [hm₁ (i₅ hp hK), hm₁ hp, hp]
    | cross hc =>
      have hn := (hm.lt_of_crosses hc).2
      have hne : f k ≠ k + 1 := fun e => hc.ne.2 e.symm
      have hN' (i j : ℕ) : N (flip k i) = N (flip k j) ↔ j = i ∨ j = conjFlip k f i := by
        have hi := Function.LeftInverse.injective (flip_flip k)
        rw [hN, conjFlip, hi.eq_iff, eq_comm (a := j), ← hi.eq_iff (a := j), flip_flip]
      obtain ⟨K, i₂, i₃, i₄, i₅⟩ := ih hN' hs₁
      obtain ⟨h₁, t₁, t₂, hp₂⟩ := shaded_joinOp (m := 2) rfl hs₂
      have h₀ (j : ℕ) (hj : j ≠ k + 1) : h j = m j := by
        rcases le_or_gt j k with hl | hl
        · exact h₁.1 j hl
        · have e := h₁.2 (j - 2) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at e
      obtain ⟨b₁, b₂⟩ := strandParity_cross (m k) (m (k + 1)) (m (k + 2)) (h (k + 1))
      set t := (m k ^^ m (k + 1) ^^ m (k + 2) ^^ h (k + 1)) with ht
      have hb (j : ℕ) : strandParity h j = strandParity m (flip k j) +
          if (j = k ∨ j = k + 1) ∧ t = true then 1 else 0 := by
        by_cases e₁ : j = k
        · subst e₁
          simpa [strandParity, h₀ j (by omega)] using b₁
        by_cases e₂ : j = k + 1
        · subst e₂
          simpa [strandParity, h₀ (k + 1 + 1) (by omega)] using b₂
        simp [strandParity, flip_of_ne e₁ e₂, h₀ j e₂, h₀ (j + 1) (by omega), e₁, e₂]
      have hm' := hm.conjFlip hn
      have hnew : s(N k, N (k + 1)) ∉ K := fun he => by
        obtain ⟨i, j, hij, e⟩ := i₃ _ he
        refine (hm.crosses_conjFlip_self hne hn).1
          ((hm'.crosses_comm hn (by omega)).1 (hm'.crosses_of_eq hN' hij ?_)) hc
        simpa [flip_left, flip_right] using e.symm
      refine ⟨if t = true then insert s(N k, N (k + 1)) K else K, ?_, fun e he => ?_, fun i => ?_,
        fun hp hK => ?_⟩
      · split_ifs with h₂
        · have : 1 ≤ n₂ := by
            by_contra hn₂
            have s₀ : m k = false := Bool.eq_false_iff.2 fun e => hn₂ (t₁ 0 (by omega) e)
            have s₁ : m (k + 1) = false := Bool.eq_false_iff.2 fun e => hn₂ (t₁ 1 (by omega) e)
            have s₂ : m (k + 2) = false := Bool.eq_false_iff.2 fun e => hn₂ (t₁ 2 (by omega) e)
            have s₃ : h (k + 1) = false := Bool.eq_false_iff.2 fun e => hn₂ (t₂ 1 (by omega) e)
            simp [ht, s₀, s₁, s₂, s₃] at h₂
          exact (Finset.card_insert_le _ _).trans (by omega)
        · omega
      · have he' : e = s(N k, N (k + 1)) ∨ e ∈ K := by
          split_ifs at he
          · exact Finset.mem_insert.1 he
          · exact .inr he
        rcases he' with rfl | he'
        · exact ⟨k, k + 1, hc, rfl⟩
        · obtain ⟨i, j, hij, rfl⟩ := i₃ e he'
          exact ⟨_, _, hm.crosses_of_conjFlip hc hij, rfl⟩
      · have e := i₄ (flip k i)
        rw [flip_flip, conjFlip, flip_flip] at e
        rw [hb, hb]
        by_cases h₂ : t = true
        · rw [if_pos h₂, memberParity, Finset.sum_insert hnew, ← memberParity, e]
          simp only [h₂, and_true, hm.ite_mem_pair hN hn hne]
          ring
        · simp [h₂, e]
      · split_ifs at hK with h₂
        · simp at hK
        have hm₁ : (∃ j, m j = true) → ∃ j, h j = true := fun ⟨j, hj⟩ => by
          by_cases e : j = k + 1
          · subst e
            by_contra hno
            push Not at hno
            have s₀ := hno k
            have s₁ := hno (k + 1)
            have s₂ := hno (k + 2)
            rw [h₀ k (by omega)] at s₀
            rw [h₀ (k + 2) (by omega)] at s₂
            simp_all
          · exact ⟨j, (h₀ j e).trans hj⟩
        rw [hpp] at hp
        exact hp.elim (fun hp => hm₁ (i₅ hp hK)) fun hp => (hp₂ hp).elim hm₁ id

/-! ### Merged ends -/

/-- The merges under one more end. -/
theorem IsPair.cons {ls : List Letter} {q : ℕ} (h : IsPair ls q) (e : Letter) :
    IsPair (e :: ls) (q + e.word.length) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k + 1, hk, by simp [start, split, Nat.add_comm]⟩

/-- A shading that does not reach the merged ends is seen between the strands of some merges. -/
theorem exists_merged (ls : List Letter) {i : ℕ} {m : ℕ → Bool} {n : ℕ} {p : Prop}
    (hs : Shaded Piece.touch (shift i (mergeAll ls)) m (fun _ => false) n p) :
    ∃ M : Finset ℕ, M.card ≤ n ∧ (∀ q ∈ M, IsPair ls q) ∧
      (∀ j, m j = true ↔ ∃ q ∈ M, j = i + (q + 1)) ∧ (p → M.Nonempty) := by
  induction ls generalizing i m n p with
  | nil =>
    obtain ⟨e, -, hp⟩ := shaded_nil_iff.1 hs
    exact ⟨∅, by simp, by simp, by simp [← e], by simp [hp, ← e]⟩
  | cons e ls ih =>
    have one (he : e.word.length = 1) (hs : Shaded Piece.touch (shift (i + 1) (mergeAll ls)) m
        (fun _ => false) n p) : ∃ M : Finset ℕ, M.card ≤ n ∧ (∀ q ∈ M, IsPair (e :: ls) q) ∧
          (∀ j, m j = true ↔ ∃ q ∈ M, j = i + (q + 1)) ∧ (p → M.Nonempty) := by
      obtain ⟨M, i₁, i₂, i₃, i₄⟩ := ih hs
      refine ⟨M.image (· + 1), Finset.card_image_le.trans i₁, ?_, fun j => ?_, by simpa using i₄⟩
      · simpa [← he] using fun q hq => (i₂ q hq).cons e
      · simp [i₃, Nat.add_comm 1, Nat.add_assoc]
    cases e with
    | single => exact one rfl (by simpa [mergeAll, shift_shift] using hs)
    | bare => exact one rfl (by simpa [mergeAll, shift_shift] using hs)
    | pair =>
      simp only [mergeAll, shift_append, shift_shift, shift_joinOp, Nat.add_zero] at hs
      obtain ⟨m₁, n₁, n₂, p₁, p₂, hs₁, hs₂, rfl, hp⟩ := shaded_append_iff.1 hs
      obtain ⟨M, i₁, i₂, i₃, i₄⟩ := ih hs₂
      obtain ⟨hc, t₁, -, hp₁⟩ := shaded_joinOp (m := 1) rfl hs₁
      have key (j : ℕ) : m j = true ↔ (j = i + 1 ∧ m (i + 1) = true) ∨
          ∃ q ∈ M, j = i + (q + 2 + 1) := by
        rcases lt_trichotomy j (i + 1) with hj | rfl | hj
        · rw [← hc.1 j (by omega), i₃]
          exact ⟨fun ⟨q, _, e⟩ => by omega, by rintro (⟨e, -⟩ | ⟨q, -, e⟩) <;> omega⟩
        · exact ⟨fun h => .inl ⟨rfl, h⟩, by rintro (⟨-, h⟩ | ⟨q, -, e⟩); exacts [h, by omega]⟩
        · have e := hc.2 (j - 2) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at e
          rw [← e, i₃]
          constructor
          · exact fun ⟨q, hq, e⟩ => .inr ⟨q, hq, by omega⟩
          · rintro (⟨e, -⟩ | ⟨q, hq, e⟩)
            exacts [by omega, ⟨q, hq, by omega⟩]
      have hp' : p → m (i + 1) = true ∨ M.Nonempty := by
        rw [hp]
        rintro (hp | hp)
        · rcases hp₁ hp with ⟨j, hj⟩ | ⟨j, hj⟩
          · exact ((key j).1 hj).imp (·.2) fun ⟨q, hq, _⟩ => ⟨q, hq⟩
          · obtain ⟨q, hq, -⟩ := (i₃ j).1 hj
            exact .inr ⟨q, hq⟩
        · exact .inr (i₄ hp)
      have h₀ : ∀ q ∈ M, IsPair (Letter.pair :: ls) (q + 2) := fun q hq => (i₂ q hq).cons _
      by_cases h₁ : m (i + 1) = true
      · refine ⟨insert 0 (M.image (· + 2)), ?_, ?_, fun j => ?_, by simp⟩
        · have := t₁ 1 (by omega) h₁
          have := (M.image (· + 2)).card_insert_le 0
          have := M.card_image_le (f := (· + 2))
          omega
        · simpa using ⟨⟨0, rfl, rfl⟩, h₀⟩
        · simp [key, h₁]
      · refine ⟨M.image (· + 2), Finset.card_image_le.trans (by omega), by simpa using h₀,
          fun j => by simp [key, h₁], fun hp => by simpa [h₁] using hp' hp⟩

/-- A normal form without elliptic picture has at least four vertices at shaded regions which do not
reach the ends. -/
theorem Clean.four_le {ls : List Letter} {f : ℕ → ℕ} {l : Slices}
    (hc : Clean (IsPair ls) (split ls) f) (hb : Built (split ls) f l) {n : ℕ} {p : Prop}
    (hs : Shaded Piece.touch (l ++ mergeAll ls) (fun _ => false) (fun _ => false) n p) (hp : p) :
    4 ≤ n := by
  have hm := hc.good.matching
  obtain ⟨N, hN₀, hN⟩ : ∃ N : ℕ → ℕ, (∀ i, N i = i ∨ N i = f i) ∧
      ∀ i j, N i = N j ↔ j = i ∨ j = f i := by
    refine ⟨fun i => min i (f i), fun i => min_choice _ _, fun i j => ⟨fun e => ?_, ?_⟩⟩
    · have := hm.invol i
      have := hm.invol j
      have : f i = f j → i = j := fun e => hm.injective e
      have : f i = j → f j = i := fun e => e ▸ hm.invol i
      have : f j = i → f i = j := fun e => e ▸ hm.invol j
      beta_reduce at e
      omega
    · rintro (rfl | rfl)
      exacts [rfl, by simp [hm.invol, min_comm]]
  obtain ⟨m, n₁, n₂, p₁, p₂, hs₁, hs₂, rfl, hpp⟩ := shaded_append_iff.1 hs
  obtain ⟨K, k₁, k₂, k₃, k₄⟩ := hb.exists_turns hN hs₁
  obtain ⟨M, m₁, m₂, m₃, m₄⟩ := exists_merged ls (i := 0) (by simpa [shift] using hs₂)
  have hbd (j : ℕ) : strandParity m j = ∑ q ∈ M, if j = q ∨ j = q + 1 then 1 else 0 := by
    have h₀ (j : ℕ) : m j = true ↔ ∃ q ∈ M, j = q + 1 := by simp [m₃]
    by_cases h₁ : ∃ q ∈ M, j = q ∨ j = q + 1
    · obtain ⟨q, hq, hj⟩ := h₁
      have h₂ : ∀ q' ∈ M, j = q' ∨ j = q' + 1 → q' = q := fun q' hq' hj' => by
        have := (m₂ q hq).not_succ
        have := (m₂ q' hq').not_succ
        rcases hj with rfl | rfl <;> rcases hj' with rfl | e
        · rfl
        · exact absurd (e ▸ m₂ _ hq) ‹_›
        · exact absurd (m₂ _ hq') ‹_›
        · omega
      rw [Finset.sum_eq_single_of_mem q hq fun q' hq' hne => if_neg fun h => hne (h₂ q' hq' h),
        if_pos hj, strandParity, if_neg fun e => ?_]
      have h₃ : m j = true ∧ m (j + 1) = true := by
        rcases hj with rfl | rfl
        · have := (h₀ (j + 1)).2 ⟨j, hq, rfl⟩
          exact ⟨e.trans this, this⟩
        · have := (h₀ (q + 1)).2 ⟨q, hq, rfl⟩
          exact ⟨this, e.symm.trans this⟩
      obtain ⟨q₁, hq₁, e₁⟩ := (h₀ j).1 h₃.1
      obtain ⟨q₂, hq₂, e₂⟩ := (h₀ (j + 1)).1 h₃.2
      have := h₂ q₁ hq₁ (.inr e₁)
      have := h₂ q₂ hq₂ (.inl (by omega))
      omega
    · push Not at h₁
      have e₁ : m j = false := by
        rw [← Bool.not_eq_true, h₀]
        exact fun ⟨q, hq, e⟩ => (h₁ q hq).2 e
      have e₂ : m (j + 1) = false := by
        rw [← Bool.not_eq_true, h₀]
        exact fun ⟨q, hq, e⟩ => (h₁ q hq).1 (by omega)
      rw [Finset.sum_eq_zero fun q hq => if_neg (not_or.2 (h₁ q hq)), strandParity, e₁, e₂,
        if_pos rfl]
  have hlt (q : ℕ) (hq : IsPair ls q) : q + 1 < (split ls).length :=
    (hc.lt_of_joined (.inl ⟨hq, rfl⟩)).2
  have hinj : Set.InjOn (fun q => s(N q, N (q + 1))) M := fun q hq q' hq' e => by
    have h₁ := m₂ q hq
    have h₂ := m₂ q' hq'
    have h₃ := hc.twice (b := q + 1) (hc.short q h₁).symm (.inl ⟨h₁, rfl⟩)
    rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [hN] at e₁ e₂
    · rcases e₁ with e₁ | e₁
      · exact e₁.symm
      · rcases e₂ with e₂ | e₂
        · omega
        · exact (h₃ (.inl ⟨e₁ ▸ h₂, by rw [← e₁, ← e₂]⟩)).elim
    · rcases e₁ with e₁ | e₁
      · exact absurd (e₁ ▸ h₁) h₂.not_succ
      · rcases e₂ with e₂ | e₂
        · exact absurd (e₂ ▸ h₂) h₁.not_succ
        · exact (h₃ (.inr ⟨e₂ ▸ h₂, by rw [← e₁, ← e₂]⟩)).elim
  have hdisj : Disjoint K (M.image fun q => s(N q, N (q + 1))) := by
    refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨i, j, hij, rfl⟩ := k₂ e he
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 he'
    exact hc.uncrossed q (m₂ q hq) (hm.crosses_of_eq hN hij e.symm)
  have hdeg (i : ℕ) : memberParity (K ∪ M.image fun q => s(N q, N (q + 1))) (N i) = 0 := by
    rw [memberParity, Finset.sum_union hdisj, Finset.sum_image hinj, ← memberParity, k₃, hbd, hbd,
      Finset.sum_congr rfl fun q hq =>
        hm.ite_mem_pair hN (hlt q (m₂ q hq)) (hc.short q (m₂ q hq)) i,
      Finset.sum_add_distrib]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _
  -- Pairs of different chords which cross or share a merge.
  let T (a b : ℕ) : Prop := (b ≠ a ∧ b ≠ f a) ∧ (Crosses f a b ∨ SharePair (IsPair ls) f a b)
  have hT {a b : ℕ} : T a b → T b a ∧ T (f a) b := by
    rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have h₄ : a ≠ f b := fun e => h₂ (by rw [e, hm.invol])
    have h₅ : Crosses f a b → Crosses f b a := fun h =>
      (hm.crosses_comm (hm.lt_of_crosses h).1 (hm.lt_of_crosses h).2).1 h
    refine ⟨⟨⟨h₁.symm, h₄⟩, h₃.imp h₅ ?_⟩, ⟨⟨h₂, by rwa [hm.invol]⟩, ?_⟩⟩
    · rintro (j | j | j | j)
      exacts [.inl j.symm, .inr (.inr (.inl j.symm)), .inr (.inl j.symm), .inr (.inr (.inr j.symm))]
    · rw [hm.crosses_apply_left]
      refine h₃.imp_right ?_
      simp only [SharePair, hm.invol]
      rintro (j | j | j | j)
      exacts [.inr (.inr (.inl j)), .inr (.inr (.inr j)), .inl j, .inr (.inl j)]
  have hform : ∀ e ∈ K ∪ M.image fun q => s(N q, N (q + 1)), ∃ i j, T i j ∧ e = s(N i, N j) := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨i, j, hij, rfl⟩ := k₂ e he
      exact ⟨i, j, ⟨hij.ne, .inl hij⟩, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
      exact ⟨q, q + 1, ⟨⟨by omega, (hc.short q (m₂ q hq)).symm⟩, .inr (.inl (.inl ⟨m₂ q hq, rfl⟩))⟩,
        rfl⟩
  have hedge (a b : ℕ) (he : s(a, b) ∈ K ∪ M.image fun q => s(N q, N (q + 1))) : T a b := by
    obtain ⟨i, j, hij, e⟩ := hform _ he
    have h₁ : T (N i) j := by rcases hN₀ i with h | h <;> rw [h]; exacts [hij, (hT hij).2]
    have h₂ : T (N j) (N i) := by
      rcases hN₀ j with h | h <;> rw [h]
      exacts [(hT h₁).1, (hT (hT h₁).1).2]
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hT h₂).1, h₂]
  refine (four_le_card (K := K ∪ M.image fun q => s(N q, N (q + 1))) ?_ (fun e he a ha => ?_)
    (fun a b h => (hedge a b h).1.1.symm) fun a b c h₁ h₂ h₃ => ?_).trans
      ((Finset.card_union_le _ _).trans (add_le_add k₁ (Finset.card_image_le.trans m₁)))
  · rw [Finset.union_nonempty, Finset.image_nonempty]
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    rcases hpp.1 hp with hp | hp
    · simpa [m₃] using k₄ hp rfl
    · simpa using m₄ hp
  · obtain ⟨i, j, -, rfl⟩ := hform e he
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> exact hdeg _
  · have h₁ := hedge _ _ h₁
    have h₂ := hedge _ _ h₂
    have h₃ := hedge _ _ h₃
    exact hc.no_triangle h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2

/-- **Non-elliptic B2 webs and their faces.** A web with tetravalent vertices allowed is
non-elliptic exactly when it has no internal double edge and each internal face of its drawing has
at least four sides, that is, vertices on its boundary. The internal faces are the components of the
half plane without the drawing that do not touch the real line. -/
theorem isNonElliptic_iff_four_vertices {s : List extendedSignature.Colour}
    (d : extendedSignature.Web [] s) : IsNonElliptic (Quot.mk _ d) ↔
      ¬ Contains d (⟨doubleEdgeLayers, doubleEdgeLayers_isWeb⟩ :
        extendedSignature.Web [] [single, single, single, single]) ∧
      ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
        Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
          4 ≤ (nodes d.1 ∩
            closure (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p)).encard := by
  refine Iff.trans ⟨fun h => ⟨(h d rfl).1, fun n p hs hp => ?_⟩, fun ⟨h₁, h₂⟩ d' hd => ?_⟩
    (and_congr_right' (forall_shaded_iff d 4))
  · rcases normal_of_run (runs_slicesOf (S := extendedSignature) d.2) with
      hR | ⟨ls, f, l, -, hb, hi⟩
    · exact absurd h (IsRed.not_nonElliptic hR)
    · exact (hb.clean fun hR => IsRed.not_nonElliptic (hR.of_iso hi) h).four_le hb
        (hi.shaded_iff.1 hs) hp
  · have hi : Isotopic d d' := .symm _ _ (Quot.eqvGen_exact hd)
    have tr {s' t' : List extendedSignature.Colour} {w : extendedSignature.Web s' t'} :
        Contains d' w → Contains d w := fun ⟨l, r, below, above, z, h₃, h₄, e, hz⟩ =>
      ⟨l, r, below, above, z, h₃, h₄, e, .trans _ _ _ hi hz⟩
    have no {s' t' : List extendedSignature.Colour} {w : extendedSignature.Web s' t'} :
        (∃ n < 4, Shaded Piece.touch (slicesOf w.1) (fun _ => false) (fun _ => false) n True) →
          ¬ Contains d' w := fun ⟨n, hn, hs⟩ hc =>
      absurd (h₂ n _ (hs.of_contains (tr hc)) trivial) (by omega)
    refine ⟨fun h => h₁ (tr h), fun l => no (exists_shaded_of_shadedGaps [[], [1]] ?_),
      fun a => no (exists_shaded_of_shadedGaps [[], [1]] ?_),
      fun a b => no (exists_shaded_of_shadedGaps [[], [(cornerOuter a).length + 1],
        [(cornerOuter a).length + 1, (cornerOuter a).length + 3], [(cornerOuter a).length + 1]] ?_),
      fun a b c => no (exists_shaded_of_shadedGaps [[], [(cornerOuter a).length + 1],
        [(cornerOuter a).length + 1, (cornerOuter a).length + 3], [(cornerOuter a).length + 1],
        [(cornerOuter a).length + 1, (cornerOuter a).length + (cornerOuter b).length + 3],
        [(cornerOuter a).length + (cornerOuter b).length + 1]] ?_)⟩
    · revert l
      decide
    · revert a
      decide
    · revert a b
      decide
    · revert a b c
      decide

end Skein.B2
