/-
The boundary walk of a one-vertex ribbon graph with invertible intersection matrix.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.Intersection

/-!
# The face walk of a pattern

The ends of finitely many loops at one marked vertex are given by an injective map `κ` into a
linear order. The walk leaves by the first end, and after arriving by an end it leaves by the
next one. If the intersection matrix is invertible the walk stops at the last end and passes
every end: the ends that it would miss would give a vector in the kernel.

## Main definitions

* `IsFaceWalk`: the departures of the walk.

## Main results

* `exists_isFaceWalk`: the walk exists and departs once by every end.
-/

namespace StableMappingClass.FreeModel

variable {ι α : Type*} [LinearOrder α]

/-- The reverse of an end. -/
abbrev flipEnd (d : ι × Bool) : ι × Bool := (d.1, !d.2)

/-- Reversing twice does nothing. -/
theorem flipEnd_flipEnd (d : ι × Bool) : flipEnd (flipEnd d) = d :=
  Prod.ext rfl (Bool.not_not d.2)

/-- Reversal is injective. -/
theorem flipEnd_injective : Function.Injective (flipEnd (ι := ι)) :=
  Function.LeftInverse.injective flipEnd_flipEnd

/-- The end `e` comes next after the reverse of `d`. -/
def Follows (κ : ι × Bool → α) (d e : ι × Bool) : Prop :=
  κ (flipEnd d) < κ e ∧ ∀ f, κ (flipEnd d) < κ f → κ e ≤ κ f

/-- A walk has at most one previous departure. -/
theorem Follows.left_unique {κ : ι × Bool → α} (hκ : Function.Injective κ) {d d' e : ι × Bool}
    (h : Follows κ d e) (h' : Follows κ d' e) : d = d' := by
  have : κ (flipEnd d) = κ (flipEnd d') := by
    rcases lt_trichotomy (κ (flipEnd d)) (κ (flipEnd d')) with k | k | k
    · exact absurd (h.2 _ k) (not_le.2 h'.1)
    · exact k
    · exact absurd (h'.2 _ k) (not_le.2 h.1)
  exact flipEnd_injective (hκ this)

/-- The number of the two ends of the `i`-th loop strictly before an end, the arriving one
counted negatively. -/
def loCount (κ : ι × Bool → α) (i : ι) (p : ι × Bool) : ℤ :=
  (if κ (i, true) < κ p then 1 else 0) - if κ (i, false) < κ p then 1 else 0

/-- The number of the two ends of the `i`-th loop up to an end, the arriving one counted
negatively. -/
def hiCount (κ : ι × Bool → α) (i : ι) (p : ι × Bool) : ℤ :=
  (if κ (i, true) ≤ κ p then 1 else 0) - if κ (i, false) ≤ κ p then 1 else 0

/-- The counts agree at the two sides of a corner. -/
theorem Follows.loCount_eq {κ : ι × Bool → α} {d e : ι × Bool} (h : Follows κ d e) (i : ι) :
    loCount κ i e = hiCount κ i (flipEnd d) := by
  have he : ∀ p, κ p < κ e ↔ κ p ≤ κ (flipEnd d) := fun p =>
    ⟨fun hp => not_lt.1 fun hl => absurd hp (not_lt.2 (h.2 p hl)), fun hp => hp.trans_lt h.1⟩
  simp only [loCount, hiCount, he]

/-- Along one loop the counts change by the intersection number. -/
theorem hiCount_sub_loCount {κ : ι × Bool → α} (hκ : Function.Injective κ) (i : ι)
    (d : ι × Bool) :
    hiCount κ i (flipEnd d) - loCount κ i d = if d.2 then gram κ i d.1 else -gram κ i d.1 := by
  obtain ⟨j, b⟩ := d
  have e : ∀ {d e : ι × Bool}, κ d = κ e ↔ d = e := hκ.eq_iff
  have e₁ : κ (i, true) ≠ κ (j, false) := by simp [e]
  have e₂ : κ (i, false) ≠ κ (j, true) := by simp [e]
  have e₃ : κ (i, true) = κ (j, true) ↔ κ (i, false) = κ (j, false) := by simp [e]
  cases b <;>
  · simp only [hiCount, loCount, gram, flipEnd, Bool.not_true, Bool.not_false, if_true,
      Bool.false_eq_true, if_false]
    generalize κ (i, true) = a, κ (i, false) = b, κ (j, true) = c, κ (j, false) = d at e₁ e₂ e₃ ⊢
    grind

/-- The walk with departures `D 0, …, D (m - 1)` goes from the first end to the last, each end
followed by the next. -/
structure IsFaceWalk (κ : ι × Bool → α) (m : ℕ) (D : ℕ → ι × Bool) : Prop where
  /-- The walk is not empty. -/
  pos : 0 < m
  /-- It starts at the first end. -/
  first : ∀ f, κ (D 0) ≤ κ f
  /-- Each departure follows the previous one. -/
  step : ∀ j, j + 1 < m → Follows κ (D j) (D (j + 1))
  /-- It stops at the last end. -/
  last : ∀ f, κ f ≤ κ (flipEnd (D (m - 1)))

namespace IsFaceWalk

variable {κ : ι × Bool → α} {m : ℕ} {D : ℕ → ι × Bool}

/-- Walks depend only on the order of the ends. -/
theorem congr {β : Type*} [LinearOrder β] {κ' : ι × Bool → β} (hw : IsFaceWalk κ m D)
    (h : ∀ d e, κ d < κ e ↔ κ' d < κ' e) : IsFaceWalk κ' m D := by
  have hle : ∀ d e, κ d ≤ κ e ↔ κ' d ≤ κ' e := fun d e => by rw [← not_lt, ← not_lt, h]
  exact ⟨hw.pos, fun f => (hle _ _).1 (hw.first f),
    fun j hj =>
      ⟨(h _ _).1 (hw.step j hj).1, fun f hf => (hle _ _).1 ((hw.step j hj).2 f ((h _ _).2 hf))⟩,
    fun f => (hle _ _).1 (hw.last f)⟩

end IsFaceWalk

variable [Fintype ι]

/-- With an invertible intersection matrix the walk exists and departs once by every end. -/
theorem exists_isFaceWalk [DecidableEq ι] [Nonempty ι] {κ : ι × Bool → α}
    (hκ : Function.Injective κ)
    (hdet : (Matrix.of fun i j => (gram κ i j : ℚ)).det ≠ 0) :
    ∃ m D, IsFaceWalk κ m D ∧ (∀ f, ∃ j < m, D j = f) ∧
      ∀ i j, i < m → j < m → D i = D j → i = j := by
  classical
  obtain ⟨f₀, hf₀⟩ := Finite.exists_min κ
  have hex : ∀ d, ∃ e, (∃ f, κ (flipEnd d) < κ f) → Follows κ d e := fun d => by
    by_cases h : ∃ f, κ (flipEnd d) < κ f
    · obtain ⟨⟨e, he⟩, hmin⟩ := @Finite.exists_min {f // κ (flipEnd d) < κ f} α _
        (nonempty_subtype.2 h) _ (fun f => κ f.1)
      exact ⟨e, fun _ => ⟨he, fun f hf => hmin ⟨f, hf⟩⟩⟩
    · exact ⟨d, fun h' => absurd h' h⟩
  choose next hnext using hex
  let D : ℕ → ι × Bool := fun n => next^[n] f₀
  have hD : ∀ n, D (n + 1) = next (D n) := fun n => Function.iterate_succ_apply' next n f₀
  -- a departure at which the walk still continues has not occurred before
  have hne : ∀ i j, (∀ l < j, ∃ f, κ (flipEnd (D l)) < κ f) → i < j → D i ≠ D j := by
    intro i
    induction i with
    | zero =>
      intro j hj hij h
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hij)
      have := (hnext _ (hj l (Nat.lt_succ_self l))).1
      rw [← hD, ← h] at this
      exact absurd (hf₀ _) (not_le.2 this)
    | succ i ih =>
      intro j hj hij h
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hij))
      refine ih l (fun a ha => hj a (Nat.lt_succ_of_lt ha)) (Nat.lt_of_succ_lt_succ hij) ?_
      have h₁ := hnext _ (hj i (by omega))
      have h₂ := hnext _ (hj l (Nat.lt_succ_self l))
      rw [← hD] at h₁ h₂
      rw [← h] at h₂
      exact h₁.left_unique hκ h₂
  have hstop : ∃ n, ∀ f, κ f ≤ κ (flipEnd (D n)) := by
    by_contra hc
    push Not at hc
    refine not_injective_infinite_finite D fun i j h => ?_
    rcases lt_trichotomy i j with k | k | k
    exacts [absurd h (hne i j (fun l _ => hc l) k), k, absurd h.symm (hne j i (fun l _ => hc l) k)]
  let n := Nat.find hstop
  have hgo : ∀ l < n, ∃ f, κ (flipEnd (D l)) < κ f := fun l hl => by
    have h := Nat.find_min hstop hl
    rw [not_forall] at h
    exact h.imp fun f => not_le.1
  have hw : IsFaceWalk κ (n + 1) D :=
    ⟨Nat.succ_pos n, hf₀, fun j hj => by rw [hD]; exact hnext _ (hgo j (by omega)),
      Nat.find_spec hstop⟩
  have hinj : ∀ i j, i < n + 1 → j < n + 1 → D i = D j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with k | k | k
    exacts [absurd h (hne i j (fun l hl => hgo l (by omega)) k), k,
      absurd h.symm (hne j i (fun l hl => hgo l (by omega)) k)]
  -- the ends that are not departures
  let C : Finset (ι × Bool) := Finset.univ \ (Finset.range (n + 1)).image D
  have hmem : ∀ d, d ∈ C ↔ ∀ j < n + 1, D j ≠ d := fun d => by simp [C]
  have hC : ∀ d ∈ C, Follows κ d (next d) ∧ next d ∈ C := fun d hd => by
    have hcont : ∃ f, κ (flipEnd d) < κ f := by
      by_contra hc
      push Not at hc
      have : flipEnd d = flipEnd (D n) := hκ (le_antisymm (Nat.find_spec hstop _) (hc _))
      exact (hmem d).1 hd n (Nat.lt_succ_self n) (flipEnd_injective this).symm
    have hfd := hnext d hcont
    refine ⟨hfd, (hmem _).2 fun j hj h => ?_⟩
    rcases j with _ | j
    · have := hfd.1
      rw [← h] at this
      exact absurd (hf₀ _) (not_le.2 this)
    · have h' := hnext _ (hgo j (by omega))
      rw [← hD, h] at h'
      exact (hmem d).1 hd j (by omega) (h'.left_unique hκ hfd)
  have hbij : C.image next = C := by
    refine Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
      exact (hC d hd).2
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb h
      exact (h ▸ (hC a ha).1).left_unique hκ (hC b hb).1
  have hlohi : ∀ i, ∀ d ∈ C, loCount κ i (next d) = hiCount κ i (flipEnd d) :=
    fun i d hd => (hC d hd).1.loCount_eq i
  let w : ι → ℚ := fun j => (if (j, true) ∈ C then 1 else 0) - if (j, false) ∈ C then 1 else 0
  have hw0 : w = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun i => ?_)
    have h0 : ∑ d ∈ C, (if d.2 then gram κ i d.1 else -gram κ i d.1) = 0 := by
      simp only [← hiCount_sub_loCount hκ, Finset.sum_sub_distrib]
      rw [← Finset.sum_congr rfl (hlohi i), sub_eq_zero]
      conv_rhs => rw [← hbij]
      rw [Finset.sum_image]
      intro a ha b hb h
      exact (h ▸ (hC a ha).1).left_unique hκ (hC b hb).1
    have h1 : ∑ d : ι × Bool, (if d ∈ C then
        (if d.2 then (gram κ i d.1 : ℚ) else -(gram κ i d.1 : ℚ)) else 0) = 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      have := congrArg (fun z : ℤ => (z : ℚ)) h0
      push_cast at this
      convert this using 2
    rw [Fintype.sum_prod_type] at h1
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, w]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hflip : ∀ d ∈ C, flipEnd d ∈ C := by
    rintro ⟨j, b⟩ hd
    have := congrFun hw0 j
    by_contra hc
    cases b <;> simp only [flipEnd, Bool.not_true, Bool.not_false] at hc <;>
      simp [w, hd, hc] at this
  have hempty : C = ∅ := by
    by_contra hc
    obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image C κ (Finset.nonempty_iff_ne_empty.2 hc)
    obtain ⟨h, h'⟩ := hC _ (hflip d hd)
    have := h.1
    rw [flipEnd_flipEnd] at this
    exact absurd (hmax _ h') (not_le.2 this)
  refine ⟨n + 1, D, hw, fun f => ?_, hinj⟩
  by_contra hc
  push Not at hc
  have : f ∈ C := (hmem f).2 hc
  simp [hempty] at this

end StableMappingClass.FreeModel
