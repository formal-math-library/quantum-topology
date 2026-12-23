/-
Pictures with closed strings.
-/
import Canon.Lemmas.Planar.Slices.Marks
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Pictures with closed strings

Two pictures, with or without closed strings, are isotopic when the colourings of one are carried to
those of the other, strand by strand.

## Main results

* `PlanarSlices.tight_mark`: a marked list of slices is tight.
* `PlanarSlices.IsLabelling.isStrandColouring_clockwise`: a closed string, read clockwise, has one
  colour.
* `PlanarSlices.isoIn_mark_of_carries`: lists of slices whose colourings correspond are isotopic,
  with turned discs and with marks on their closed strings.
* `PlanarSlices.Carries.exists_lowest_eq`: corresponding closed strings have the same colours.
-/

open ShadedPlanar Finset

noncomputable section

namespace PlanarSlices

/-! ### Parities of strands

Colour the strands of a list of slices by `0` and `1` modulo `2`. The sum of the colours of all
strands in a row changes only at the discs, by the sum of the colours of the marked points. So
every closed string meets a disc with two points, with one colour at both of them, and a marked list
of slices has no closed string. -/

section Parity

variable {ι L : Type} {K K' K'' : Type*} {ν : ι → ℕ} {w : List (Slice ι)} {o : L}
  {U : ℕ → ℕ → L} {b j k p t : ℕ}

/-! #### Places -/

/-- The first slices of a list which starts without strands lead to some number of strands. -/
theorem exists_runs_take (hw : Runs ν 0 w b) (j : ℕ) : ∃ a, Runs ν 0 (w.take j) a := by
  rw [← List.take_append_drop j w] at hw
  obtain ⟨a, ha, -⟩ := hw.of_append
  exact ⟨a, ha⟩

/-- A colouring of the strands of a list is one of the strands of its first slices. -/
theorem IsStrandColouring.take {d : ι → ℕ → K} {F : ℕ → ℕ → K} (h : IsStrandColouring ν w d F)
    (j : ℕ) : IsStrandColouring ν (w.take j) d F := by
  intro k hk
  rw [List.getElem_take]
  exact h k (hk.trans_le (List.length_take_le' j w))

/-- Beyond the last strand the colours come from the lowest row. -/
theorem exists_eq_zero_of_not_isPlace (hw : Runs ν 0 w b) (hj : j ≤ w.length)
    (h : ¬IsPlace ν w (j, t)) : ∃ s, ∀ (d : ι → ℕ → K) (F : ℕ → ℕ → K), IsStrandColouring ν w d F →
      F j t = F 0 s := by
  obtain ⟨a, ha⟩ := exists_runs_take hw j
  have h₁ : a ≤ t := not_lt.1 fun h' => h ⟨hj, a, ha, h'⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  refine ⟨s, fun d F hF => ?_⟩
  have h₂ := (hF.take j).right ha s
  rwa [List.length_take, min_eq_left hj] at h₂

/-- The strands on the left of a slice. -/
theorem isPlace_of_lt_pos (hw : Runs ν 0 w b) (hk : k < w.length) (ht : t < w[k].pos) :
    IsPlace ν w (k, t) := by
  obtain ⟨a, ha⟩ := exists_runs_take hw (k + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hk] at ha
  obtain ⟨a', h₁, h₂, -⟩ := ha.of_append
  exact ⟨hk.le, a', h₁, ht.trans_le ((Nat.le_add_right _ _).trans h₂)⟩

/-- The strands at a minimum. -/
theorem isPlace_of_min (hw : Runs ν 0 w b) (hk : k < w.length) (hp : w[k] = Slice.min p) :
    IsPlace ν w (k + 1, p) := by
  obtain ⟨a, ha⟩ := exists_runs_take hw (k + 1)
  refine ⟨hk, a, ha, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, hp] at ha
  obtain ⟨a', -, h₁, h₂⟩ := ha.of_append
  change p + 0 ≤ a' at h₁
  change a' - 0 + 2 = a at h₂
  change p < a
  omega

/-- The rows of two lists of slices, one above the other. -/
theorem exists_rows_append {ε : ℕ} {d : ι → ℕ → K} {u v : List (Slice ι)} {c c₁ c' : ℕ → K}
    (h₁ : Col ε ν d u c c₁) (h₂ : Col ε ν d v c₁ c') : ∃ F : ℕ → ℕ → K, F 0 = c ∧ F u.length = c₁ ∧
      F (u ++ v).length = c' ∧
      ∀ k, (hk : k < (u ++ v).length) → SliceCol ε ν d (u ++ v)[k] (F k) (F (k + 1)) := by
  induction u generalizing c with
  | nil =>
    obtain rfl : c = c₁ := h₁
    obtain ⟨F, h₃, h₄, h₅⟩ := col_iff_exists.1 h₂
    exact ⟨F, h₃, h₃, h₄, h₅⟩
  | cons g u ih =>
    obtain ⟨c₂, h₃, h₄⟩ := h₁
    obtain ⟨F, rfl, h₅, h₆, h₇⟩ := ih h₄
    refine ⟨fun | 0 => c | k + 1 => F k, rfl, h₅, h₆, fun k hk => ?_⟩
    cases k with
    | zero => exact h₃
    | succ k => exact h₇ k (by simpa using hk)

/-- A marked list of slices has no closed string. -/
theorem tight_mark (hU : IsLabelling ν w o U) (hw : Runs ν 0 w b) :
    Tight (markValency ν) (mark o U w) := by
  intro u v huv c h₁ h₂ t ht
  obtain ⟨F, h₃, h₄, h₅, h₆⟩ := exists_rows_append h₁ h₂
  rw [← huv] at h₅
  have h₇ : IsStrandColouring (markValency ν) (mark o U w) (fun _ _ => False) F := by
    intro k hk
    have h₈ := h₆ k (huv ▸ hk)
    simp only [← huv] at h₈
    exact strandRule_iff.2 h₈
  obtain ⟨h₈, h₉⟩ := isStrandColouring_mark.1 ⟨h₇, fun _ _ _ _ _ => rfl⟩
  rw [length_mark] at h₅
  have hF : IsClosedColouring ν w F := ⟨h₈, fun t => by rw [h₅]; exact not_false⟩
  have hj : u.length ≤ w.length := by
    have := congrArg List.length huv
    rw [length_mark, List.length_append] at this
    omega
  rw [← h₄] at ht
  have hplace : IsPlace ν w (u.length, t) := by
    by_contra h
    obtain ⟨s, hs⟩ := exists_eq_zero_of_not_isPlace (K := Prop) hw hj h
    rw [hs _ F h₈, h₃] at ht
    exact ht
  have hne : U u.length t ≠ o := fun h => hU.not_of_eq F hF _ hplace h ht
  obtain ⟨k, hk, p, hp, hlow, h⟩ := hU.exists_isLowest hw hne hj rfl
  have h' := (hU.iff_of_eq F hF _ _ hplace (isPlace_of_min hw hk hp) h.symm).1 ht
  exact (h₉ k hk p hp hlow).1.mpr h'

/-! #### Sums -/

/-- Two colourings of the strands, combined strand by strand, are a colouring. -/
theorem IsStrandColouring.map₂ (f : K → K' → K'') {d : ι → ℕ → K} {d' : ι → ℕ → K'}
    {F : ℕ → ℕ → K} {F' : ℕ → ℕ → K'} (h : IsStrandColouring ν w d F)
    (h' : IsStrandColouring ν w d' F') :
    IsStrandColouring ν w (fun i m => f (d i m) (d' i m)) fun k t => f (F k t) (F' k t) := by
  intro k hk
  obtain ⟨h₁, h₂, h₃⟩ := h k hk
  obtain ⟨h₁', h₂', h₃'⟩ := h' k hk
  refine ⟨fun t ht => congrArg₂ f (h₁ t ht) (h₁' t ht),
    fun t ht => congrArg₂ f (h₂ t ht) (h₂' t ht), ?_⟩
  generalize w[k] = g at *
  cases g with
  | min p => exact congrArg₂ f h₃ h₃'
  | max p => exact congrArg₂ f h₃ h₃'
  | disc p i => exact fun m hm => congrArg₂ f (h₃ m hm) (h₃' m hm)

/-- The sum of the colours of the marked points of the disc of a slice. -/
def discSum (ν : ι → ℕ) (e : ι → ℕ → ZMod 2) : Slice ι → ZMod 2
  | .disc _ i => ∑ m ∈ range (ν i), e i m
  | _ => 0

/-- The sum of the colours of the first strands of a row changes by the sum at the disc. -/
theorem StrandRule.sum_eq {e : ι → ℕ → ZMod 2} {g : Slice ι} {c c' : ℕ → ZMod 2}
    (h : StrandRule ν e g c c') (u : ℕ) : ∑ s ∈ range (g.pos + g.legs ν + u), c' s =
      ∑ s ∈ range (g.pos + g.inp + u), c s + discSum ν e g := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₄ : ∑ s ∈ range u, c' (g.pos + g.legs ν + s) = ∑ s ∈ range u, c (g.pos + g.inp + s) :=
    sum_congr rfl fun s _ => by
      rw [Nat.add_right_comm, h₂ _ (Nat.le_add_right _ _), Nat.add_right_comm]
  have h₅ : ∑ s ∈ range g.pos, c' s = ∑ s ∈ range g.pos, c s :=
    sum_congr rfl fun s hs => h₁ s (mem_range.1 hs)
  have h₆ : ∑ s ∈ range (g.legs ν), c' (g.pos + s) =
      ∑ s ∈ range g.inp, c (g.pos + s) + discSum ν e g := by
    cases g with
    | min p =>
      have h₃ : c' p = c' (p + 1) := h₃
      change ∑ s ∈ range 2, c' (p + s) = 0 + 0
      rw [sum_range_succ, sum_range_one, Nat.add_zero, ← h₃, CharTwo.add_self_eq_zero, add_zero]
    | max p =>
      have h₃ : c p = c (p + 1) := h₃
      change 0 = ∑ s ∈ range 2, c (p + s) + 0
      rw [sum_range_succ, sum_range_one, Nat.add_zero, ← h₃, CharTwo.add_self_eq_zero, add_zero]
    | disc p i =>
      change _ = 0 + _
      rw [zero_add]
      exact sum_congr rfl fun m hm => (h₃ m (mem_range.1 hm)).symm
  rw [sum_range_add, sum_range_add, sum_range_add, sum_range_add, h₄, h₅, h₆]
  ring

/-- When the colours vanish below and above, and at all discs but one, they have sum zero at this
disc. -/
theorem discSum_eq_zero {e : ι → ℕ → ZMod 2} {F : ℕ → ℕ → ZMod 2} (hw : Runs ν 0 w b)
    (hF : IsStrandColouring ν w e F) (h₀ : ∀ t, F 0 t = 0) (h₁ : ∀ t, F w.length t = 0)
    (hk : k < w.length) (h : ∀ j, (hj : j < w.length) → j ≠ k → discSum ν e w[j] = 0) :
    discSum ν e w[k] = 0 := by
  choose a ha using exists_runs_take hw
  have hstep : ∀ j, (hj : j < w.length) → ∑ s ∈ range (a (j + 1)), F (j + 1) s =
      ∑ s ∈ range (a j), F j s + discSum ν e w[j] := by
    intro j hj
    have h₂ := ha (j + 1)
    rw [List.take_add_one, List.getElem?_eq_getElem hj] at h₂
    obtain ⟨a', h₃, h₄, h₅⟩ := h₂.of_append
    obtain rfl := h₃.eq (ha j)
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h₄
    change a j - w[j].inp + w[j].legs ν = a (j + 1) at h₅
    rw [show a (j + 1) = w[j].pos + w[j].legs ν + u by omega, hu]
    exact (hF j hj).sum_eq u
  have hlow : ∀ j ≤ k, ∑ s ∈ range (a j), F j s = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => sum_eq_zero fun s _ => h₀ s
    | succ j ih =>
      intro hj
      rw [hstep j (by omega), ih (by omega), h j _ (by omega), add_zero]
  have hhigh : ∀ j, k < j → j ≤ w.length → ∑ s ∈ range (a j), F j s = discSum ν e w[k] := by
    intro j
    induction j with
    | zero => exact fun hj => absurd hj (Nat.not_lt_zero k)
    | succ j ih =>
      intro hj hj'
      rw [hstep j hj']
      rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | h₂
      · rw [hlow k le_rfl, zero_add]
      · rw [ih h₂ (by omega), h j _ h₂.ne', add_zero]
  rw [← hhigh _ hk le_rfl]
  exact sum_eq_zero fun s _ => h₁ s

/-- The labels colour the strands of the marked list. -/
theorem IsLabelling.isStrandColouring_mark (hU : IsLabelling ν w o U) :
    IsStrandColouring (markValency ν) (mark o U w) (Sum.elim (fun _ _ => o) fun a _ => a) U :=
  (PlanarSlices.isStrandColouring_mark.2 ⟨hU.isStrandColouring, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩).1

/-- The two points of a mark have one colour. -/
theorem mark_eq (hU : IsLabelling ν w o U) (hw : Runs ν 0 w b) {D : ι ⊕ L → ℕ → Prop}
    {F : ℕ → ℕ → Prop} (hF : IsStrandColouring (markValency ν) (mark o U w) D F) (hk : k < w.length)
    (hp : w[k] = Slice.min p) (h : IsLowest o U k p) :
    D (.inr (U (k + 1) p)) 0 = D (.inr (U (k + 1) p)) 1 := by
  classical
  set a := U (k + 1) p with ha
  have h₁ := hF.map₂ (fun P b => if P ∧ b = a then (1 : ZMod 2) else 0) hU.isStrandColouring_mark
  have hk' : k < (mark o U w).length := by rwa [length_mark]
  have h₂ := discSum_eq_zero (runs_mark hw) h₁ (fun t => if_neg fun h' => h.1 ?_)
    (fun t => if_neg fun h' => h.1 ?_) hk' fun j hj hjk => ?_
  · rw [getElem_mark, hp, markSlice_min_pos h, ← ha] at h₂
    change ∑ m ∈ range 2, (if D (.inr a) m ∧ a = a then (1 : ZMod 2) else 0) = 0 at h₂
    rw [sum_range_succ, sum_range_one] at h₂
    by_cases h₄ : D (.inr a) 0 <;> by_cases h₅ : D (.inr a) 1 <;> simp [h₄, h₅] at h₂ ⊢
  · rw [← ha, ← h'.2, hU.zero hw]
  · rw [← ha, ← h'.2, length_mark, hU.top]
  · rw [length_mark] at hj
    rw [getElem_mark]
    generalize hg : w[j] = g
    cases g with
    | min q =>
      by_cases h' : IsLowest o U j q
      · rw [markSlice_min_pos h']
        have hne : U (j + 1) q ≠ a := by
          intro h₃
          rcases lt_or_gt_of_ne hjk with h₄ | h₄
          · exact h.2 (j + 1) h₄ q h₃
          · exact h'.2 (k + 1) h₄ p (ha.symm.trans h₃.symm)
        exact sum_eq_zero fun m _ => if_neg fun h₃ => hne h₃.2
      · rw [markSlice_min_neg h']
        rfl
    | max q => rfl
    | disc q i => exact sum_eq_zero fun m _ => if_neg fun h₃ => h.1 h₃.2.symm

end Parity

/-! ### Colourings of marked lists of slices

Two lists of slices correspond, strand by strand, such that colourings are carried along. Mark their
closed strings with the same names. Then the marked lists have the same colourings. For the strands
this is so as a colouring is constant on closed strings. For the gaps, the two sides of a closed
string are told apart by the number of strands of this string on the left, modulo `2`, which is a
colouring of the gaps. -/

section MarkedColours

variable {ι L : Type} {K K' K'' : Type*} {ν ρ ρ' : ι → ℕ} {w w' : List (Slice ι)} {o : L}
  {U U' : ℕ → ℕ → L} {R : Bool → ℕ × ℕ → ℕ × ℕ → Prop} {b k p : ℕ}

/-- Two colourings of the gaps, combined gap by gap, are a colouring. -/
theorem IsGapColouring.map₂ (f : K → K' → K'') {d : ι → ℕ → K} {d' : ι → ℕ → K'} {G : ℕ → ℕ → K}
    {G' : ℕ → ℕ → K'} (h : IsGapColouring ν w d G) (h' : IsGapColouring ν w d' G') :
    IsGapColouring ν w (fun i m => f (d i m) (d' i m)) fun k t => f (G k t) (G' k t) := by
  intro k hk
  obtain ⟨h₁, h₂, h₃⟩ := h k hk
  obtain ⟨h₁', h₂', h₃'⟩ := h' k hk
  refine ⟨fun t ht => congrArg₂ f (h₁ t ht) (h₁' t ht),
    fun t ht => congrArg₂ f (h₂ t ht) (h₂' t ht), ?_⟩
  generalize w[k] = g at *
  cases g with
  | min p => trivial
  | max p => trivial
  | disc p i => exact ⟨congrArg₂ f h₃.1 h₃'.1, fun m hm => congrArg₂ f (h₃.2 m hm) (h₃'.2 m hm)⟩

/-- The gap on the left of all strands has one colour in all rows. -/
theorem IsGapColouring.left {d : ι → ℕ → K} {G : ℕ → ℕ → K} (hG : IsGapColouring ν w d G)
    (hk : k ≤ w.length) : G k 0 = G 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hG k hk).1 0 (Nat.zero_le _)).trans (ih (by omega))

/-- A colouring of the strands is constant on every closed string. -/
theorem IsLabelling.eq_of_eq (hU : IsLabelling ν w o U) {e : ι → ℕ → K} {T : ℕ → ℕ → K}
    (hT : IsStrandColouring ν w e T) {x y : ℕ × ℕ} (hx : IsPlace ν w x) (hy : IsPlace ν w y)
    (h : U x.1 x.2 = U y.1 y.2) (ho : U y.1 y.2 ≠ o) : T x.1 x.2 = T y.1 y.2 := by
  have h₁ := hT.map₂ (fun c a => c = T y.1 y.2 ∧ a = U y.1 y.2) hU.isStrandColouring
  have h₂ : ∀ c : K, (c = T y.1 y.2 ∧ o = U y.1 y.2) = False := fun c =>
    eq_false fun h => ho h.2.symm
  simp only [h₂] at h₁
  exact ((hU.iff_of_eq _ ⟨h₁, fun t ht => ho (ht.2.symm.trans (hU.top t))⟩ x y hx hy h).2
    ⟨rfl, rfl⟩).1

/-! #### The number of strands on the left -/

/-- The number of strands with the label `a` on the left of a gap, modulo `2`. -/
def leftSum (o : L) (U : ℕ → ℕ → L) (k t : ℕ) (a : L) : ZMod 2 :=
  open Classical in ∑ s ∈ range t, if U k s = a ∧ a ≠ o then 1 else 0

/-- A strand with another label does not change the number of strands labelled `a` on the left. -/
theorem leftSum_succ_of_ne {t : ℕ} {a : L} (h : U k t ≠ a) :
    leftSum o U k (t + 1) a = leftSum o U k t a := by
  rw [leftSum, sum_range_succ, if_neg fun h' => h h'.1, add_zero, leftSum]

/-- The number is zero if no strand on the left is labelled `a`. -/
theorem leftSum_eq_zero {t : ℕ} {a : L} (h : ∀ s < t, U k s ≠ a) : leftSum o U k t a = 0 :=
  sum_eq_zero fun s hs => if_neg fun h' => h s (mem_range.1 hs) h'.1

/-- Discs may be given the values of a function of the slices. -/
theorem exists_eq_of_disc [Nonempty K] (hw : (discs w).Nodup) (f : ℕ → ℕ → K) : ∃ d : ι → K,
    ∀ k, (hk : k < w.length) → ∀ p i, w[k] = Slice.disc p i → d i = f k p := by
  have key : ∀ i, ∃ a : K, ∀ k, (hk : k < w.length) → ∀ p, w[k] = Slice.disc p i → a = f k p := by
    intro i
    by_cases h : ∃ k, ∃ hk : k < w.length, ∃ p, w[k] = Slice.disc p i
    · obtain ⟨k, hk, p, hp⟩ := h
      refine ⟨f k p, fun j hj q hq => ?_⟩
      rw [nodup_discs_iff] at hw
      obtain hjk | rfl | hjk := lt_trichotomy j k
      · exact absurd hp (hw j k hj hk hjk q p i hq)
      · rw [(Slice.disc_inj.1 (hp.symm.trans hq)).1]
      · exact absurd hq (hw k j hk hj hjk p q i hp)
    · exact ⟨Classical.arbitrary K, fun k hk p hp => absurd ⟨k, hk, p, hp⟩ h⟩
  choose d hd using key
  exact ⟨d, fun k hk p i => hd i k hk p⟩

/-- The number of strands on the left is a colouring of the gaps. -/
theorem IsLabelling.exists_leftSum (hU : IsLabelling ν w o U) (hw : (discs w).Nodup) :
    ∃ d : ι → L → ZMod 2, IsGapColouring ν w (fun i _ => d i) (leftSum o U) := by
  classical
  obtain ⟨d, hd⟩ := exists_eq_of_disc hw (leftSum o U)
  refine ⟨d, fun k hk => ?_⟩
  replace hd := hd k hk
  have h := fun a =>
    (hU.isStrandColouring.map fun c => if c = a ∧ a ≠ o then (1 : ZMod 2) else 0) k hk
  have h₀ : ∀ a, (if o = a ∧ a ≠ o then (1 : ZMod 2) else 0) = 0 := fun a =>
    if_neg fun h => h.2 h.1.symm
  simp only [h₀] at h
  have h₁ : ∀ t ≤ w[k].pos, leftSum o U (k + 1) t = leftSum o U k t := fun t ht => funext fun a =>
    sum_congr rfl fun s hs => (h a).1 s ((mem_range.1 hs).trans_le ht)
  refine ⟨h₁, fun t ht => funext fun a => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h₂ := (h a).sum_eq u
    have h₃ : discSum ν (fun _ _ => 0) w[k] = 0 := by
      cases w[k] with
      | min p => rfl
      | max p => rfl
      | disc p i => exact sum_const_zero
    rw [h₃, add_zero, Nat.add_right_comm, Nat.add_right_comm _ w[k].inp] at h₂
    exact h₂
  · generalize w[k] = g at *
    cases g with
    | min p => trivial
    | max p => trivial
    | disc p i =>
      have h₂ : ∀ m < ν i, leftSum o U (k + 1) (p + m) = leftSum o U k p := by
        intro m hm
        refine (funext fun a => ?_ : _ = leftSum o U (k + 1) p).trans (h₁ p le_rfl)
        rw [leftSum, sum_range_add, leftSum, add_eq_left]
        exact sum_eq_zero fun s hs => ((h a).2.2 s ((mem_range.1 hs).trans hm)).symm
      exact ⟨hd p i rfl, fun m hm => (hd p i rfl).trans (h₂ m hm).symm⟩

/-- The number of strands labelled `a` on the left changes at a strand with this label. -/
theorem leftSum_succ {t : ℕ} (h : U k t ≠ o) :
    leftSum o U k (t + 1) (U k t) = leftSum o U k t (U k t) + 1 := by
  rw [leftSum, sum_range_succ, if_pos ⟨rfl, h⟩]
  rfl

/-! #### Closed strings read clockwise

The strands of a list of slices have colours, which change by an involution `τ` when a strand is
read downwards. Reading the closed strings clockwise, with the outer side on the left, gives each of
them one colour. -/

/-- The strands of the row below the slice `g` have the colours `c`, and those of the row above it
have the colours `c'`, read upwards: the colour of a string changes by `τ` where it turns around. -/
def UpwardRule (ν : ι → ℕ) (τ : K → K) (g : Slice ι) (c c' : ℕ → K) : Prop :=
  (∀ t < g.pos, c' t = c t) ∧ (∀ t, g.pos ≤ t → c' (t + g.legs ν) = c (t + g.inp)) ∧
    match g with
    | .min p => c' (p + 1) = τ (c' p)
    | .max p => c (p + 1) = τ (c p)
    | .disc _ _ => True

open Classical in
/-- The colour of a strand on a closed string and the colours of the gaps on its left and right,
when the string is read clockwise. -/
def clockwise (o : L) (U : ℕ → ℕ → L) (τ : K → K) (κ : ℕ → ℕ → K) (G : ℕ → ℕ → K') (k t : ℕ) :
    Option (K × K' × K') :=
  if U k t = o then none else some (if leftSum o U k t (U k t) = 0 then (κ k t, G k t, G k (t + 1))
    else (τ (κ k t), G k (t + 1), G k t))

/-- A strand on a closed string with the outer side on its left is read upwards. -/
theorem clockwise_of_eq_zero {τ : K → K} {κ : ℕ → ℕ → K} {G : ℕ → ℕ → K'} {t : ℕ} (h : U k t ≠ o)
    (h' : leftSum o U k t (U k t) = 0) :
    clockwise o U τ κ G k t = some (κ k t, G k t, G k (t + 1)) := by
  rw [clockwise, if_neg h, if_pos h']

/-- A strand on a closed string with the outer side on its right is read downwards. -/
theorem clockwise_of_eq_one {τ : K → K} {κ : ℕ → ℕ → K} {G : ℕ → ℕ → K'} {t : ℕ} (h : U k t ≠ o)
    (h' : leftSum o U k t (U k t) = 1) :
    clockwise o U τ κ G k t = some (τ (κ k t), G k (t + 1), G k t) := by
  rw [clockwise, if_neg h, if_neg (by rw [h']; decide)]

/-- Read clockwise, a closed string has one colour and the gaps on its sides have one colour. -/
theorem IsLabelling.isStrandColouring_clockwise (hU : IsLabelling ν w o U) (hw : (discs w).Nodup)
    {τ : K → K} (hτ : Function.Involutive τ) {κ : ℕ → ℕ → K}
    (hκ : ∀ k, (hk : k < w.length) → UpwardRule ν τ w[k] (κ k) (κ (k + 1)))
    {d : ι → ℕ → K'} {G : ℕ → ℕ → K'} (hG : IsGapColouring ν w d G) :
    IsStrandColouring ν w (fun _ _ => none) (clockwise o U τ κ G) := by
  obtain ⟨l, hl⟩ := hU.exists_leftSum hw
  intro k hk
  obtain ⟨u₁, u₂, u₃⟩ := hU.isStrandColouring k hk
  obtain ⟨l₁, l₂, -⟩ := hl k hk
  obtain ⟨g₁, g₂, -⟩ := hG k hk
  obtain ⟨k₁, k₂, k₃⟩ := hκ k hk
  have key : ∀ {j p}, U j p = U j (p + 1) → G j (p + 2) = G j p → κ j (p + 1) = τ (κ j p) →
      clockwise o U τ κ G j p = clockwise o U τ κ G j (p + 1) := fun {j p} h₁ h₂ h₃ => by
    by_cases ho : U j p = o
    · rw [clockwise, clockwise, if_pos ho, if_pos (h₁.symm.trans ho)]
    have h₄ : leftSum o U j (p + 1) (U j (p + 1)) = leftSum o U j p (U j p) + 1 :=
      h₁ ▸ leftSum_succ ho
    have ho' : U j (p + 1) ≠ o := fun h => ho (h₁.trans h)
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (leftSum o U j p (U j p)) with h | h
    · rw [clockwise_of_eq_zero ho h, clockwise_of_eq_one ho' (by rw [h₄, h]; rfl), h₂, h₃, hτ]
    · rw [clockwise_of_eq_one ho h, clockwise_of_eq_zero ho' (by rw [h₄, h]; rfl), h₂, h₃]
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rw [clockwise, clockwise, u₁ t ht, l₁ t ht.le, g₁ t ht.le, g₁ (t + 1) ht, k₁ t ht]
  · rw [clockwise, clockwise, u₂ t ht, l₂ t ht, g₂ t ht, k₂ t ht, Nat.add_right_comm,
      g₂ (t + 1) (ht.trans t.le_succ), Nat.add_right_comm]
  · generalize w[k] = g at *
    cases g with
    | min p => exact key u₃ ((g₂ p le_rfl).trans (g₁ p le_rfl).symm) k₃
    | max p => exact key u₃ ((g₂ p le_rfl).symm.trans (g₁ p le_rfl)) k₃
    | disc p i => exact fun m hm => (if_pos (u₃ m hm).symm).symm

/-! #### Carried lists -/

/-- The numbers at which the numbering of the marked points begins: marks are not turned. -/
def markStart (ρ : ι → ℕ) : ι ⊕ L → ℕ :=
  Sum.elim ρ fun _ => 0

section

variable (h : Carries ν ρ ρ' w w' R) (hU : IsLabelling ν w o U)
  (hR : ∀ s x x', R s x x' → U' x'.1 x'.2 = U x.1 x.2) (hw : Runs ν 0 w b) (hw' : Runs ν 0 w' b)

include h hU hR hw hw'

/-- The lowest point of a closed string of `w'` lies on the string of the lowest point of a closed
string of `w`. -/
theorem Carries.exists_isLowest (hk : k < w'.length) (hp : w'[k] = Slice.min p)
    (hlow : IsLowest o U' k p) : ∃ s x, IsPlace ν w x ∧ R s x (k + 1, p) ∧
      ∃ j, ∃ hj : j < w.length, ∃ q, w[j] = Slice.min q ∧ IsLowest o U j q ∧
        U x.1 x.2 = U (j + 1) q ∧ U' (k + 1) p = U (j + 1) q := by
  obtain ⟨s, x, hx, hxx⟩ := h.exists_place _ (isPlace_of_min hw' hk hp)
  have h₁ : U' (k + 1) p = U x.1 x.2 := hR _ _ _ hxx
  obtain ⟨j, hj, q, hq, h₂, h₃⟩ := hU.exists_isLowest hw (h₁ ▸ hlow.1) hx.1 rfl
  exact ⟨s, x, hx, hxx, j, hj, q, hq, h₂, h₃.symm, h₁.trans h₃.symm⟩

/-- Colourings of the strands of the marked list are carried along. -/
theorem Carries.colours_one {D : ι ⊕ L → ℕ → Prop} {c : ℕ → Prop}
    (hc : Colours 1 (markValency ν) (mark o U w) (rotated (markValency ν) (markStart ρ) D) c) :
    Colours 1 (markValency ν) (mark o U' w') (rotated (markValency ν) (markStart ρ') D) c := by
  rw [colours_one_iff] at *
  obtain ⟨T, hT, rfl⟩ := hc
  obtain ⟨h₁, h₂⟩ := isStrandColouring_mark.1 ⟨hT, fun k hk p hp => mark_eq hU hw hT hk hp⟩
  obtain ⟨T', h₃, h₄, h₅⟩ := h.exists_strandColouring (e := fun i => D (.inl i)) h₁
  refine ⟨T', (isStrandColouring_mark.2 ⟨h₃, fun k hk p hp hlow => ?_⟩).1, by simpa using h₄⟩
  obtain ⟨s, x, hx, hxx, j, hj, q, hq, hlow', h₆, h₇⟩ := h.exists_isLowest hU hR hw hw' hk hp hlow
  rw [h₇, h₅ _ _ _ hxx, hU.eq_of_eq h₁ hx (isPlace_of_min hw hj hq) h₆ hlow'.1]
  exact h₂ j hj q hq hlow'

/-- A colouring of the gaps of `w` is carried to `w'`. The lowest points of corresponding closed
strings have the same colours, when strands that are related have the same colours. -/
theorem Carries.exists_lowest_eq (hd : (discs w).Nodup) {C K : Type} {τ : C → C}
    (hτ : Function.Involutive τ) {κ κ' : ℕ → ℕ → C}
    (hκ : ∀ k, (hk : k < w.length) → UpwardRule ν τ w[k] (κ k) (κ (k + 1)))
    (hκ' : ∀ s x x', R s x x' → κ' x'.1 x'.2 = bif s then κ x.1 x.2 else τ (κ x.1 x.2))
    {d : ι → ℕ → K} {G : ℕ → ℕ → K} (hG : IsGapColouring ν w (rotated ν ρ d) G) :
    ∃ G', IsGapColouring ν w' (rotated ν ρ' d) G' ∧ G' w'.length = G w.length ∧
      ∀ k, (hk : k < w'.length) → ∀ p, w'[k] = Slice.min p → IsLowest o U' k p →
        ∃ j, ∃ hj : j < w.length, ∃ q, w[j] = Slice.min q ∧ IsLowest o U j q ∧
          U' (k + 1) p = U (j + 1) q ∧ κ' (k + 1) p = κ (j + 1) q ∧ G' k p = G j q ∧
            G' (k + 1) (p + 1) = G (j + 1) (q + 1) := by
  obtain ⟨l, hl⟩ := hU.exists_leftSum hd
  obtain ⟨Γ, h₃, h₄, h₅⟩ := h.exists_gapColouring (d := fun i m => (d i m, l i))
    (hG.map₂ Prod.mk hl)
  refine ⟨fun k t => (Γ k t).1, h₃.map Prod.fst, congrArg (fun c t => (c t).1) h₄,
    fun k hk p hp hlow => ?_⟩
  obtain ⟨s, x, hx, hxx, j, hj, q, hq, hlow', h₆, h₇⟩ := h.exists_isLowest hU hR hw hw' hk hp hlow
  refine ⟨j, hj, q, hq, hlow', h₇, ?_⟩
  -- no strand of the closed string is on the left of its lowest point
  have hleft : ∀ t ≤ p, (Γ k t).2 (U' (k + 1) p) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [h₃.left hk.le, ← h₃.left le_rfl, h₄]
      exact leftSum_eq_zero fun s hs => absurd hs (Nat.not_lt_zero s)
    | succ t ih =>
      intro ht
      obtain ⟨s, y, -, hy⟩ := h.exists_place (k, t)
        (isPlace_of_lt_pos hw' hk (by rw [hp]; exact ht))
      have hne : U y.1 y.2 ≠ U' (k + 1) p := fun h => hlow.2 k le_rfl t ((hR _ _ _ hy).trans h)
      obtain ⟨h₈, h₉⟩ := h₅ _ _ _ hy
      rw [← ih (by omega), h₈, h₉]
      cases s with
      | true => exact leftSum_succ_of_ne hne
      | false => exact (leftSum_succ_of_ne hne).symm
  have hno : ∀ s < q, U (j + 1) s ≠ U (j + 1) q := fun s hs => by
    rw [(hU.isStrandColouring j hj).1 s (by rw [hq]; exact hs)]
    exact hlow'.2 j le_rfl s
  have hΓ : Γ (k + 1) p = Γ k p := (h₃ k hk).1 p (by rw [hp]; exact le_rfl)
  have hG' : G (j + 1) q = G j q := (hG j hj).1 q (by rw [hq]; exact le_rfl)
  have h₈ := hU.eq_of_eq (hU.isStrandColouring_clockwise hd hτ hκ hG) hx
    (isPlace_of_min hw hj hq) h₆ hlow'.1
  rw [clockwise_of_eq_zero hlow'.1 (leftSum_eq_zero hno)] at h₈
  obtain ⟨h₉, h₁₀⟩ := h₅ _ _ _ hxx
  have h₁₁ := hκ' _ _ _ hxx
  have h₁₂ := hleft p le_rfl
  rw [← hΓ, h₇, ← h₆] at h₁₂
  have ho : U x.1 x.2 ≠ o := h₆ ▸ hlow'.1
  simp only at h₉ h₁₀ h₁₁
  beta_reduce
  rw [← hG', ← hΓ, h₁₁, h₉, h₁₀]
  rw [h₉] at h₁₂
  cases s with
  | true =>
    rw [clockwise_of_eq_zero ho h₁₂, Option.some_inj, Prod.mk_inj, Prod.mk_inj] at h₈
    exact h₈
  | false =>
    have h₁₃ : leftSum o U x.1 x.2 (U x.1 x.2) = 1 := by
      have h₁₄ := (leftSum_succ ho).symm.trans h₁₂
      exact (by decide : ∀ x : ZMod 2, x + 1 = 0 → x = 1) _ h₁₄
    rw [clockwise_of_eq_one ho h₁₃, Option.some_inj, Prod.mk_inj, Prod.mk_inj] at h₈
    exact h₈

/-- Colourings of the gaps of the marked list are carried along. -/
theorem Carries.colours_zero (hd : (discs w).Nodup) {D : ι ⊕ L → ℕ → Prop} {c : ℕ → Prop}
    (hc : Colours 0 (markValency ν) (mark o U w) (rotated (markValency ν) (markStart ρ) D) c) :
    Colours 0 (markValency ν) (mark o U' w') (rotated (markValency ν) (markStart ρ') D) c := by
  rw [colours_zero_iff] at *
  obtain ⟨G, hG, rfl⟩ := hc
  obtain ⟨h₁, h₂⟩ := isGapColouring_mark.1 hG
  obtain ⟨G', h₃, h₄, h₅⟩ := h.exists_lowest_eq hU hR hw hw' hd (τ := id) (κ := fun _ _ => ())
    (κ' := fun _ _ => ()) (fun _ => rfl)
    (fun k hk => ⟨fun _ _ => rfl, fun _ _ => rfl, by split <;> trivial⟩) (fun _ _ _ _ => rfl)
    (d := fun i => D (.inl i)) h₁
  refine ⟨G', isGapColouring_mark.2 ⟨h₃, fun k hk p hp hlow => ?_⟩, by simpa using h₄⟩
  obtain ⟨j, hj, q, hq, hlow', h₆, -, h₇, h₈⟩ := h₅ k hk p hp hlow
  rw [h₆, h₇, h₈]
  exact h₂ j hj q hq hlow'

end

end MarkedColours

/-! ### Pictures with closed strings

Two pictures are isotopic when the colourings of one are carried to those of the other, strand by
strand. The closed strings are marked by discs with two points, so that colourings determine the
pictures, and the marks are erased from the isotopy. -/

section Loops

variable {ι : Type} {ν ρ ρ' : ι → ℕ} {w w' : List (Slice ι)} {R : Bool → ℕ × ℕ → ℕ × ℕ → Prop}
  {b : ℕ}

/-- The marks are the same for two lists whose strands correspond. -/
theorem inr_mem_discs_of_carries {L : Type} {o : L} {U U' : ℕ → ℕ → L}
    (h : Carries ν ρ ρ' w w' R) (hU : IsLabelling ν w o U)
    (hR : ∀ s x x', R s x x' → U' x'.1 x'.2 = U x.1 x.2) (hw : Runs ν 0 w b) (hw' : Runs ν 0 w' b)
    {a : L} (ha : Sum.inr a ∈ discs (mark o U' w')) : Sum.inr a ∈ discs (mark o U w) := by
  obtain ⟨k, hk, p, hp, hlow, rfl⟩ := inr_mem_discs_mark.1 ha
  obtain ⟨-, -, -, -, j, hj, q, hq, hlow', -, h₁⟩ := h.exists_isLowest hU hR hw hw' hk hp hlow
  exact inr_mem_discs_mark.2 ⟨j, hj, q, hq, hlow', h₁.symm⟩

/-- **Lists of slices whose colourings correspond are isotopic**, with turned discs and with marks
on corresponding closed strings. -/
theorem isoIn_mark_of_carries {L : Type} {o : L} {U U' : ℕ → ℕ → L} (hw : Runs ν 0 w b)
    (hw' : Runs ν 0 w' b) (hd : (discs w).Nodup) (hd' : (discs w').Nodup)
    (hi : ∀ i, i ∈ discs w ↔ i ∈ discs w') (hρ : ∀ i, ρ i ≤ ν i) (hρ' : ∀ i, ρ' i ≤ ν i)
    (h : Carries ν ρ ρ' w w' R) (h' : Carries ν ρ' ρ w' w fun s => flip (R s))
    (hU : IsLabelling ν w o U) (hU' : IsLabelling ν w' o U')
    (hR : ∀ s x x', R s x x' → U' x'.1 x'.2 = U x.1 x.2) :
    IsoIn (markValency ν) 0 b (rotate (markStart ρ) (mark o U w))
      (rotate (markStart ρ') (mark o U' w')) := by
  have hR' : ∀ s x x', flip (R s) x x' → U x'.1 x'.2 = U' x.1 x.2 :=
    fun s x x' hx => (hR s x' x hx).symm
  have hm : ∀ ρ : ι → ℕ, (∀ i, ρ i ≤ ν i) →
      ∀ i, markStart (L := L) ρ i ≤ markValency ν i := fun ρ hρ i => by
    cases i with
    | inl i => exact hρ i
    | inr a => exact Nat.zero_le _
  refine isoIn_of_sameColours (runs_mark hw).rotate (runs_mark hw').rotate
    (by rw [discs_rotate]; exact nodup_discs_mark hd) ?_ ((tight_mark hU hw).rotate (hm ρ hρ))
      ((tight_mark hU' hw').rotate (hm ρ' hρ')) fun ε hε D c => ?_
  · rw [discs_rotate, discs_rotate, List.perm_ext_iff_of_nodup (nodup_discs_mark hd)
      (nodup_discs_mark hd')]
    intro a
    cases a with
    | inl i => rw [inl_mem_discs_mark, inl_mem_discs_mark, hi]
    | inr a => exact ⟨inr_mem_discs_of_carries h' hU' hR' hw' hw,
        inr_mem_discs_of_carries h hU hR hw hw'⟩
  · have key : ∀ (ρ : ι → ℕ) (U : ℕ → ℕ → L) (w : List (Slice ι)), (∀ i, ρ i ≤ ν i) →
        (Colours ε (markValency ν) (rotate (markStart ρ) (mark o U w)) D c ↔
          Colours ε (markValency ν) (mark o U w) (rotated (markValency ν) (markStart ρ) D) c) :=
      fun ρ U w hρ => exists_congr fun _ => col_rotate hε (hm ρ hρ)
    rw [key ρ U w hρ, key ρ' U' w' hρ']
    interval_cases ε
    · exact ⟨h.colours_zero hU hR hw hw' hd, h'.colours_zero hU' hR' hw' hw hd'⟩
    · exact ⟨h.colours_one hU hR hw hw', h'.colours_one hU' hR' hw' hw⟩

/-- Lists of slices whose colourings correspond are isotopic. -/
theorem isoIn_of_carries (hw : Runs ν 0 w b) (hw' : Runs ν 0 w' b) (hd : (discs w).Nodup)
    (hd' : (discs w').Nodup) (hi : ∀ i, i ∈ discs w ↔ i ∈ discs w')
    (h : Carries ν (fun _ => 0) (fun _ => 0) w w' R)
    (h' : Carries ν (fun _ => 0) (fun _ => 0) w' w fun s => flip (R s)) : IsoIn ν 0 b w w' := by
  obtain ⟨L, o, U, hU⟩ := exists_isLabelling ν w
  obtain ⟨U', hU', hR⟩ := hU.exists_carried h h'
  have key := isoIn_mark_of_carries hw hw' hd hd' hi (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) h h' hU hU' hR
  rw [show markStart (L := L) (fun _ : ι => 0) = fun _ => 0 from funext (Sum.rec (fun _ => rfl)
    fun _ => rfl), rotate_zero, rotate_zero] at key
  simpa only [erase_mark] using isoIn_erase (ν := ν) (fun _ => rfl) (fun _ => rfl) key

end Loops

end PlanarSlices
