/-
Functionals that carry boundedly many marked entries at each order.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Boundedly many marked entries

A series functional with the property that at each order and in front of lists of bounded weight
only short lists of marked entries count, uniformly in these lists.  Sums, multiples, derivatives
along marked vectors, products and substitutions keep it; Gaussian averages along marked lines
then converge uniformly.

## Main definitions

* `QuantisationTheory.BVBFV.HasLeafBound`: the property.

## Main results

* `QuantisationTheory.BVBFV.HasLeafBound.mul`, `QuantisationTheory.BVBFV.HasLeafBound.comap`
* `QuantisationTheory.BVBFV.hasLeafBound_exp`

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {G : GradedSpace.{0}} {w : G.Point → ℕ} {p : G.Point → Prop}
  {f g : List G.Point → StateRing}

/-- At each order, in front of lists of bounded weight, only short lists of marked entries
count. -/
def HasLeafBound (w : G.Point → ℕ) (p : G.Point → Prop) (f : List G.Point → StateRing) : Prop :=
  ∀ K C : ℕ, ∃ B : ℕ, ∀ res l : List G.Point, (∀ x ∈ res, p x) → (l.map w).sum ≤ C →
    B < res.length → PowerSeries.coeff K (f (res ++ l)) = 0

theorem hasLeafBound_of_length (c : ℕ) (hf : ∀ l : List G.Point, c < l.length → f l = 0) :
    HasLeafBound w p f := fun K C => ⟨c, fun res l _ _ hres => by
  rw [hf _ (by rw [List.length_append]; omega), map_zero]⟩

theorem HasLeafBound.add (hf : HasLeafBound w p f) (hg : HasLeafBound w p g) :
    HasLeafBound w p (f + g) := fun K C => by
  obtain ⟨B, hB⟩ := hf K C
  obtain ⟨B', hB'⟩ := hg K C
  exact ⟨max B B', fun res l hres hC h => by
    rw [Pi.add_apply, map_add, hB res l hres hC (lt_of_le_of_lt (le_max_left _ _) h),
      hB' res l hres hC (lt_of_le_of_lt (le_max_right _ _) h), add_zero]⟩

theorem hasLeafBound_zero : HasLeafBound w p (0 : List G.Point → StateRing) :=
  hasLeafBound_of_length 0 fun _ _ => rfl

theorem HasLeafBound.sum {α : Type*} {s : Finset α} {F : α → List G.Point → StateRing}
    (h : ∀ a ∈ s, HasLeafBound w p (F a)) : HasLeafBound w p (∑ a ∈ s, F a) :=
  Finset.sum_induction F _ (fun _ _ => HasLeafBound.add) hasLeafBound_zero h

theorem HasLeafBound.smul (hf : HasLeafBound w p f) (c : StateRing) : HasLeafBound w p (c • f) :=
  fun K C => by
    choose B hB using fun i => hf i C
    refine ⟨∑ i ∈ Finset.range (K + 1), B i, fun res l hres hC h => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hB x.2 res l hres hC (lt_of_le_of_lt (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega))) h),
      mul_zero]

/-- A derivative along a marked vector. -/
theorem HasLeafBound.insertion (hf : HasLeafBound w p f) {x : G.Point} (hx : p x) :
    HasLeafBound w p (BVBFV.insertion x f) := fun K C => by
  obtain ⟨B, hB⟩ := hf K C
  refine ⟨B, fun res l hres hC h => hB (x :: res) l ?_ hC (by rw [List.length_cons]; omega)⟩
  simpa [hx] using hres

/-- A division of a list behind marked entries divides both. -/
theorem exists_of_mem_splits_append {R : Type*} [CommRing R] {res l : List G.Point}
    (hres : ∀ x ∈ res, p x) {s : List G.Point × List G.Point × R}
    (hs : s ∈ splits R (res ++ l)) :
    ∃ r₁ r₂ : List G.Point, ∃ t ∈ splits R l, (∀ x ∈ r₁, p x) ∧ (∀ x ∈ r₂, p x) ∧
      r₁.length + r₂.length = res.length ∧ s.1 = r₁ ++ t.1 ∧ s.2.1 = r₂ ++ t.2.1 := by
  induction res generalizing s with
  | nil => exact ⟨[], [], s, hs, by simp, by simp, rfl, rfl, rfl⟩
  | cons x res ih =>
    obtain ⟨s', hs', hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨r₁, r₂, t, ht, h₁, h₂, hlen, e₁, e₂⟩ :=
      ih (fun y hy => hres y (List.mem_cons_of_mem _ hy)) hs'
    have hx := hres x List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨x :: r₁, r₂, t, ht, by simpa [hx] using h₁, h₂, by simp; omega, by simp [e₁], e₂⟩
    · exact ⟨r₁, x :: r₂, t, ht, h₁, by simpa [hx] using h₂, by simp; omega, e₁, by simp [e₂]⟩

/-- The weights of the parts of a division add up. -/
theorem sum_map_of_mem_splits.{v, u} {V : GradedSpace.{v}} {R : Type u} [CommRing R]
    (f : V.Point → ℕ) {l : List V.Point} {s : List V.Point × List V.Point × R}
    (hs : s ∈ splits R l) : (s.1.map f).sum + (s.2.1.map f).sum = (l.map f).sum := by
  induction l generalizing s with
  | nil =>
    obtain rfl := List.mem_singleton.1 hs
    rfl
  | cons x l ih =>
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    have h := ih ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- A product. -/
theorem HasLeafBound.mul (hf : HasLeafBound w p f) (hg : HasLeafBound w p g) :
    HasLeafBound w p (BVBFV.mul f g) := fun K C => by
  choose B hB using hf
  choose B' hB' using hg
  refine ⟨∑ i ∈ Finset.range (K + 1), (B i C + B' i C), fun res l hres hC h => ?_⟩
  rw [BVBFV.mul, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  obtain ⟨r₁, r₂, t, ht, h₁, h₂, hlen, e₁, e₂⟩ := exists_of_mem_splits_append hres hs
  have hw := sum_map_of_mem_splits w ht
  show PowerSeries.coeff K (s.2.2 * (f s.1 * g s.2.1)) = 0
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ ?_
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hK := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
  by_cases hb : B y.1 C < r₁.length
  · rw [e₁, hB y.1 C r₁ t.1 h₁ (by omega) hb, zero_mul]
  · by_cases hb' : B' y.2 C < r₂.length
    · rw [e₂, hB' y.2 C r₂ t.2.1 h₂ (by omega) hb', mul_zero]
    · exfalso
      have h3 : B y.1 C + B' y.2 C ≤ ∑ i ∈ Finset.range (K + 1), (B i C + B' i C) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (Finset.single_le_sum (f := fun i => B i C) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))) (Finset.single_le_sum (f := fun i => B' i C)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))
      omega

/-- The choices of images of a concatenation. -/
theorem exists_of_mem_choices_append {G' : GradedSpace.{0}} (L : GradedMap G' G 0)
    {a b : List G'.Point} {k : List G.Point} (hk : k ∈ L.choices (a ++ b)) :
    ∃ k₁ ∈ L.choices a, ∃ k₂ ∈ L.choices b, k = k₁ ++ k₂ := by
  induction a generalizing k with
  | nil => exact ⟨[], by simp [GradedMap.choices], k, hk, rfl⟩
  | cons x a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := ih hk'
    exact ⟨y :: k₁, List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨k₁, h₁, rfl⟩⟩, k₂, h₂, rfl⟩

/-- The choices of images of marked entries are marked. -/
theorem marked_of_mem_choices {G' : GradedSpace.{0}} (L : GradedMap G' G 0)
    {p' : G'.Point → Prop} (hL : ∀ x, p' x → ∀ y ∈ L.apply x, p y) {a : List G'.Point}
    (ha : ∀ x ∈ a, p' x) {k : List G.Point} (hk : k ∈ L.choices a) :
    k.length = a.length ∧ ∀ y ∈ k, p y := by
  induction a generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    simp
  | cons x a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    obtain ⟨h1, h2⟩ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)) hk'
    exact ⟨by simp [h1], List.forall_mem_cons.2 ⟨hL x (ha x List.mem_cons_self) y hy, h2⟩⟩

/-- Choices of images are no heavier. -/
theorem sum_map_le_of_mem_choices {G' : GradedSpace.{0}} {w' : G'.Point → ℕ}
    (L : GradedMap G' G 0) (hw : ∀ x, ∀ y ∈ L.apply x, w y ≤ w' x) {a : List G'.Point}
    {k : List G.Point} (hk : k ∈ L.choices a) : (k.map w).sum ≤ (a.map w').sum := by
  induction a generalizing k with
  | nil =>
    obtain rfl : k = [] := by simpa [GradedMap.choices] using hk
    simp
  | cons x a ih =>
    obtain ⟨y, hy, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hw x y hy) (ih hk')

/-- A substitution that keeps marked entries and adds no weight. -/
theorem HasLeafBound.comap {G' : GradedSpace.{0}} {L : GradedMap G' G 0} {w' : G'.Point → ℕ}
    {p' : G'.Point → Prop} (hf : HasLeafBound w p f) (hL : ∀ x, p' x → ∀ y ∈ L.apply x, p y)
    (hw : ∀ x, ∀ y ∈ L.apply x, w y ≤ w' x) :
    HasLeafBound w' p' (BVBFV.comap L f) := fun K C => by
  obtain ⟨B, hB⟩ := hf K C
  refine ⟨B, fun res l hres hC h => ?_⟩
  rw [BVBFV.comap, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := exists_of_mem_choices_append L hk
  obtain ⟨hlen, hp⟩ := marked_of_mem_choices L hL hres h₁
  exact hB k₁ k₂ hp ((sum_map_le_of_mem_choices L hw h₂).trans hC) (hlen ▸ h)

/-- Products of functionals that vanish when the marked entries outnumber the others do so. -/
theorem mul_eq_zero_of_dominated
    (hf : ∀ res l, (∀ x ∈ res, p x) → l.length < res.length → f (res ++ l) = 0)
    (hg : ∀ res l, (∀ x ∈ res, p x) → l.length < res.length → g (res ++ l) = 0)
    (res l : List G.Point) (hres : ∀ x ∈ res, p x) (h : l.length < res.length) :
    BVBFV.mul f g (res ++ l) = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  obtain ⟨r₁, r₂, t, ht, h₁, h₂, hlen, e₁, e₂⟩ := exists_of_mem_splits_append hres hs
  have ht' := (length_and_degree_of_mem_splits ht).1
  by_cases hb : t.1.length < r₁.length
  · rw [e₁, hf r₁ _ h₁ hb, zero_mul, mul_zero]
  · rw [e₂, hg r₂ _ h₂ (by omega), mul_zero, mul_zero]

/-- **The exponential of a functional in which the marked entries do not outnumber the others.** -/
theorem hasLeafBound_exp (hw : ∀ x, 1 ≤ w x)
    (hf : ∀ res l, (∀ x ∈ res, p x) → l.length < res.length → f (res ++ l) = 0) :
    HasLeafBound w p (exp f) := fun K C => by
  have hf' : ∀ res m, (∀ x ∈ res, p x) → m.length < res.length →
      (fun k => if k.length = 0 then 0 else f k) (res ++ m) = 0 := fun res m hres h => by
    simp only
    rw [if_neg (by rw [List.length_append]; omega), hf res m hres h]
  have hpow : ∀ (j : ℕ) res m, (∀ x ∈ res, p x) → m.length < res.length →
      BVBFV.pow (fun k => if k.length = 0 then 0 else f k) j (res ++ m) = 0 := by
    intro j
    induction j with
    | zero =>
      intro res m _ h
      exact if_neg (by rw [List.length_append]; omega)
    | succ j ih => exact mul_eq_zero_of_dominated hf' ih
  refine ⟨C, fun res l hres hC h => ?_⟩
  have hlen : l.length ≤ (l.map w).sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hC ⊢
      have := hw x
      have := ih (by omega)
      omega
  rw [exp, Finset.sum_eq_zero fun j _ => by rw [hpow j res l hres (by omega), smul_zero], map_zero]

end QuantisationTheory.BVBFV
