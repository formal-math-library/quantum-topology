/-
Coloured differentials for the trefoil.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Fintype.Vector
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# The quadruply graded homology of the trefoil

The homology of the right-handed trefoil coloured by `S^r` has a basis of pairs: a set of numbers
below `r` and a word in two letters, together of length `r`. Moving a number of the set into the
word gives the coloured differentials: the generators without partner are those of a smaller colour.

## Main definitions

* `FurtherTheory.Trefoil.Generator r`: the basis of colour `S^r`, with its degrees.
* `FurtherTheory.Trefoil.piece r`: the graded pieces.

## Main results

* `FurtherTheory.Trefoil.exists_matching_differential`: a matching that shifts degrees gives a
  differential whose homology is spanned by the elements without partner.
* `FurtherTheory.Trefoil.exists_positive`, `FurtherTheory.Trefoil.exists_negative`: the coloured
  differentials.
* `FurtherTheory.Trefoil.exists_universal`: the differential from colour two to colour one.
-/

open Module

namespace FurtherTheory.Trefoil

section Matching

variable {B C : Type*} (R : B → B → Prop)

/-- The linear map that takes every element to its partner, and those without partner to zero. -/
noncomputable def matchingMap : (B →₀ ℚ) →ₗ[ℚ] B →₀ ℚ :=
  open Classical in
  Finsupp.linearCombination ℚ fun b => if h : ∃ c, R b c then Finsupp.single h.choose 1 else 0

variable {R}

theorem matchingMap_single (hr : ∀ b c c', R b c → R b c' → c = c') {b c : B} (h : R b c) :
    matchingMap R (Finsupp.single b 1) = Finsupp.single c 1 := by
  have h' : ∃ c, R b c := ⟨c, h⟩
  simp [matchingMap, dif_pos h', hr b _ _ h'.choose_spec h]

theorem matchingMap_single_of_not {b : B} (h : ¬ ∃ c, R b c) :
    matchingMap R (Finsupp.single b 1) = 0 := by
  simp [matchingMap, dif_neg h]

/-- Its range is spanned by the partners. -/
theorem range_matchingMap (hr : ∀ b c c', R b c → R b c' → c = c') :
    LinearMap.range (matchingMap R) = Finsupp.supported ℚ ℚ {c | ∃ b, R b c} := by
  rw [matchingMap, Finsupp.range_linearCombination, Finsupp.supported_eq_span_single]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨b, rfl⟩
    dsimp only
    split_ifs with h
    · exact Submodule.subset_span ⟨_, ⟨b, h.choose_spec⟩, rfl⟩
    · exact zero_mem _
  · rintro _ ⟨c, ⟨b, h⟩, rfl⟩
    have h' : ∃ c, R b c := ⟨c, h⟩
    exact ⟨b, by simp [dif_pos h', hr b _ _ h'.choose_spec h]⟩

/-- The elements without partner are those left after removing the pairs. -/
theorem card_unmatched [Finite B] (hr : ∀ b c c', R b c → R b c' → c = c')
    (hl : ∀ b b' c, R b c → R b' c → b = b') (hn : ∀ b c d, R b c → ¬ R c d) :
    Nat.card B = Nat.card {b // (∀ c, ¬ R b c) ∧ ∀ c, ¬ R c b} + 2 * Nat.card {c // ∃ b, R b c} := by
  have e : {b // ∃ c, R b c} ≃ {c // ∃ b, R b c} :=
    { toFun := fun b => ⟨b.2.choose, b.1, b.2.choose_spec⟩
      invFun := fun c => ⟨c.2.choose, c.1, c.2.choose_spec⟩
      left_inv := fun b => Subtype.ext (hl _ _ _
        (⟨b.1, b.2.choose_spec⟩ : ∃ a, R a b.2.choose).choose_spec b.2.choose_spec)
      right_inv := fun c => Subtype.ext (hr _ _ _
        (⟨c.1, c.2.choose_spec⟩ : ∃ a, R c.2.choose a).choose_spec c.2.choose_spec) }
  have h : (Set.univ : Set B) = {b | (∀ c, ¬ R b c) ∧ ∀ c, ¬ R c b} ∪
      ({b | ∃ c, R b c} ∪ {c | ∃ b, R b c}) := by
    ext b
    by_cases h : ∃ c, R b c <;> by_cases h' : ∃ c, R c b <;> simp_all
  have h₁ : Disjoint {b | ∃ c, R b c} {c | ∃ b, R b c} :=
    Set.disjoint_left.2 fun b ⟨c, h⟩ ⟨a, h'⟩ => hn a b c h' h
  have h₂ : Disjoint {b | (∀ c, ¬ R b c) ∧ ∀ c, ¬ R c b} ({b | ∃ c, R b c} ∪ {c | ∃ b, R b c}) := by
    refine Set.disjoint_left.2 fun b hb => ?_
    rintro (⟨c, h⟩ | ⟨c, h⟩)
    exacts [hb.1 c h, hb.2 c h]
  rw [← Set.ncard_univ, h, Set.ncard_union_eq h₂, Set.ncard_union_eq h₁, two_mul]
  simp only [← Nat.card_coe_set_eq, Set.coe_ofPred, Nat.card_congr e]

/-- A matching that shifts degrees by `δ` gives a differential of degree `δ` whose homology is
spanned by the elements without partner. -/
theorem exists_matching_differential {ι : Type*} [Add ι] [Finite B] [Finite C]
    (hr : ∀ b c c', R b c → R b c' → c = c') (hl : ∀ b b' c, R b c → R b' c → b = b')
    (hn : ∀ b c d, R b c → ¬ R c d) (deg : B → ι) (δ : ι)
    (hδ : ∀ b c, R b c → deg c = deg b + δ)
    (hC : Nat.card {b // (∀ c, ¬ R b c) ∧ ∀ c, ¬ R c b} = Nat.card C) :
    ∃ d : (B →₀ ℚ) →ₗ[ℚ] B →₀ ℚ, (∀ x, (Finsupp.supported ℚ ℚ {b | deg b = x}).map d ≤
        Finsupp.supported ℚ ℚ {b | deg b = x + δ}) ∧ d ∘ₗ d = 0 ∧
      Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[ℚ]
        (C →₀ ℚ)) := by
  classical
  have hrange := range_matchingMap hr
  have hd : matchingMap R ∘ₗ matchingMap R = 0 := by
    refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
    by_cases h : ∃ c, R b c
    · obtain ⟨c, h⟩ := h
      simp [matchingMap_single hr h, matchingMap_single_of_not fun ⟨d, h'⟩ => hn _ _ _ h h']
    · simp [matchingMap_single_of_not h]
  refine ⟨matchingMap R, fun x => ?_, hd, ?_⟩
  · rw [Finsupp.supported_eq_span_single, Submodule.map_span_le]
    rintro _ ⟨b, rfl, rfl⟩
    by_cases h : ∃ c, R b c
    · obtain ⟨c, h⟩ := h
      rw [matchingMap_single hr h]
      exact Finsupp.single_mem_supported _ _ (hδ b c h)
    · rw [matchingMap_single_of_not h]
      exact zero_mem _
  · have hle : LinearMap.range (matchingMap R) ≤ LinearMap.ker (matchingMap R) :=
      LinearMap.range_le_ker_iff.2 hd
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    have h₁ := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range (matchingMap R)).submoduleOf (LinearMap.ker (matchingMap R)))
    have h₂ := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
    have h₃ := LinearMap.finrank_range_add_finrank_ker (matchingMap R)
    have h₄ : finrank ℚ (LinearMap.range (matchingMap R)) = Nat.card {c // ∃ b, R b c} := by
      rw [hrange, (Finsupp.supportedEquivFinsupp _).finrank_eq]
      have : Fintype ({c | ∃ b, R b c} : Set B) := Fintype.ofFinite _
      exact (finrank_finsupp_self ℚ).trans Nat.card_eq_fintype_card.symm
    have := Fintype.ofFinite B
    have := Fintype.ofFinite C
    have h₅ := card_unmatched hr hl hn
    rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card] at h₃ ⊢
    omega

end Matching

/-- A generator of the homology of colour `S^r`: a set of numbers below `r` and a word in two
letters, together of length `r`. -/
@[ext]
structure Generator (r : ℕ) where
  /-- The set. -/
  set : Finset ℕ
  /-- The word. -/
  word : List Bool
  lt {p : ℕ} : p ∈ set → p < r
  length_add : word.length + set.card = r

/-- The number of pairs of a letter `false` and a later letter `true`. -/
def inversions : List Bool → ℕ
  | [] => 0
  | true :: b => inversions b
  | false :: b => inversions b + b.count true

theorem inversions_replicate_append (i : ℕ) (b : List Bool) :
    inversions (List.replicate i false ++ b) = inversions b + i * b.count true := by
  induction i with
  | zero => simp
  | succ i ih => simp [List.replicate_succ, inversions, ih, add_mul, add_assoc, List.count_replicate]

variable {r k : ℕ}

namespace Generator

/-- The letters `true` and the numbers of the set together. -/
def height (x : Generator r) : ℕ :=
  x.set.card + x.word.count true

/-- The sum of the set and the inversions of the word. -/
def weight (x : Generator r) : ℕ :=
  ∑ p ∈ x.set, p + inversions x.word

/-- The degree `(a, Q, t_r, t_c)`. -/
def degree (x : Generator r) : ℤ × ℤ × ℤ × ℤ :=
  (-(2 * r + 2 * x.set.card), 2 * r - 4 * x.height + 2 * x.set.card, -(2 * x.height + x.set.card),
    -(2 * r * x.height + x.set.card + 2 * x.weight))

end Generator

section Count

/-- The set and the word of a generator; the set determines the length of the word. -/
def generatorEquiv (r : ℕ) :
    Generator r ≃ Σ s : {s : Finset ℕ // s ∈ (Finset.range r).powerset},
      List.Vector Bool (r - s.1.card) where
  toFun x := ⟨⟨x.set, Finset.mem_powerset.2 fun p hp => Finset.mem_range.2 (x.lt hp)⟩,
    ⟨x.word, Nat.eq_sub_of_add_eq x.length_add⟩⟩
  invFun y := ⟨y.1.1, y.2.1, fun hp => Finset.mem_range.1 (Finset.mem_powerset.1 y.1.2 hp), by
    have := Finset.card_le_card (Finset.mem_powerset.1 y.1.2)
    rw [Finset.card_range] at this
    have := y.2.2
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (r : ℕ) : Fintype (Generator r) :=
  Fintype.ofEquiv _ (generatorEquiv r).symm

/-- A sum over the generators is one over sets and words. -/
theorem sum_generator {M : Type*} [AddCommMonoid M] (r : ℕ) (F : Finset ℕ → List Bool → M) :
    ∑ x : Generator r, F x.set x.word =
      ∑ s ∈ (Finset.range r).powerset, ∑ w : List.Vector Bool (r - s.card), F s w.1 := by
  rw [← Equiv.sum_comp (generatorEquiv r).symm, Fintype.sum_sigma,
    ← Finset.sum_coe_sort (Finset.range r).powerset]
  rfl

/-- A sum over words splits by the first letter. -/
theorem sum_vector_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : List Bool → M) :
    ∑ w : List.Vector Bool (n + 1), F w.1 =
      ∑ w : List.Vector Bool n, F (true :: w.1) + ∑ w : List.Vector Bool n, F (false :: w.1) := by
  let e : List.Vector Bool (n + 1) ≃ Bool × List.Vector Bool n :=
    { toFun := fun w => (w.head, w.tail)
      invFun := fun x => x.1 ::ᵥ x.2
      left_inv := fun w => List.Vector.cons_head_tail w
      right_inv := fun x => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Words are counted by their letters `true`. -/
theorem sum_vector_pow {R : Type*} [CommSemiring R] (y : R) (n : ℕ) :
    ∑ w : List.Vector Bool n, y ^ w.1.count true = (1 + y) ^ n := by
  induction n with
  | zero =>
    have : Subsingleton (List.Vector Bool 0) := ⟨fun v w => v.eq_nil.trans w.eq_nil.symm⟩
    rw [Fintype.sum_subsingleton _ List.Vector.nil]
    exact (pow_zero y).trans (pow_zero _).symm
  | succ n ih =>
    rw [sum_vector_succ n fun w => y ^ w.count true]
    simp only [List.count_cons_self, pow_succ, ne_eq, Bool.false_eq_true, not_false_eq_true,
      List.count_cons_of_ne]
    rw [← Finset.sum_mul, ih]
    ring

/-- The generators are counted by their numbers and their letters `true`. -/
theorem sum_generator_pow {R : Type*} [CommSemiring R] (x y : R) (r : ℕ) :
    ∑ b : Generator r, x ^ b.set.card * y ^ b.word.count true = (1 + x + y) ^ r := by
  rw [sum_generator r fun s w => x ^ s.card * y ^ w.count true]
  simp only [← Finset.mul_sum, sum_vector_pow]
  have := Finset.sum_pow_mul_eq_add_pow x (1 + y) (Finset.range r)
  rw [Finset.card_range] at this
  rw [this]
  ring

/-- There are `3 ^ r` generators. -/
theorem card_generator (r : ℕ) : Nat.card (Generator r) = 3 ^ r := by
  simpa using sum_generator_pow (1 : ℕ) 1 r

end Count

section Pieces

/-- The part of degree `x` of the homology. -/
def piece (r : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : Submodule ℚ (Generator r →₀ ℚ) :=
  Finsupp.supported ℚ ℚ {b | b.degree = x}

/-- Its dimension is the number of generators of this degree. -/
theorem finrank_piece (r : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :
    finrank ℚ (piece r x) = Nat.card {b : Generator r // b.degree = x} := by
  have : Fintype ({b | b.degree = x} : Set (Generator r)) := Fintype.ofFinite _
  exact ((Finsupp.supportedEquivFinsupp _).finrank_eq.trans (finrank_finsupp_self ℚ)).trans
    Nat.card_eq_fintype_card.symm

/-- The homology is the direct sum of its pieces. -/
theorem isInternal_piece (r : ℕ) : DirectSum.IsInternal (piece r) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun x => ?_, eq_top_iff.2 fun f _ => ?_⟩
  · refine Disjoint.mono_right (iSup₂_le fun y hy =>
      Finsupp.supported_mono (t := {b : Generator r | b.degree ≠ x}) fun b hb => ?_)
      (Finsupp.disjoint_supported_supported (Set.disjoint_left.2 fun b hb hb' => hb' hb))
    exact fun h => hy ((show b.degree = y from hb).symm.trans h)
  · refine Finsupp.induction_linear f (zero_mem _) (fun _ _ => add_mem) fun b c => ?_
    exact Submodule.mem_iSup_of_mem b.degree (Finsupp.single_mem_supported _ _ rfl)

end Pieces

/-- The matching of the differential to the colour `k`: the first number from `k` on that lies in
the set moves into the word. -/
def Step (k : ℕ) (x y : Generator r) : Prop :=
  ∃ i c, k + i ∈ x.set ∧ (∀ j < i, k + j ∉ x.set) ∧ x.word = List.replicate i false ++ c ∧
    y.set = x.set.erase (k + i) ∧ y.word = List.replicate i false ++ true :: c

namespace Step

variable {x y z : Generator r}

theorem right_unique : Step k x y → Step k x z → y = z := by
  rintro ⟨i, c, hi, hj, hx, hs, hw⟩ ⟨i', c', hi', hj', hx', hs', hw'⟩
  obtain rfl : i = i' :=
    le_antisymm (not_lt.1 fun h => hj i' h hi') (not_lt.1 fun h => hj' i h hi)
  obtain rfl : c = c' := List.append_cancel_left (hx.symm.trans hx')
  exact Generator.ext (hs.trans hs'.symm) (hw.trans hw'.symm)

theorem replicate_append_inj {i i' : ℕ} {c c' : List Bool}
    (h : List.replicate i false ++ true :: c = List.replicate i' false ++ true :: c') :
    i = i' ∧ c = c' := by
  induction i generalizing i' with
  | zero => cases i' <;> simp_all [List.replicate_succ]
  | succ i ih =>
    cases i' with
    | zero => simp [List.replicate_succ] at h
    | succ i' =>
      obtain ⟨h, hc⟩ := ih (i' := i') (by simpa [List.replicate_succ] using h)
      exact ⟨congrArg _ h, hc⟩

theorem left_unique : Step k x z → Step k y z → x = y := by
  rintro ⟨i, c, hi, hj, hx, hs, hw⟩ ⟨i', c', hi', hj', hx', hs', hw'⟩
  obtain ⟨rfl, rfl⟩ := replicate_append_inj (hw.symm.trans hw')
  refine Generator.ext ?_ (hx.trans hx'.symm)
  rw [← Finset.insert_erase hi, ← Finset.insert_erase hi', ← hs, ← hs']

theorem not_step : Step k x y → ¬ Step k y z := by
  rintro ⟨i, c, hi, hj, hx, hs, hw⟩ ⟨i', c', hi', hj', hx', -, -⟩
  rw [hs, Finset.mem_erase] at hi'
  have h1 : i ≤ i' := not_lt.1 fun h => hj i' h hi'.2
  have h2 : i < i' := lt_of_le_of_ne h1 fun h => hi'.1 (by rw [h])
  have := congrArg (fun l => l[i]?) (hw.symm.trans hx')
  simp [List.getElem?_append, h2] at this

/-- The partner has one number less, as many letters and numbers together, and weight less by
`k`. -/
theorem values (h : Step k x y) :
    x.set.card = y.set.card + 1 ∧ y.height = x.height ∧ x.weight = y.weight + k := by
  obtain ⟨i, c, hi, -, hx, hs, hw⟩ := h
  have hcard : x.set.card = y.set.card + 1 := by
    rw [hs, Finset.card_erase_of_mem hi, Nat.sub_add_cancel (Finset.card_pos.2 ⟨_, hi⟩)]
  refine ⟨hcard, ?_, ?_⟩
  · simp only [Generator.height, hcard, hx, hw, List.count_append, List.count_cons_self]
    ring
  · simp only [Generator.weight, hx, hw, inversions_replicate_append, hs,
      ← Finset.add_sum_erase _ _ hi, List.count_cons_self, inversions]
    ring

end Step

/-- The generators without partner are those whose numbers lie below `k` and whose word begins with
`r - k` letters `false`. -/
theorem unmatched_iff (hk : k ≤ r) {x : Generator r} :
    ((∀ y, ¬ Step k x y) ∧ ∀ y, ¬ Step k y x) ↔
      (∀ p ∈ x.set, p < k) ∧ ∃ c, x.word = List.replicate (r - k) false ++ c := by
  constructor
  · rintro ⟨h1, h2⟩
    -- the leading letters `false`
    obtain ⟨i, c, hw, hc⟩ : ∃ i c, x.word = List.replicate i false ++ c ∧ c.head? ≠ some false := by
      generalize x.word = b
      induction b with
      | nil => exact ⟨0, [], rfl, by simp⟩
      | cons a b ih =>
        cases a with
        | true => exact ⟨0, true :: b, rfl, by simp⟩
        | false =>
          obtain ⟨i, c, rfl, hc⟩ := ih
          exact ⟨i + 1, c, rfl, hc⟩
    have hset : ∀ i' ≤ i, k + i' < r → k + i' ∉ x.set := by
      intro i'
      induction i' using Nat.strong_induction_on with
      | _ i' ih =>
        intro hi' hr hmem
        refine h1 ⟨x.set.erase (k + i'), List.replicate i' false ++ true ::
          (List.replicate (i - i') false ++ c), fun hp => x.lt (Finset.mem_of_mem_erase hp), ?_⟩
          ⟨i', _, hmem, fun j hj => ih j hj (by omega) (by omega), ?_, rfl, rfl⟩
        · have := x.length_add
          rw [hw] at this
          rw [Finset.card_erase_of_mem hmem]
          have := Finset.card_pos.2 ⟨_, hmem⟩
          simp only [List.length_append, List.length_replicate, List.length_cons] at *
          omega
        · rw [hw, ← List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hi']
    have hi : r - k ≤ i := by
      by_contra! hlt
      have hcard : x.set.card ≤ r - (i + 1) := by
        have : x.set ⊆ (Finset.range r) \ (Finset.Ico k (k + i + 1)) := fun p hp => by
          have := x.lt hp
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and, not_lt]
          refine ⟨by omega, fun hkp => ?_⟩
          by_contra! hpi
          exact hset (p - k) (by omega) (by omega) (by rwa [Nat.add_sub_cancel' hkp])
        refine (Finset.card_le_card this).trans ?_
        rw [Finset.card_sdiff_of_subset]
        · simp
          omega
        · intro p
          simp
          omega
      have hlen := x.length_add
      rw [hw] at hlen
      obtain ⟨c, rfl⟩ : ∃ c', c = true :: c' := by
        cases c with
        | nil => simp at hlen; omega
        | cons a c => cases a <;> simp_all
      refine h2 ⟨insert (k + i) x.set, List.replicate i false ++ c, fun hp => ?_, ?_⟩
        ⟨i, c, Finset.mem_insert_self _ _, fun j hj => ?_, rfl, ?_, hw⟩
      · obtain rfl | hp := Finset.mem_insert.1 hp
        · omega
        · exact x.lt hp
      · rw [Finset.card_insert_of_notMem (hset i le_rfl (by omega))]
        simp at *
        omega
      · rw [Finset.mem_insert]
        exact not_or_intro (by omega) (hset j hj.le (by omega))
      · rw [Finset.erase_insert (hset i le_rfl (by omega))]
    refine ⟨fun p hp => ?_, List.replicate (i - (r - k)) false ++ c, ?_⟩
    · by_contra! hkp
      have := x.lt hp
      exact hset (p - k) (by omega) (by omega) (by rwa [Nat.add_sub_cancel' hkp])
    · rw [hw, ← List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' hi]
  · rintro ⟨h1, c, hc⟩
    refine ⟨fun y h => ?_, fun y h => ?_⟩
    · obtain ⟨i, _, hi, -⟩ := h
      exact absurd (h1 _ hi) (by omega)
    · obtain ⟨i, c', hi, -, -, hs, hw⟩ := h
      have hr := y.lt hi
      have := congrArg (fun l => l[i]?) (hw.symm.trans hc)
      simp [List.getElem?_append, show i < r - k by omega] at this

/-- They are the generators of colour `S^k`. -/
theorem card_unmatched_step (hk : k ≤ r) :
    Nat.card {x : Generator r // (∀ y, ¬ Step k x y) ∧ ∀ y, ¬ Step k y x} =
      Nat.card (Generator k) := by
  refine (Nat.card_congr (Equiv.ofBijective (fun x : Generator k =>
    (⟨⟨x.set, List.replicate (r - k) false ++ x.word, fun hp => (x.lt hp).trans_le hk, ?_⟩,
      (unmatched_iff hk).2 ⟨fun p hp => x.lt hp, x.word, rfl⟩⟩ :
      {x : Generator r // (∀ y, ¬ Step k x y) ∧ ∀ y, ¬ Step k y x})) ⟨fun x y h => ?_, ?_⟩)).symm
  · have := x.length_add
    rw [List.length_append, List.length_replicate]
    omega
  · have h := congrArg Subtype.val h
    simp only [Generator.mk.injEq, List.append_cancel_left_eq] at h
    exact Generator.ext h.1 h.2
  · rintro ⟨x, hx⟩
    obtain ⟨h, c, hc⟩ := (unmatched_iff hk).1 hx
    refine ⟨⟨x.set, c, fun hp => h _ hp, ?_⟩, Subtype.ext (Generator.ext rfl hc.symm)⟩
    have := x.length_add
    rw [hc, List.length_append, List.length_replicate] at this
    omega

/-- The positive coloured differentials. -/
theorem exists_positive (r : ℕ) (k : Fin r) :
    ∃ d : (Generator r →₀ ℚ) →ₗ[ℚ] Generator r →₀ ℚ,
      (∀ x, (piece r x).map d ≤ piece r (x + (-2, 2, -1, -1 - 2 * ((k : ℕ) : ℤ)))) ∧ d ∘ₗ d = 0 ∧
        Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[ℚ]
          (Generator k →₀ ℚ)) := by
  refine exists_matching_differential (R := fun x y => Step k y x) (fun _ _ _ => Step.left_unique)
    (fun _ _ _ => Step.right_unique) (fun _ _ _ h h' => h'.not_step h) Generator.degree _
    (fun x y h => ?_) ?_
  · obtain ⟨h₁, h₂, h₃⟩ := h.values
    simp only [Generator.degree, h₁, h₂, h₃, Prod.mk_add_mk, Prod.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => and_comm)).trans
      (card_unmatched_step k.2.le)

section Flip

theorem inversions_append (b c : List Bool) :
    inversions (b ++ c) = inversions b + inversions c + b.count false * c.count true := by
  induction b with
  | nil => simp [inversions]
  | cons a b ih =>
    cases a with
    | true => simp [inversions, ih]
    | false =>
      simp [inversions, ih]
      ring

theorem count_map_not (b : List Bool) (a : Bool) : (b.map not).count a = b.count !a := by
  induction b with
  | nil => rfl
  | cons a' b ih => cases a <;> cases a' <;> simp [ih]

/-- Reading a word backwards with exchanged letters keeps the inversions. -/
theorem inversions_reverse_not (b : List Bool) : inversions (b.map not).reverse = inversions b := by
  induction b with
  | nil => rfl
  | cons a b ih => cases a <;> simp [inversions_append, ih, inversions, count_map_not]

namespace Generator

/-- The generator whose word is read backwards with exchanged letters. -/
def flip (x : Generator r) : Generator r where
  set := x.set
  word := (x.word.map not).reverse
  lt := x.lt
  length_add := by simpa using x.length_add

theorem flip_flip (x : Generator r) : x.flip.flip = x := by
  ext <;> simp [flip]

theorem height_flip (x : Generator r) : x.flip.height + x.height = r + x.set.card := by
  have h := x.length_add
  have h' : x.word.count true + x.word.count false = x.word.length := by
    generalize x.word = b
    induction b with
    | nil => rfl
    | cons a b ih => cases a <;> simp <;> omega
  simp only [height, flip, List.count_reverse, count_map_not, Bool.not_true]
  omega

theorem weight_flip (x : Generator r) : x.flip.weight = x.weight := by
  simp [weight, flip, inversions_reverse_not]

end Generator

/-- The negative coloured differentials. -/
theorem exists_negative (r : ℕ) (k : Fin r) :
    ∃ d : (Generator r →₀ ℚ) →ₗ[ℚ] Generator r →₀ ℚ,
      (∀ x, (piece r x).map d ≤ piece r (x + (-2, -2, -3, -1 - 2 * r - 2 * ((k : ℕ) : ℤ)))) ∧
        d ∘ₗ d = 0 ∧
        Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[ℚ]
          (Generator k →₀ ℚ)) := by
  have hi : Function.Injective (Generator.flip (r := r)) := fun x y h => by
    rw [← x.flip_flip, h, y.flip_flip]
  refine exists_matching_differential (R := fun x y => Step k y.flip x.flip)
    (fun x _ _ h h' => hi (Step.left_unique (z := x.flip) h h'))
    (fun _ _ z h h' => hi (Step.right_unique (x := z.flip) h h'))
    (fun _ _ _ h h' => h'.not_step h) Generator.degree _ (fun x y h => ?_) ?_
  · obtain ⟨h₁, h₂, h₃⟩ := h.values
    have h₄ : y.height = x.height + 1 := by
      have := x.height_flip
      have := y.height_flip
      have : y.set.card = x.set.card + 1 := h₁
      omega
    rw [y.weight_flip, x.weight_flip] at h₃
    simp only [Generator.degree, show y.set.card = x.set.card + 1 from h₁, h₃, h₄, Prod.mk_add_mk,
      Prod.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · refine (Nat.card_congr (Equiv.subtypeEquiv ⟨_, _, Generator.flip_flip, Generator.flip_flip⟩
      fun x => ?_)).trans (card_unmatched_step k.2.le)
    refine ⟨fun h => ⟨fun y => ?_, fun y => ?_⟩, fun h => ⟨fun y => h.2 _, fun y => h.1 _⟩⟩
    · have := h.2 y.flip
      rwa [y.flip_flip] at this
    · have := h.1 y.flip
      rwa [y.flip_flip] at this

end Flip

section Universal

/-- Nothing but the weight changes, which grows by one. -/
def Shift (x y : Finset ℕ × List Bool) : Prop :=
  y.1.card = x.1.card ∧ y.2.count true = x.2.count true ∧
    ∑ p ∈ y.1, p + inversions y.2 = ∑ p ∈ x.1, p + inversions x.2 + 1

instance (x y : Finset ℕ × List Bool) : Decidable (Shift x y) := by
  unfold Shift
  infer_instance

/-- The generators of colour two. -/
def pairs : Finset (Finset ℕ × List Bool) :=
  {({0, 1}, []), ({0}, [false]), ({0}, [true]), ({1}, [false]), ({1}, [true]), (∅, [false, false]),
    (∅, [false, true]), (∅, [true, false]), (∅, [true, true])}

theorem shift_pairs : ∀ x ∈ pairs, ∀ y ∈ pairs, ∀ z ∈ pairs, (Shift x y → Shift x z → y = z) ∧
    (Shift x z → Shift y z → x = y) ∧ (Shift x y → ¬ Shift y z) := by
  decide +kernel

theorem word_mem : ∀ w : List Bool, w.length ≤ 2 → w ∈ ({[], [false], [true], [false, false],
    [false, true], [true, false], [true, true]} : Finset (List Bool))
  | [], _ => by decide
  | [a], _ => by cases a <;> decide
  | [a, b], _ => by cases a <;> cases b <;> decide
  | _ :: _ :: _ :: _, h => by simp at h

theorem pair_mem (x : Generator 2) : (x.set, x.word) ∈ pairs := by
  have hl := x.length_add
  have hs : x.set ∈ (Finset.range 2).powerset :=
    Finset.mem_powerset.2 fun p hp => Finset.mem_range.2 (x.lt hp)
  have hw := word_mem x.word (by omega)
  generalize x.set = s at *
  generalize x.word = w at *
  rw [show (Finset.range 2).powerset = {∅, {0}, {1}, {0, 1}} by decide] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hw
  rcases hs with rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | simp at hl

theorem exists_generator : ∀ p ∈ pairs, ∃ x : Generator 2, (x.set, x.word) = p := by
  intro p hp
  have h : ∀ p ∈ pairs, (∀ i ∈ p.1, i < 2) ∧ p.2.length + p.1.card = 2 := by decide
  exact ⟨⟨p.1, p.2, fun hi => (h p hp).1 _ hi, (h p hp).2⟩, rfl⟩

theorem pair_injective : Function.Injective fun x : Generator 2 => (x.set, x.word) := fun _ _ h =>
  Generator.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

/-- Three generators of colour two have no partner. -/
theorem card_unshifted : Nat.card {x : Generator 2 //
    (∀ y : Generator 2, ¬ Shift (y.set, y.word) (x.set, x.word)) ∧
      ∀ y : Generator 2, ¬ Shift (x.set, x.word) (y.set, y.word)} = 3 := by
  have e : {x : Generator 2 // (∀ y : Generator 2, ¬ Shift (y.set, y.word) (x.set, x.word)) ∧
      ∀ y : Generator 2, ¬ Shift (x.set, x.word) (y.set, y.word)} ≃
        {p // p ∈ pairs.filter fun p => (∀ q ∈ pairs, ¬ Shift q p) ∧ ∀ q ∈ pairs, ¬ Shift p q} :=
    Equiv.ofBijective (fun x => ⟨(x.1.set, x.1.word), Finset.mem_filter.2 ⟨pair_mem _,
      fun q hq => by obtain ⟨y, rfl⟩ := exists_generator q hq; exact x.2.1 y,
      fun q hq => by obtain ⟨y, rfl⟩ := exists_generator q hq; exact x.2.2 y⟩⟩)
      ⟨fun x y h => Subtype.ext (pair_injective (congrArg Subtype.val h)), fun p => by
        obtain ⟨hp, h₁, h₂⟩ := Finset.mem_filter.1 p.2
        obtain ⟨x, hx⟩ := exists_generator _ hp
        exact ⟨⟨x, fun y => hx ▸ h₁ _ (pair_mem y), fun y => hx ▸ h₂ _ (pair_mem y)⟩,
          Subtype.ext hx⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide +kernel

/-- The differential from colour two to colour one. -/
theorem exists_universal :
    ∃ d : (Generator 2 →₀ ℚ) →ₗ[ℚ] Generator 2 →₀ ℚ,
      (∀ x, (piece 2 x).map d ≤ piece 2 (x + (0, 0, 0, 2))) ∧ d ∘ₗ d = 0 ∧
        Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃ₗ[ℚ]
          (Generator 1 →₀ ℚ)) := by
  refine exists_matching_differential
    (R := fun x y => Shift (y.set, y.word) (x.set, x.word))
    (fun x y z h h' => pair_injective ((shift_pairs _ (pair_mem y) _ (pair_mem z) _
      (pair_mem x)).2.1 h h'))
    (fun x y z h h' => pair_injective ((shift_pairs _ (pair_mem z) _ (pair_mem x) _
      (pair_mem y)).1 h h'))
    (fun x y z h h' => (shift_pairs _ (pair_mem z) _ (pair_mem y) _ (pair_mem x)).2.2 h' h)
    Generator.degree _ (fun x y h => ?_) ?_
  · obtain ⟨h₁, h₂, h₃⟩ := h
    have h₃ : x.weight = y.weight + 1 := h₃
    simp only at h₁ h₂
    simp only [Generator.degree, Generator.height, h₁, h₂, h₃, Prod.mk_add_mk, Prod.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rw [card_unshifted, card_generator, pow_one]

end Universal

end FurtherTheory.Trefoil
