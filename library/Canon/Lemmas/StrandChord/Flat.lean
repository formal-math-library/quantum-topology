/-
Combinations of chords with coefficients that satisfy Arnold's relation commute.
-/
import Canon.Lemmas.StrandChord.Chords
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Flatness in the algebra of chord diagrams

In the algebra of chord diagrams on strands the chords `t i j` between two strands commute when
their pairs of strands are disjoint and satisfy the four-term relation
`[t i j, t i k + t j k] = 0`.  So two combinations `∑ a i j • t i j` and `∑ b i j • t i j` commute
as soon as the coefficients satisfy Arnold's relation
`a i j * b j k - b i j * a j k + (a j k * b k i - b j k * a k i) + (a k i * b i j - b k i * a i j)
= 0` on every triple of strands.  The coefficients of `d log (z i - z j)` in two variables
satisfy it; this is the flatness of the Knizhnik–Zamolodchikov connection at a point.

* `StrandChord.sum_offDiag_mul_comm`: the statement for abstract generators.
* `StrandChord.ChordAlgebra.commute_sum_chord`, `StrandChord.ChordAlgebra.commute_sum_chord_lt`:
  for the chords, over all ordered pairs and over the increasing pairs of a set of strands.
* `StrandChord.arnold_relation`: Arnold's relation for the coefficients of `d log (z i - z j)`.
* `StrandChord.ChordAlgebra.commute_sum_dlog`: the two combinations with these coefficients
  commute.
-/

open Finset

namespace StrandChord

section Abstract

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The commutator of a generator with the star of generators at a new point. -/
theorem comm_sum_star (T : ι → ι → A)
    (hcomm : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      T i j * T k l = T k l * T i j)
    (S : Finset ι) {s : ι} (hs : s ∉ S) (c : ι → R) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) :
    T i j * (∑ k ∈ S, c k • T s k) - (∑ k ∈ S, c k • T s k) * T i j =
      c i • (T i j * T s i - T s i * T i j) + c j • (T i j * T s j - T s j * T i j) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  refine Finset.sum_eq_add_of_mem i j hi hj hij fun k hk hne => ?_
  have hsk : s ≠ k := fun h => hs (h ▸ hk)
  have hsi : i ≠ s := fun h => hs (h ▸ hi)
  have hsj : j ≠ s := fun h => hs (h ▸ hj)
  rw [hcomm i j s k hij hsk hsi (Ne.symm hne.1) hsj (Ne.symm hne.2), sub_self, smul_zero]

/-- A sum over the pairs of different elements of a set, with the pairs reversed. -/
theorem sum_offDiag_swap {M : Type*} [AddCommMonoid M] (f : ι × ι → M) (S : Finset ι) :
    ∑ p ∈ S.offDiag, f p = ∑ p ∈ S.offDiag, f p.swap := by
  refine Finset.sum_equiv (Equiv.prodComm ι ι) (fun p => ?_) fun p _ => ?_
  · rw [Finset.mem_offDiag, Finset.mem_offDiag]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, Ne.symm h3⟩⟩
  · rfl

variable [DecidableEq ι]

/-- The commutator of two stars of generators at one point, as a sum over the pairs of
different end points. -/
theorem comm_star_star (T : ι → ι → A) (S : Finset ι) (s : ι) (c d : ι → R) :
    (∑ j ∈ S, c j • T s j) * (∑ k ∈ S, d k • T s k) -
        (∑ k ∈ S, d k • T s k) * (∑ j ∈ S, c j • T s j) =
      ∑ p ∈ S.offDiag, (c p.1 * d p.2) • (T s p.1 * T s p.2 - T s p.2 * T s p.1) := by
  have h1 : (∑ j ∈ S, c j • T s j) * (∑ k ∈ S, d k • T s k) =
      ∑ p ∈ S ×ˢ S, (c p.1 * d p.2) • (T s p.1 * T s p.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    simp only [smul_mul_smul_comm]
  have h2 : (∑ k ∈ S, d k • T s k) * (∑ j ∈ S, c j • T s j) =
      ∑ p ∈ S ×ˢ S, (c p.1 * d p.2) • (T s p.2 * T s p.1) := by
    rw [Finset.sum_mul_sum, Finset.sum_product_right]
    simp only [smul_mul_smul_comm, mul_comm (d _) (c _)]
  rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag S)]
  simp only [← smul_sub]
  rw [Finset.sum_eq_zero, zero_add]
  intro p hp
  rw [(Finset.mem_diag.mp hp).2, sub_self, smul_zero]

/-- A sum over the pairs of different elements of a set with a new element. -/
theorem sum_offDiag_insert {M : Type*} [AddCommMonoid M] (f : ι × ι → M) {s : ι}
    {S : Finset ι} (hs : s ∉ S) :
    ∑ p ∈ (insert s S).offDiag, f p =
      ∑ p ∈ S.offDiag, f p + ∑ j ∈ S, f (s, j) + ∑ j ∈ S, f (j, s) := by
  rw [Finset.offDiag_insert hs, Finset.sum_union, Finset.sum_union, Finset.sum_product,
    Finset.sum_singleton, Finset.sum_product_right, Finset.sum_singleton]
  · rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_offDiag] at hp
    rw [Finset.mem_product, Finset.mem_singleton] at hq
    exact hs (hq.1 ▸ hp.1)
  · rw [Finset.disjoint_left]
    intro p hp hq
    rw [Finset.mem_product, Finset.mem_singleton] at hq
    rw [Finset.mem_union, Finset.mem_offDiag, Finset.mem_product, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · exact hs (hq.2 ▸ hp.2.1)
    · exact hs (hp.1 ▸ hq.1)

/-- Two combinations of generators `T i j`, indexed by the pairs of different elements of a
set, commute when the generators are symmetric, commute on disjoint pairs and satisfy the
four-term relation on triples, and the coefficients are symmetric and satisfy Arnold's
relation on the triples of the set. -/
theorem sum_offDiag_mul_comm (T : ι → ι → A) (hsym : ∀ i j, T i j = T j i)
    (hcomm : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      T i j * T k l = T k l * T i j)
    (h4T : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j * (T i k + T j k) = (T i k + T j k) * T i j)
    (a b : ι → ι → R) (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i)
    (S : Finset ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → i ≠ k →
      a i j * b j k - b i j * a j k + (a j k * b k i - b j k * a k i) +
        (a k i * b i j - b k i * a i j) = 0) :
    (∑ p ∈ S.offDiag, a p.1 p.2 • T p.1 p.2) * (∑ p ∈ S.offDiag, b p.1 p.2 • T p.1 p.2) =
      (∑ p ∈ S.offDiag, b p.1 p.2 • T p.1 p.2) * (∑ p ∈ S.offDiag, a p.1 p.2 • T p.1 p.2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    have ih' := ih fun i hi j hj k hk => h i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have hA : ∑ p ∈ (insert s S).offDiag, a p.1 p.2 • T p.1 p.2 =
        ∑ p ∈ S.offDiag, a p.1 p.2 • T p.1 p.2 + ∑ j ∈ S, a s j • T s j +
          ∑ j ∈ S, a s j • T s j := by
      rw [sum_offDiag_insert _ hs]
      simp only [ha _ s, hsym _ s]
    have hB : ∑ p ∈ (insert s S).offDiag, b p.1 p.2 • T p.1 p.2 =
        ∑ p ∈ S.offDiag, b p.1 p.2 • T p.1 p.2 + ∑ j ∈ S, b s j • T s j +
          ∑ j ∈ S, b s j • T s j := by
      rw [sum_offDiag_insert _ hs]
      simp only [hb _ s, hsym _ s]
    rw [hA, hB]
    set As := ∑ p ∈ S.offDiag, a p.1 p.2 • T p.1 p.2 with hAs
    set Bs := ∑ p ∈ S.offDiag, b p.1 p.2 • T p.1 p.2 with hBs
    set X := ∑ j ∈ S, a s j • T s j with hX
    set Y := ∑ j ∈ S, b s j • T s j with hY
    -- the mixed terms
    have hAY : As * Y - Y * As = ∑ p ∈ S.offDiag, a p.1 p.2 •
        (b s p.1 • (T p.1 p.2 * T s p.1 - T s p.1 * T p.1 p.2) +
          b s p.2 • (T p.1 p.2 * T s p.2 - T s p.2 * T p.1 p.2)) := by
      rw [hAs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_offDiag] at hp
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
        comm_sum_star T hcomm S hs (b s) hp.1 hp.2.1 hp.2.2]
    have hBX : Bs * X - X * Bs = ∑ p ∈ S.offDiag, b p.1 p.2 •
        (a s p.1 • (T p.1 p.2 * T s p.1 - T s p.1 * T p.1 p.2) +
          a s p.2 • (T p.1 p.2 * T s p.2 - T s p.2 * T p.1 p.2)) := by
      rw [hBs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_offDiag] at hp
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
        comm_sum_star T hcomm S hs (a s) hp.1 hp.2.1 hp.2.2]
    have hXY := comm_star_star T S s (a s) (b s)
    have hXY' : X * Y - Y * X = ∑ p ∈ S.offDiag,
        (a s p.2 * b s p.1) • (T s p.2 * T s p.1 - T s p.1 * T s p.2) := by
      rw [hXY, sum_offDiag_swap]
      rfl
    have key : As * Y - Y * As - (Bs * X - X * Bs) + (X * Y - Y * X) + (X * Y - Y * X) = 0 := by
      nth_rewrite 2 [hXY']
      rw [hAY, hBX, hXY, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨i, j⟩ := p
      rw [Finset.mem_offDiag] at hp
      obtain ⟨hi, hj, hij⟩ := hp
      have hsi : s ≠ i := fun e => hs (e ▸ hi)
      have hsj : s ≠ j := fun e => hs (e ▸ hj)
      show a i j • (b s i • (T i j * T s i - T s i * T i j) +
          b s j • (T i j * T s j - T s j * T i j)) -
          b i j • (a s i • (T i j * T s i - T s i * T i j) +
            a s j • (T i j * T s j - T s j * T i j)) +
          (a s i * b s j) • (T s i * T s j - T s j * T s i) +
          (a s j * b s i) • (T s j * T s i - T s i * T s j) = 0
      have e1 : T i j * T s j - T s j * T i j = -(T i j * T s i - T s i * T i j) := by
        have := h4T i j s hij hsi.symm hsj.symm
        rw [hsym i s, hsym j s] at this
        have e : T i j * T s j - T s j * T i j + (T i j * T s i - T s i * T i j) =
            T i j * (T s i + T s j) - (T s i + T s j) * T i j := by noncomm_ring
        rw [eq_neg_iff_add_eq_zero, e, this, sub_self]
      have e2 : T s i * T s j - T s j * T s i = T i j * T s i - T s i * T i j := by
        have := h4T s i j hsi hsj hij
        have e : T s i * T s j - T s j * T s i - (T i j * T s i - T s i * T i j) =
            T s i * (T s j + T i j) - (T s j + T i j) * T s i := by noncomm_ring
        rw [← sub_eq_zero, e, this, sub_self]
      have e3 : T s j * T s i - T s i * T s j = -(T i j * T s i - T s i * T i j) := by
        rw [← e2]
        noncomm_ring
      rw [e1, e2, e3]
      have hc : a i j * b s i - a i j * b s j - b i j * a s i + b i j * a s j + a s i * b s j -
          a s j * b s i = 0 := by
        have := h s (Finset.mem_insert_self s S) i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hsi hij hsj
        rw [ha j s, hb j s] at this
        linear_combination -this
      calc a i j • (b s i • (T i j * T s i - T s i * T i j) +
              b s j • -(T i j * T s i - T s i * T i j)) -
            b i j • (a s i • (T i j * T s i - T s i * T i j) +
              a s j • -(T i j * T s i - T s i * T i j)) +
            (a s i * b s j) • (T i j * T s i - T s i * T i j) +
            (a s j * b s i) • -(T i j * T s i - T s i * T i j)
          = (a i j * b s i - a i j * b s j - b i j * a s i + b i j * a s j + a s i * b s j -
              a s j * b s i) • (T i j * T s i - T s i * T i j) := by module
        _ = 0 := by rw [hc, zero_smul]
    have expand : (As + X + X) * (Bs + Y + Y) - (Bs + Y + Y) * (As + X + X) =
        (As * Bs - Bs * As) +
          (As * Y - Y * As - (Bs * X - X * Bs) + (X * Y - Y * X) + (X * Y - Y * X)) +
          (As * Y - Y * As - (Bs * X - X * Bs) + (X * Y - Y * X) + (X * Y - Y * X)) := by
      noncomm_ring
    rw [← sub_eq_zero, expand, key, ih', sub_self, add_zero, add_zero]

end Abstract

/-- Arnold's relation for the coefficients of `d log (z i - z j)` in two variables: `p` and `q`
are the two partial derivatives of `z`. -/
theorem arnold_relation {K ι : Type*} [Field K] (z p q : ι → K) {i j k : ι} (hij : z i ≠ z j)
    (hjk : z j ≠ z k) (hik : z i ≠ z k) :
    (p i - p j) / (z i - z j) * ((q j - q k) / (z j - z k)) -
          (q i - q j) / (z i - z j) * ((p j - p k) / (z j - z k)) +
        ((p j - p k) / (z j - z k) * ((q k - q i) / (z k - z i)) -
          (q j - q k) / (z j - z k) * ((p k - p i) / (z k - z i))) +
      ((p k - p i) / (z k - z i) * ((q i - q j) / (z i - z j)) -
        (q k - q i) / (z k - z i) * ((p i - p j) / (z i - z j))) = 0 := by
  have h1 : z i - z j ≠ 0 := sub_ne_zero.mpr hij
  have h2 : z j - z k ≠ 0 := sub_ne_zero.mpr hjk
  have h3 : z k - z i ≠ 0 := sub_ne_zero.mpr (Ne.symm hik)
  field_simp
  ring

namespace ChordAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- Two combinations of the chords between the strands of a set commute when their coefficients
are symmetric and satisfy Arnold's relation on the triples of strands of the set. -/
theorem commute_sum_chord (S : Finset ι) (a b : ι → ι → R) (ha : ∀ i j, a i j = a j i)
    (hb : ∀ i j, b i j = b j i)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → i ≠ k →
      a i j * b j k - b i j * a j k + (a j k * b k i - b j k * a k i) +
        (a k i * b i j - b k i * a i j) = 0) :
    Commute (∑ p ∈ S.offDiag, a p.1 p.2 • of R ι (Diagram.chord p.1 p.2))
      (∑ p ∈ S.offDiag, b p.1 p.2 • of R ι (Diagram.chord p.1 p.2)) := by
  refine sum_offDiag_mul_comm (fun i j => of R ι (Diagram.chord i j)) (fun i j => ?_)
    (fun i j k l hij hkl hik hil hjk hjl => of_chord_mul_comm hij hkl hik hil hjk hjl)
    (fun i j k hij hik hjk => of_chord_mul_add hij hik hjk) a b ha hb S h
  by_cases hij : i = j
  · rw [hij]
  · show of R ι (Diagram.chord i j) = of R ι (Diagram.chord j i)
    rw [Diagram.chord_comm hij]

/-- Two combinations of the chords between the increasing pairs of strands of a set commute
when their coefficients are symmetric and satisfy Arnold's relation on the triples of strands of
the set, over a ring in which `2` is invertible. -/
theorem commute_sum_chord_lt [LinearOrder ι] (h2 : IsUnit (2 : R)) (S : Finset ι)
    (a b : ι → ι → R) (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → i ≠ k →
      a i j * b j k - b i j * a j k + (a j k * b k i - b j k * a k i) +
        (a k i * b i j - b k i * a i j) = 0) :
    Commute (∑ p ∈ S.offDiag with p.1 < p.2, a p.1 p.2 • of R ι (Diagram.chord p.1 p.2))
      (∑ p ∈ S.offDiag with p.1 < p.2, b p.1 p.2 • of R ι (Diagram.chord p.1 p.2)) := by
  have hsplit : ∀ c : ι → ι → R, (∀ i j, c i j = c j i) →
      ∑ p ∈ S.offDiag, c p.1 p.2 • of R ι (Diagram.chord p.1 p.2) =
        (2 : R) • ∑ p ∈ S.offDiag with p.1 < p.2, c p.1 p.2 • of R ι (Diagram.chord p.1 p.2) := by
    intro c hc
    rw [← Finset.sum_filter_add_sum_filter_not S.offDiag (fun p => p.1 < p.2), two_smul]
    congr 1
    refine Finset.sum_equiv (Equiv.prodComm ι ι) (fun p => ?_) fun p hp => ?_
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap, not_lt]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h2, h1, Ne.symm h3⟩, lt_of_le_of_ne h4 (Ne.symm h3)⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h2, h1, Ne.symm h3⟩, h4.le⟩
    · have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
      show c p.1 p.2 • of R ι (Diagram.chord p.1 p.2) = c p.2 p.1 • of R ι (Diagram.chord p.2 p.1)
      rw [hc p.1 p.2, Diagram.chord_comm hne]
  have hc := commute_sum_chord S a b ha hb h
  rw [hsplit a ha, hsplit b hb] at hc
  obtain ⟨u, hu⟩ := h2
  rw [← hu] at hc
  have := (hc.smul_left u⁻¹).smul_right u⁻¹
  simpa only [← Units.smul_def, inv_smul_smul] using this

/-- Flatness at a point: the combinations of the chords between the increasing pairs of strands
of a set, with the coefficients of `d log (z i - z j)` in two variables, commute; `p` and `q`
are the two partial derivatives of the positions `z`, which are different on the set. -/
theorem commute_sum_dlog {K : Type*} [Field K] [NeZero (2 : K)] [LinearOrder ι] (S : Finset ι)
    (z p q : ι → K) (hz : Set.InjOn z S) :
    Commute
      (∑ e ∈ S.offDiag with e.1 < e.2,
        ((p e.1 - p e.2) / (z e.1 - z e.2)) • of K ι (Diagram.chord e.1 e.2))
      (∑ e ∈ S.offDiag with e.1 < e.2,
        ((q e.1 - q e.2) / (z e.1 - z e.2)) • of K ι (Diagram.chord e.1 e.2)) := by
  refine commute_sum_chord_lt (isUnit_iff_ne_zero.mpr (NeZero.ne 2)) S
    (fun i j => (p i - p j) / (z i - z j)) (fun i j => (q i - q j) / (z i - z j))
    (fun i j => ?_) (fun i j => ?_) fun i hi j hj k hk hij hjk hik => ?_
  · rw [← neg_sub (p j), ← neg_sub (z j), neg_div_neg_eq]
  · rw [← neg_sub (q j), ← neg_sub (z j), neg_div_neg_eq]
  · exact arnold_relation z p q (fun e => hij (hz hi hj e)) (fun e => hjk (hz hj hk e))
      fun e => hik (hz hi hk e)

end ChordAlgebra

end StrandChord
