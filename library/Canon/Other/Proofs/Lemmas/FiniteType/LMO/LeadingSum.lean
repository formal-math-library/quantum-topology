import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AbelianLinking
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingWord

/-!
# The value of the standard insertions of a matching

A pure braid whose only crossings link each ring with its meridian `a` times and the meridians of
a pair `b` times, with the Borromean braid inserted at each vertex on its three rings, has as
alternating sum a series with `2n` brackets, and `ι_n` of its closure is the graph of the matching
times a rational number that depends on `n`, `a` and `b` alone and times the factor of the slots.

## Main definitions

* `Canon.FiniteType.LMO.leadingWeight`: the rational number.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_sum_insertWord`.
-/

noncomputable section

namespace Canon.FiniteType

open StrandBlocks HorizontalChordAlgebra GradedCompletion _root_.Canon.FiniteType.Gluing
  BraidGroup CupTree

namespace CupTree

variable {n : ℕ}

/-- Leaving out every insertion between empty words leaves the empty word. -/
theorem insertWord_nil : ∀ {d : ℕ} (c : Fin d → BraidWord n),
    insertWord (fun _ => []) c (fun _ => true) = []
  | 0, _ => rfl
  | _ + 1, c => by simp [insertWord, insertWord_nil fun i => c i.succ]

/-- Leaving out every insertion after a word leaves the word. -/
theorem insertWord_cons_nil : ∀ {d : ℕ} (u : BraidWord n) (c : Fin d → BraidWord n),
    insertWord (Fin.cons u fun _ => []) c (fun _ => true) = u
  | 0, _, _ => rfl
  | _ + 1, u, c => by simp [insertWord, insertWord_nil]

end CupTree

namespace LMO

/-- `ι_n` of glued series that agree up to `2n + 1` brackets agree. -/
theorem iotaSeries_glue_eq_of_sub_mem {R : Type} [CommRing R] [Algebra ℚ R] {n m k : ℕ}
    {q : Fin k → List (Fin m × Bool)} (hq : IsGluing q) {y y' : ChordSeries R m}
    (h : y - y' ∈ bracketSeries R m (2 * n + 1)) :
    iotaSeries n (fun d => FramedChordSpace.glue hq (ChordSeries.component R m d y)) =
      iotaSeries n (fun d => FramedChordSpace.glue hq (ChordSeries.component R m d y')) := by
  rw [← sub_eq_zero, ← iotaSeries_glue_eq_zero hq (v := 2 * n + 1) (by omega) h]
  simp only [iotaSeries, map_sub, Finset.sum_sub_distrib]

/-- The coefficient of the product of chords that reaches the graph: `a` for each chord along a
ring, `b` for each along a pair, over the factorials of their numbers. -/
def leadingWeight (n : ℕ) (a b : ℤ) : ℚ :=
  (a : ℚ) ^ ((2 * n - 1) * (3 * (2 * n))) * (b : ℚ) ^ (3 * n) /
    ((2 * n - 1).factorial : ℚ) ^ (3 * (2 * n))

/-- The coefficient is not zero for non-zero linking numbers. -/
theorem leadingWeight_ne_zero (n : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    leadingWeight n a b ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 ha))
    (pow_ne_zero _ (Int.cast_ne_zero.2 hb)))
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))

variable {R : Type} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
  {n m k : ℕ} {pos : (Fin (2 * n) × Fin 3) × Bool → Fin m} (hpos : Function.Injective pos)
  {p : Equiv.Perm (Fin (2 * n) × Fin 3)} (hp : Function.Involutive p) (hne : ∀ s, p s ≠ s)
  {x : Fin k → Fin m} (hg : IsGluing (closureGluing 1 x))
  (e : Fin k ≃ (Fin (2 * n) × Fin 3) × Bool) (hx : ∀ c, x c = pos (e c))
  {a b : ℤ} {u : BraidWord m}
  (hcount : ∀ z, crossingCount (ofWord u) id z =
    if z ∈ Finset.univ.image (ringLink pos) then 2 * a
    else if z ∈ Finset.univ.image (pairLink pos p) then 2 * b else 0)
include hpos hp hne hg e hx hcount hΦ

/-- The reading of the series of the braid is the graph times the coefficient. -/
theorem tripodReading_component_placeValue (hn : 0 < n) {A : ℕ}
    (hA : A + 2 * (2 * n) = n + n * k) :
    tripodReading (bracketStrand pos) (legStrand pos 0) (legStrand pos 1) hg n
        (component A (placeValue Φ u)) =
      (algebraMap ℚ R (leadingWeight n a b) *
          slotFactor (-(2 * n : R)) (⟨0, by omega⟩ : Fin (2 * n)) ^ (3 * (2 * n))) •
        Ideal.Quotient.mk (degreeGTIdeal R n)
          (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  classical
  obtain ⟨l₀, hl₀, hX₀, hread⟩ :=
    tripodReading_prod_standard (R := R) hpos hp hg e hx hne hn hA
  set E := slotLinks pos p
  let w : Sym2 (Fin m) → ℚ := fun z =>
    if z ∈ Finset.univ.image (ringLink pos) then (a : ℚ) else (b : ℚ)
  let c : (Sym2 (Fin m) → ℕ) → ℚ := fun f =>
    (Nat.multinomial E f : ℚ) * (∏ z ∈ E, w z ^ f z) / A.factorial
  let L : (Sym2 (Fin m) → ℕ) → List (Fin m × Fin m) := fun f =>
    if f = standardDegree pos p then l₀ else E.toList.flatMap fun z => List.replicate (f z) z.out
  have hdiag : ∀ z ∈ E, ¬z.IsDiag := fun z hz => by
    rcases Finset.mem_union.1 hz with hz | hz <;> obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
    · simp [ringLink, hpos.eq_iff]
    · simp [pairLink, hpos.eq_iff, (hne s).symm]
  have hL : ∀ f, abelianHom (chordWordProd R (L f)) =
      ∏ z ∈ E, (MvPolynomial.X z : MvPolynomial (Sym2 (Fin m)) R) ^ f z := fun f => by
    simp only [L]
    split_ifs with hf
    · rw [abelianHom_chordWordProd _ hl₀, hX₀, hf]
    rw [abelianHom_chordWordProd _ fun y hy => ?_, List.map_flatMap, List.flatMap_def,
      List.prod_flatten, List.map_map, Finset.prod_map_toList]
    · refine Finset.prod_congr rfl fun z _ => ?_
      simp [show s(z.out.1, z.out.2) = z from z.out_eq]
    · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
      rw [List.eq_of_mem_replicate hy]
      intro h
      exact hdiag z (Finset.mem_toList.1 hz) (by
        rw [← show s(z.out.1, z.out.2) = z from z.out_eq, h]; exact Sym2.diag_isDiag _)
  have hform : linkingForm R (ofWord u) =
      ∑ z ∈ E, algebraMap ℚ R (w z) • (MvPolynomial.X z : MvPolynomial (Sym2 (Fin m)) R) := by
    rw [linkingForm]
    refine (Finset.sum_subset (Finset.subset_univ E) fun z _ hz => ?_).symm.trans
      (Finset.sum_congr rfl fun z hz => ?_)
    · rw [hcount, if_neg fun h => hz (Finset.mem_union_left _ h),
        if_neg fun h => hz (Finset.mem_union_right _ h)]
      simp
    · refine congrArg (algebraMap ℚ R · • _) ?_
      simp only [w, hcount]
      rcases Finset.mem_union.1 hz with h | h <;> split_ifs <;> push_cast <;> ring
  have hab : abelianHom (component A (placeValue Φ u)) = abelianHom
      (∑ f ∈ E.piAntidiag A, algebraMap ℚ R (c f) • chordWordProd R (L f)) := by
    rw [← coeff_abelianSeries, coeff_abelianSeries_placeValue hΦ, hform,
      Finset.sum_pow_eq_sum_piAntidiag, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, hL, Finset.prod_congr rfl fun z _ =>
        smul_pow (algebraMap ℚ R (w z)) (MvPolynomial.X z : MvPolynomial (Sym2 (Fin m)) R) (f z),
            Finset.prod_smul,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul,
      ← map_natCast (algebraMap ℚ R)]
    simp only [← map_pow, ← map_prod, ← map_mul]
    refine congrArg (algebraMap ℚ R · • _) ?_
    simp only [c]
    ring
  rw [tripodReading_eq_of_abelianHom_eq _ _ _ hg le_rfl hab, map_sum,
    Finset.sum_eq_single (standardDegree pos p)]
  · rw [map_smul, show L (standardDegree pos p) = l₀ from if_pos rfl, hread, smul_smul]
    refine congrArg (· • _) (congrArg (· * _) (congrArg (algebraMap ℚ R) ?_))
    have hrp : Disjoint (Finset.univ.image (ringLink pos)) (Finset.univ.image (pairLink pos p)) :=
      Finset.disjoint_left.2 fun z hz hz' => by
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hz'
        exact ringLink_ne_pairLink hpos s t ht.symm
    have hring : (Finset.univ.image (ringLink pos)).card = 3 * (2 * n) := by
      rw [Finset.card_image_of_injective _ (ringLink_injective hpos)]
      simp [mul_comm]
    have hpair : (Finset.univ.image (pairLink pos p)).card = 3 * n := by
      have h := sum_pairLink hpos hp hne fun _ => 1
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod,
        Fintype.card_fin] at h
      omega
    have hdeg : ∀ {M : Type} [CommMonoid M] (g : Sym2 (Fin m) → ℕ → M),
        ∏ z ∈ E, g z (standardDegree pos p z) =
          (∏ z ∈ Finset.univ.image (ringLink pos), g z (2 * n - 1)) *
            ∏ z ∈ Finset.univ.image (pairLink pos p), g z 1 := fun {M} _ g => by
      rw [show E = _ ∪ _ from rfl, Finset.prod_union hrp]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun z hz => ?_)
        (Finset.prod_congr rfl fun z hz => ?_)
      · rw [standardDegree, if_pos hz]
      · rw [standardDegree, if_neg (Finset.disjoint_right.1 hrp hz), if_pos hz]
    have hsum : ∑ z ∈ E, standardDegree pos p z = A := by
      show ∑ z ∈ slotLinks pos p, standardDegree pos p z = A
      have h₁ := two_mul_sum_standardDegree hpos hp hne
      have h₂ := card_order n hn e hA
      omega
    have hmult := Nat.multinomial_spec E (standardDegree pos p)
    rw [hsum, hdeg fun _ j => j.factorial, Finset.prod_const, Finset.prod_const, hring, hpair,
      Nat.factorial_one, one_pow, mul_one] at hmult
    have hfac : ((2 * n - 1).factorial : ℚ) ^ (3 * (2 * n)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    have hprod : ∏ z ∈ E, w z ^ standardDegree pos p z =
        (a : ℚ) ^ ((2 * n - 1) * (3 * (2 * n))) * (b : ℚ) ^ (3 * n) := by
      rw [hdeg fun z j => w z ^ j, pow_mul, ← hring, ← hpair, ← Finset.prod_const,
        ← Finset.prod_const]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun z hz => ?_)
        (Finset.prod_congr rfl fun z hz => ?_)
      · simp only [w, if_pos hz]
      · simp only [w, if_neg (Finset.disjoint_right.1 hrp hz), pow_one]
    simp only [c, leadingWeight, hprod]
    rw [← hmult]
    have hmn : (Nat.multinomial E (standardDegree pos p) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
    push_cast
    field_simp
  · intro f hf hne'
    rw [map_smul, show L f = _ from if_neg hne',
      tripodReading_prod_eq_zero_of_ne hpos hp hne hg e hx hn hA hf hne', smul_zero]
  · intro h
    refine absurd (Finset.mem_piAntidiag.2 ⟨?_, fun z hz => ?_⟩) h
    · show ∑ z ∈ slotLinks pos p, standardDegree pos p z = A
      have h₁ := two_mul_sum_standardDegree hpos hp hne
      have h₂ := card_order n hn e hA
      omega
    · unfold standardDegree at hz
      split_ifs at hz with h₁ h₂
      · exact Finset.mem_union_left _ h₁
      · exact Finset.mem_union_right _ h₂
      · exact absurd rfl hz

/-- `ι_n` of the closure of the alternating sum over the standard insertions is the graph of the
matching times the coefficient. -/
theorem iotaSeries_glue_sum_insertWord (hn : 0 < n) (hu : toPerm (ofWord u) = 1)
    (w : Fin (2 * n) → BraidWord m) (hw : ∀ i, ofWord (w i) ∈ abelianKernel hΦ)
    (hwT : ∀ i, toChordSeries (placeValue Φ (w i)) - 1 - toChordSeries (tripodSeries R
      (bracketStrand pos i) (legStrand pos 0 i) (legStrand pos 1 i)) ∈ bracketSeries R m 2) :
    iotaSeries n (fun d => FramedChordSpace.glue hg (ChordSeries.component R (m + m) d
        (∑ s, BracketWord.sign s • braidValue (toChordSeries (onThreeStrands Φ))
          (insertWord (Fin.cons u fun _ => []) w s)))) =
      (algebraMap ℚ R (leadingWeight n a b) *
          slotFactor (-(2 * n : R)) (⟨0, by omega⟩ : Fin (2 * n)) ^ (3 * (2 * n))) •
        Ideal.Quotient.mk (degreeGTIdeal R n)
          (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  have hxs : ∀ i,
      toPerm (ofWord ((Fin.cons u fun _ => [] : Fin (2 * n + 1) → BraidWord m) i)) = 1 :=
    fun i => by induction i using Fin.cases <;> simp [hu]
  have h₂ := (sum_placeValue_insertWord_sub_mem hΦ _ w (fun i => tripodSeries R
    (bracketStrand pos i) (legStrand pos 0 i) (legStrand pos 1 i)) hxs hw
    (fun i => abelianSeries_tripodSeries _ _ _) hwT).1
  rw [insertWord_cons_nil] at h₂
  have hprod : (List.ofFn fun i => toChordSeries (tripodSeries R (bracketStrand pos i)
      (legStrand pos 0 i) (legStrand pos 1 i))).reverse.prod =
      toChordSeries (tripodsSeries R (bracketStrand pos) (legStrand pos 0) (legStrand pos 1)) := by
    rw [tripodsSeries, map_list_prod, List.map_reverse, List.map_ofFn]
    rfl
  rw [hprod] at h₂
  have h := add_mem (sum_braidValue_insertWord_sub_mem hΦ _ w hxs hw)
    (extendStrands_mem_bracketSeries (Fin.natAddEmb m) h₂)
  rw [map_sub, sub_add_sub_cancel] at h
  rw [iotaSeries_glue_eq_of_sub_mem hg h]
  have hk : 4 * n ≤ n + n * k := by
    have := Fintype.card_congr e
    simp at this
    nlinarith
  rw [iotaSeries_glue_mul_tripods hg (placeValue Φ u) (A := n + n * k - 2 * (2 * n)) (by omega)]
  exact tripodReading_component_placeValue hΦ hpos hp hne hg e hx hcount hn (by omega)

end LMO

end Canon.FiniteType

end
