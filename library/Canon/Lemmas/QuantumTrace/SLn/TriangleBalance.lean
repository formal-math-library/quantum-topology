/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerInstances
import Canon.Lemmas.QuantumTrace.SLn.SideExponent
import Canon.Lemmas.SLnSkein.Balance
import Canon.Lemmas.SLnSkein.TriangleEntries

/-!
# The exponents of a value at a triangle

The exponent prescribed on a side by stated ends depends only on their signed counts of letters,
and it vanishes when all these counts are equal.  So, when the entries of a morphism change all
counts alike, its value at a triangle has on the two outer sides the exponents of its states and on
the middle side those of the middle states: what the transports bring there cancels.

## Main definitions

* `SLnTriangle.wordExponent`: the exponent prescribed by a stated word.

## Main statements

* `SLnTriangle.triangleValue_mem_span`: homogeneity of the value at a triangle.
-/

open CategoryTheory MonoidalCategory Finset SLnSkein SLnSkein.VectorCat Surface

noncomputable section

universe u w

namespace SLnTriangle

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- The exponent that the stated word `u`, `true` for a tail, prescribes at the small vertex
`b` of the side `k`. -/
def wordExponent (v : Rˣ) (u : Word Bool) (p : ((vectorBraiding (R := R) n v).val u).ι)
    (k : Fin 3) (b : SmallVertex n) : ℤ :=
  ∑ l : Fin n, signCount v u p l * sideExponent n l (b.1 (k + 1))

/-- The exponent of a juxtaposition. -/
theorem wordExponent_tensor (l r : Word Bool)
    (p : ((vectorBraiding (R := R) n v).val (.tensor l r)).ι) (k : Fin 3) (b : SmallVertex n) :
    wordExponent v (.tensor l r) p k b =
      wordExponent v l p.1 k b + wordExponent v r p.2 k b := by
  simp only [wordExponent, signCount, add_mul, sum_add_distrib]

/-- The exponent of one tail or head. -/
theorem wordExponent_gen (x : Bool) (s : Fin n) {k : Fin 3} {b : SmallVertex n}
    (hb : (b.1 (k + 2) : ℕ) = 0) :
    wordExponent (R := R) v (.gen x) s k b =
      sideExponent n s (bif x then (b.1 (k + 1) : ℕ) else (b.1 k : ℕ)) := by
  have hs := coord_sum k b
  have h2 := (b.1 (k + 1)).2
  cases x
  · simp only [wordExponent, signCount, letterCount, Bool.false_eq_true, if_false, cond_false,
      neg_mul, ite_mul, one_mul, zero_mul, sum_neg_distrib, sum_ite_eq', mem_univ, if_true]
    have hsn := s.2
    simp only [sideExponent, Fin.val_rev]
    split_ifs <;> omega
  · simp [wordExponent, signCount, letterCount]

/-- Equal counts of all letters prescribe nothing. -/
theorem sum_sideExponent {i : ℕ} (hi : i < n) :
    ∑ l : Fin n, sideExponent n l i = 0 := by
  have h : (univ.filter fun l : Fin n => i ≤ (l : ℕ)) = Ici ⟨i, hi⟩ := by
    ext l
    simp [Fin.le_def]
  simp only [sideExponent, sum_sub_distrib, ← sum_filter, h, sum_const, card_univ,
    Fintype.card_fin, Fin.card_Ici, nsmul_eq_mul]
  rw [Nat.cast_sub hi.le]
  ring

/-- The two pairings of a word with its opposite keep the counts. -/
theorem shiftClass_pairLeft_pairRight : ∀ u : Word Bool,
    shiftClass 0 (pairLeft (R := R) (n := n) v u) ∧ shiftClass 0 (pairRight (R := R) (n := n) v u)
  | .unit => ⟨(isRibbonGrading_shiftClass.leftUnitor _).1,
      (isRibbonGrading_shiftClass.leftUnitor _).1⟩
  | .gen true => ⟨shifts_capMat true, shifts_capMat false⟩
  | .gen false => ⟨shifts_capMat false, shifts_capMat true⟩
  | .tensor l r => by
    have h := isRibbonGrading_shiftClass (R := R) (n := n) (v := v)
    have key : ∀ {X X' Y Y' : VectorCat R n v} {eX : X' ⊗ X ⟶ 𝟙_ _} {eY : Y' ⊗ Y ⟶ 𝟙_ _},
        shiftClass 0 eX → shiftClass 0 eY → shiftClass 0 (pairTensor eX eY) := by
      intro X X' Y Y' eX eY hX hY
      unfold pairTensor
      refine h.comp_zero_left ?_ (h.comp_zero_right ?_ (h.leftUnitor _).1)
      · unfold tensorμ
        exact h.comp_zero_left (h.associator _ _ _).1
          (h.comp_zero_left (h.whiskerLeft_mem _ (h.associator _ _ _).2)
            (h.comp_zero_left (h.whiskerLeft_mem _ (h.whiskerRight_mem (h.braiding _ _).1 _))
              (h.comp_zero_left (h.whiskerLeft_mem _ (h.associator _ _ _).1)
                (h.associator _ _ _).2)))
      · simpa using h.tensor hX hY
    obtain ⟨hl, hl'⟩ := shiftClass_pairLeft_pairRight l
    obtain ⟨hr, hr'⟩ := shiftClass_pairLeft_pairRight r
    exact ⟨key hl hr, key hl' hr'⟩

variable {B : Type w} [Ring B] [Algebra R B] {z : (SmallVertex n → ℤ) → B} {ω : Rˣ}
  {T : Bool → Fin n → Fin n → B} {a₀ a₁ a₂ : Fin 3}

variable (z a₀ a₁ a₂) in
/-- The span of the monomials with the exponents `e₀`, `e₁` and `0` on three sides. -/
def sideSpan (e₀ e₁ : SmallVertex n → ℤ) : Submodule R B :=
  Submodule.span R (z '' {K | ∀ b : SmallVertex n, ((b.1 (a₀ + 2) : ℕ) = 0 → K b = e₀ b) ∧
    ((b.1 (a₁ + 2) : ℕ) = 0 → K b = e₁ b) ∧ ((b.1 (a₂ + 2) : ℕ) = 0 → K b = 0)})

/-- **The exponents of a transport.**  If the entries of the transports of single strands have
the exponents prescribed by a real end on one side and a carried end on the other, so have those
of all words. -/
theorem wordTransport_flip_mem (hz : IsQuiverFamily n ω z)
    (hT : ∀ (x : Bool) (p s : Fin n), T (!x) p s ∈ sideSpan (R := R) z a₀ a₁ a₂
      (wordExponent (R := R) v (.gen x) s a₀) (wordExponent (R := R) v (.gen !x) p a₁)) :
    ∀ (u : Word Bool) (p) (s : ((vectorBraiding (R := R) n v).val u).ι),
      wordTransport v T u.flip p ((flipState v u).symm s) ∈ sideSpan (R := R) z a₀ a₁ a₂
        (wordExponent v u s a₀) (wordExponent v u.flip p a₁)
  | .unit, _, _ => Submodule.subset_span ⟨0, fun b => by simp [wordExponent, signCount, Word.flip],
      hz.map_zero⟩
  | .gen x, p, s => hT x p s
  | .tensor l r, p, s => by
    have hmul := Submodule.mul_mem_mul (wordTransport_flip_mem hz hT r p.2 s.2)
      (wordTransport_flip_mem hz hT l p.1 s.1)
    rw [sideSpan, sideSpan, Submodule.span_mul_span] at hmul
    refine Submodule.span_le.2 ?_ hmul
    rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨K', hK', rfl⟩, rfl⟩
    show z K * z K' ∈ _
    rw [hz.map_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun b => ⟨fun hb => ?_, fun hb => ?_,
      fun hb => by rw [Pi.add_apply, (hK b).2.2 hb, (hK' b).2.2 hb, add_zero]⟩, rfl⟩)
    · rw [wordExponent_tensor, Pi.add_apply, (hK b).1 hb, (hK' b).1 hb, add_comm]
    · rw [Pi.add_apply, (hK b).2.1 hb, (hK' b).2.1 hb]
      exact (add_comm _ _).trans (wordExponent_tensor l.flip r.flip p a₁ b).symm

/-- The exponents of the arcs at a corner with the columns on the first side. -/
theorem firstCornerArcs_mem (a : Fin 3) (x : Bool) (p s : Fin n) :
    firstCornerArcs z a (!x) p s ∈ sideSpan (R := R) z a (a + 2) (a + 1)
      (wordExponent (R := R) v (.gen x) s a) (wordExponent (R := R) v (.gen !x) p (a + 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := fin_three_add a
  cases x
  · refine transportSum_mem_span _ _ _ fun k hk => ⟨_, fun b => ?_, rfl⟩
    obtain ⟨e1, e2, e3⟩ := cornerPoint_value_bottom a hk b
    refine ⟨fun hb => ?_, fun hb => ?_, fun hb => e3 ?_⟩
    · rw [wordExponent_gen _ _ hb]
      exact e1 hb
    · rw [wordExponent_gen _ _ hb]
      simpa [h3] using e2 (by simpa [h4] using hb)
    · simpa [add_assoc] using hb
  · refine transportSum_mem_span _ _ _ fun k hk => ⟨_, fun b => ?_, rfl⟩
    obtain ⟨e1, e2, e3⟩ := cornerPoint_value_top a hk b
    refine ⟨fun hb => ?_, fun hb => ?_, fun hb => e3 ?_⟩
    · rw [wordExponent_gen _ _ hb]
      exact e1 hb
    · rw [wordExponent_gen _ _ hb]
      exact e2 (by simpa [h4] using hb)
    · simpa [add_assoc] using hb

/-- The exponents of the arcs at a corner with the columns on the last side. -/
theorem lastCornerArcs_mem (a : Fin 3) (x : Bool) (p s : Fin n) :
    lastCornerArcs z a (!x) p s ∈ sideSpan (R := R) z (a + 2) a (a + 1)
      (wordExponent (R := R) v (.gen x) s (a + 2)) (wordExponent (R := R) v (.gen !x) p a) := by
  obtain ⟨h1, h2, h3, h4⟩ := fin_three_add a
  cases x
  · refine transportSum_mem_span _ _ _ fun k hk => ⟨_, fun b => ?_, rfl⟩
    obtain ⟨e1, e2, e3⟩ := cornerPoint_value_top a hk b
    refine ⟨fun hb => ?_, fun hb => ?_, fun hb => e3 ?_⟩
    · rw [wordExponent_gen _ _ hb]
      exact e2 (by simpa [h4] using hb)
    · rw [wordExponent_gen _ _ hb]
      exact e1 hb
    · simpa [add_assoc] using hb
  · refine transportSum_mem_span _ _ _ fun k hk => ⟨_, fun b => ?_, rfl⟩
    obtain ⟨e1, e2, e3⟩ := cornerPoint_value_bottom a hk b
    refine ⟨fun hb => ?_, fun hb => ?_, fun hb => e3 ?_⟩
    · rw [wordExponent_gen _ _ hb]
      simpa [h3] using e2 (by simpa [h4] using hb)
    · rw [wordExponent_gen _ _ hb]
      exact e1 hb
    · simpa [add_assoc] using hb

/-- **Homogeneity of the value at a triangle.**  If every nonzero entry of `G` has equal counts of
all letters, the value at the sides `a`, `a + 2`, `a + 1` has on each side the exponent prescribed
by the states there. -/
theorem triangleValue_mem_span (hz : IsQuiverFamily n ω z) (a : Fin 3) {A M C : Word Bool}
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩)
    (hG : ∀ j, mat G PUnit.unit j ≠ 0 →
      ∃ c : ℤ, ∀ l, signCount v (.tensor A (.tensor M C)) j l = c)
    (sA : ((vectorBraiding (R := R) n v).val A).ι) (sM : ((vectorBraiding (R := R) n v).val M).ι)
    (sC : ((vectorBraiding (R := R) n v).val C).ι) :
    triangleValue (firstCornerArcs z a) (lastCornerArcs z (a + 2)) G sA sM sC ∈ Submodule.span R
      (z '' {K | ∀ b : SmallVertex n,
        ((b.1 (a + 2) : ℕ) = 0 → K b = wordExponent v A sA a b) ∧
        ((b.1 (a + 2 + 2) : ℕ) = 0 → K b = wordExponent v M sM (a + 2) b) ∧
        ((b.1 (a + 1 + 2) : ℕ) = 0 → K b = wordExponent v C sC (a + 1) b)}) := by
  have hz1 : a + 2 + 2 = a + 1 := by rw [add_assoc]; rfl
  have hz2 : a + 2 + 1 = a := (fin_three_add a).2.2.1
  rw [triangleValue_eq_sum]
  refine sum_mem fun p _ => sum_mem fun r _ => sum_mem fun c' _ => sum_mem fun a' _ => ?_
  by_cases h0 : mat G PUnit.unit (a', (sM, c')) = 0
  · rw [h0, zero_smul]; exact zero_mem _
  by_cases h1 : mat (pairLeft v A) (p, a') PUnit.unit *
      mat (pairRight v C) (c', r) PUnit.unit = 0
  · rw [h1, zero_smul, smul_zero]; exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  have hmul := Submodule.mul_mem_mul
    (wordTransport_flip_mem (v := v) hz
      (fun x p s => lastCornerArcs_mem (R := R) (a + 2) x p s) C r sC)
    (wordTransport_flip_mem (v := v) hz
      (fun x p s => firstCornerArcs_mem (R := R) a x p s) A p sA)
  rw [hz1, hz2, sideSpan, sideSpan, Submodule.span_mul_span] at hmul
  refine Submodule.span_le.2 ?_ hmul
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨K', hK', rfl⟩, rfl⟩
  show z K * z K' ∈ _
  rw [hz.map_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun b => ⟨fun hb => ?_, fun hb => ?_,
    fun hb => ?_⟩, rfl⟩)
  · rw [Pi.add_apply, (hK b).2.2 hb, (hK' b).1 hb, zero_add]
  · rw [Pi.add_apply, (hK b).2.1 hb, (hK' b).2.1 hb]
    obtain ⟨c, hc⟩ := hG _ h0
    have hL : ∀ l, signCount v A.flip p l + signCount v A a' l = 0 := fun l => by
      have e : (0 : ℤ) = signCount v A.flip p l + signCount v A a' l + 0 :=
        (shiftClass_pairLeft_pairRight A).1 (p, a') PUnit.unit (left_ne_zero_of_mul h1) l
      omega
    have hR : ∀ l, signCount v C c' l + signCount v C.flip r l = 0 := fun l => by
      have e : (0 : ℤ) = signCount v C c' l + signCount v C.flip r l + 0 :=
        (shiftClass_pairLeft_pairRight C).2 (c', r) PUnit.unit (right_ne_zero_of_mul h1) l
      omega
    have hsum : wordExponent v C.flip r (a + 2) b + wordExponent v A.flip p (a + 2) b -
        wordExponent v M sM (a + 2) b = 0 := by
      rw [← mul_eq_zero_of_right (-c)
        (sum_sideExponent (n := n) (b.1 (a + 2 + 1)).2)]
      simp only [wordExponent, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      have e : signCount v A a' l + (signCount v M sM l + signCount v C c' l) = c := hc l
      rw [← e]
      have := hL l
      have := hR l
      linear_combination sideExponent n l (b.1 (a + 2 + 1)) * (hL l) +
        sideExponent n l (b.1 (a + 2 + 1)) * (hR l)
    linarith
  · rw [Pi.add_apply, (hK b).1 hb, (hK' b).2.2 hb, add_zero]

end SLnTriangle
