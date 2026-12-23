import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Trefoil.Alexander
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The coloured Jones function of the trefoil

The positive trefoil is the closure of the braid `σ₁³`, whose cut state sum is a single sum. Its
product `g n` with `A^(2n) - A^(-2n)` telescopes, so that
`g (n + 1) + A^(-12n-6) g n = A^(-2n+2) - A^(-10n-2)`.

## Main results

* `Canon.Trefoil.qSub_one_mul_coloredJones`
* `Canon.Trefoil.trefoilSum_succ`
-/

noncomputable section

open LaurentPolynomial Finset

namespace Canon.Trefoil

open MelvinMorton BraidWord

/-- The difference `A^(2m) - A^(-2m)`. -/
def qSub (m : ℤ) : ℤ[T;T⁻¹] := T (2 * m) - T (-2 * m)

/-- The product of `A^(2(n-j)) - A^(-2(n-j))` over `j < b`. -/
def fallingProd (n : ℤ) (b : ℕ) : ℤ[T;T⁻¹] := ∏ j ∈ range b, qSub (n - j)

/-- The monomial factor of the summand of label `b` in colour `n`. -/
def framingPower (n : ℤ) (b : ℕ) : ℤ[T;T⁻¹] := T (-6 * n * b - 4 * n + b ^ 2 + b + 4)

/-- The sum of the trefoil in colour `n`. -/
def trefoilSum (n : ℕ) : ℤ[T;T⁻¹] := ∑ b ∈ range n, framingPower n b * fallingProd n (b + 1)

theorem fallingProd_succ (n : ℤ) (b : ℕ) :
    fallingProd n (b + 1) = fallingProd n b * qSub (n - b) := prod_range_succ _ b

theorem fallingProd_shift (n : ℤ) (b : ℕ) :
    fallingProd (n + 1) (b + 1) = qSub (n + 1) * fallingProd n b := by
  rw [fallingProd, prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
  refine congrArg _ (prod_congr rfl fun j _ => ?_)
  congr 1
  push_cast
  ring

theorem fallingProd_eq_zero (n : ℕ) : fallingProd n (n + 1) = 0 :=
  prod_eq_zero (mem_range.2 (Nat.lt_succ_self n)) (by simp [qSub])

/-- The sums telescope. -/
theorem trefoilSum_succ (n : ℕ) :
    trefoilSum (n + 1) + T (-12 * n - 6) * trefoilSum n =
      T (-2 * n + 2) - T (-10 * n - 2) := by
  let F : ℕ → ℤ[T;T⁻¹] := fun b =>
    framingPower n b * fallingProd n b * (T (2 * n - 6 * b - 2) - T (-6 * n - 2 * b - 6))
  have hstep : ∀ b : ℕ, framingPower (n + 1 : ℕ) b * fallingProd (n + 1 : ℕ) (b + 1) +
      T (-12 * n - 6) * (framingPower n b * fallingProd n (b + 1)) = F b - F (b + 1) := by
    intro b
    simp only [F, Nat.cast_succ]
    rw [fallingProd_shift, fallingProd_succ]
    have key : framingPower (n + 1 : ℤ) b * qSub (n + 1) +
        T (-12 * n - 6) * (framingPower n b * qSub (n - b)) =
        framingPower n b * (T (2 * n - 6 * b - 2) - T (-6 * n - 2 * b - 6)) -
          framingPower n (b + 1) * qSub (n - b) *
            (T (2 * n - 6 * (b + 1) - 2) - T (-6 * n - 2 * (b + 1) - 6)) := by
      simp only [framingPower, qSub, mul_sub, sub_mul, ← T_add, Nat.cast_succ]
      ring_nf
    linear_combination fallingProd (n : ℤ) b * key
  have hlast : T (-12 * n - 6) * trefoilSum n = ∑ b ∈ range (n + 1),
      T (-12 * n - 6) * (framingPower n b * fallingProd n (b + 1)) := by
    rw [sum_range_succ, fallingProd_eq_zero, mul_zero, mul_zero, add_zero, trefoilSum, mul_sum]
  rw [hlast, trefoilSum, ← sum_add_distrib, sum_congr rfl fun b _ => hstep b, sum_range_sub']
  simp only [F, fallingProd_eq_zero, mul_zero, zero_mul, sub_zero]
  simp only [fallingProd, range_zero, prod_empty, framingPower, mul_one, mul_sub, ← T_add]
  norm_num
  ring_nf

/-- The braid word `σ₁³`. -/
abbrev word : BraidWord 2 := List.replicate 3 (⟨0, by omega⟩, true)

theorem trefoil_isIso_word : LinkDiagram.trefoil.IsIso word.closureDiagram :=
  ⟨by decide, Equiv.refl _, by decide +kernel, by decide +kernel⟩

theorem word_isKnotDiagram : word.closureDiagram.IsKnotDiagram := by
  show word.closureDiagram.numComponents = 1
  decide +kernel

theorem word_isTouched (p : Fin 2) : word.IsTouched p := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  revert p
  unfold BraidWord.Touches
  decide

theorem word_isAscending : IsAscending word := fun a x b h => by
  have hx : x ∈ word := h ▸ List.mem_append_right _ List.mem_cons_self
  exact .inl (by rw [List.eq_of_mem_replicate hx])

/-- The crossing of a letter. -/
abbrev cr (c : Fin 3) : Fin word.closureDiagram.numCrossings := ⟨c, c.isLt⟩

/-- The labelling of the summand `b`: `b` on the edge entering the first crossing above and on the
lower edge entering each of the others. -/
def label (b : ℕ) (v : Fin word.closureDiagram.numCrossings × Bool) : ℕ :=
  if v = (cr 0, true) ∨ v = (cr 1, false) ∨ v = (cr 2, false) then b else 0

theorem eq_label {l : Fin word.closureDiagram.numCrossings × Bool →
    ℕ} (hl : IsFlow word.closureDiagram l)
    (h0 : l (cr 0, false) = 0) : l = label (l (cr 0, true)) := by
  have e : word.closureDiagram.nextVisit (cr 0, false) = (cr 1, true) ∧
      word.closureDiagram.nextVisit (cr 0, true) = (cr 1, false) ∧
      word.closureDiagram.nextVisit (cr 1, false) = (cr 2, true) ∧
      word.closureDiagram.nextVisit (cr 1, true) = (cr 2, false) ∧
      word.closureDiagram.nextVisit (cr 2, false) = (cr 0, true) ∧
      word.closureDiagram.nextVisit (cr 2, true) = (cr 0, false) := by
    decide +kernel
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  have h1 := hl (cr 0)
  have h2 := hl (cr 1)
  have h3 := hl (cr 2)
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  rw [e5, e6] at h3
  funext ⟨c, o⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = cr k := ⟨⟨c, c.isLt⟩, rfl⟩
  match k, o with
  | 0, false => rw [label, if_neg (by decide)]; omega
  | 0, true => rw [label, if_pos (by decide)]
  | 1, false => rw [label, if_pos (by decide)]; omega
  | 1, true => rw [label, if_neg (by decide)]; omega
  | 2, false => rw [label, if_pos (by decide)]; omega
  | 2, true => rw [label, if_neg (by decide)]; omega

/-- The summand of label `b`. -/
theorem colourStateWeight_label (hw : ∀ p, word.IsTouched p) (n : ℕ) (b : ℕ) :
    colourStateWeight word.closureDiagram laurentVariable
        (laurentVariable ^ (n : ℤ)) (axisTurning word) (edgeAt hw 0 0) (label b) =
      framingPower n b * ∏ j ∈ range b, qSub (n - (j + 1 : ℕ)) := by
  have e : word.closureDiagram.nextVisit (cr 0, false) = (cr 1, true) ∧
      word.closureDiagram.nextVisit (cr 0, true) = (cr 1, false) ∧
      word.closureDiagram.nextVisit (cr 1, false) = (cr 2, true) ∧
      word.closureDiagram.nextVisit (cr 1, true) = (cr 2, false) ∧
      word.closureDiagram.nextVisit (cr 2, false) = (cr 0, true) ∧
      word.closureDiagram.nextVisit (cr 2, true) = (cr 0, false) := by
    decide +kernel
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  have hpos : ∀ k, word.closureDiagram.isPositive (cr k) = true := by decide +kernel
  have ht : ∀ p, Touches word (cr 0) p := by
    unfold BraidWord.Touches
    decide
  have hfirst : ∀ v : Fin word.length × Bool,
      IsFirst word v.1 (visitPos word v) ↔ v.1 = cr 0 := fun v => by
    rw [isFirst_iff hw]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, edgeAt, visitAt]
      exact crossingFrom_eq hw (Nat.zero_le _) (ht _) fun j _ hj => absurd hj (Nat.not_lt_zero _)
    · have := edgeAt_visitPos hw v
      rwa [h] at this
  have hv0 : edgeAt hw 0 0 = (cr 0, false) := by
    rw [edgeAt, crossingFrom_eq hw (c := cr 0) (Nat.zero_le _) (ht _) fun j _ hj =>
      absurd hj (Nat.not_lt_zero _)]
    rfl
  rw [hv0]
  unfold colourStateWeight LinkDiagram.stateWeight
  have hu : ∀ g : Fin word.closureDiagram.numCrossings → ℤ[T;T⁻¹],
      ∏ c, g c = g (cr 0) * g (cr 1) * g (cr 2) := fun g => by
    exact Fin.prod_univ_three g
  have hu' : ∀ g : Fin word.closureDiagram.numCrossings × Bool → ℤ[T;T⁻¹], ∏ v, g v =
      g (cr 0, true) * g (cr 0, false) * (g (cr 1, true) * g (cr 1, false)) *
        (g (cr 2, true) * g (cr 2, false)) := fun g => by
    rw [Fintype.prod_prod_type, hu, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  rw [hu]
  erw [hu']
  simp only [hpos, e1, e2, e3, e4, e5, e6]
  have hs : ∀ k o, axisTurning word (cr k, o) = if k = 0 then -1 else 0 := fun k o => by
    unfold axisTurning
    by_cases hk : k = 0
    · rw [if_pos ((hfirst _).2 (by rw [hk])), if_pos hk]
    · rw [if_neg fun h => hk (Fin.ext (by simpa [cr] using congrArg Fin.val ((hfirst _).1 h))),
        if_neg hk]
  have l0 : label b (cr 0, false) = 0 ∧ label b (cr 0, true) = b ∧ label b (cr 1, false) = b ∧
      label b (cr 1, true) = 0 ∧ label b (cr 2, false) = b ∧ label b (cr 2, true) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | exact if_pos (by decide) | exact if_neg (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := l0
  have hne : ∀ k o, (k ≠ 0 ∨ o = true) →
      ((cr k, o) : Fin word.closureDiagram.numCrossings × Bool) ≠ (cr 0, false) := by decide
  simp only [a1, a2, a3, a4, a5, a6, Function.update_self, Function.update_of_ne,
    hne 0 true (.inr rfl), hne 1 true (.inr rfl), hne 2 true (.inr rfl),
    hne 1 false (.inl (by decide)), hne 2 false (.inl (by decide)), ne_eq, not_false_eq_true,
    Pi.one_apply]
  erw [hs 0 true, hs 1 true, hs 1 false, hs 2 true, hs 2 false]
  simp only [colourWeight, colourEntry, edgeWeight, leadingUnit, entryShift, loweringFactor,
    le_refl, Nat.zero_le, zero_add, add_zero, and_self, if_true, qBinom_self, qBinom_zero_right,
    Nat.sub_self, Nat.sub_zero, range_zero, prod_empty, mul_one, one_mul, ← zpow_mul, ← zpow_add,
    QHolonomicity.val_laurentVariable_zpow, show ((1 : Fin 3) = 0) = False by simp,
    show ((2 : Fin 3) = 0) = False by simp, if_false, mul_zero, neg_zero, zpow_zero]
  rw [← prod_range_reflect (fun j => qSub (n - (j + 1 : ℕ))) b]
  rw [prod_congr rfl (g := fun i => qSub (n - ((b - 1 - i + 1 : ℕ) : ℤ))) fun i hi => ?_]
  · have key : ∀ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : ℤ) (P : ℤ[T;T⁻¹]),
        T x₁ * (T x₂ * P) * T x₃ * (T x₄ * (T x₅ * T x₆) * (T x₇ * T x₈)) =
          T (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈) * P := fun _ _ _ _ _ _ _ _ P => by
      simp only [T_add]
      ring
    rw [key, framingPower]
    congr 2
    push_cast
    ring
  · have := mem_range.1 hi
    simp only [qSub, show ((b - 1 - i + 1 : ℕ) : ℤ) = b - i by omega]
    ring_nf

/-- The positive trefoil in colour `n`. -/
theorem qSub_one_mul_coloredJones (n : ℕ) :
    qSub 1 * LinkDiagram.trefoil.coloredJones n = trefoilSum n := by
  have hrep : LinkDiagram.trefoil.Represents KnotExample.trefoilKnot :=
    ⟨KnotExample.trefoilKnot, Link.isIsotopic_refl _, KnotExample.trefoil_isProjectionOf⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Nonempty LinkDiagram.trefoil.Component := Fintype.card_pos_iff.1 (by decide +kernel)
    rw [Nat.cast_zero, LinkDiagram.coloredJones, LinkDiagram.coloredBracket,
      LinkDiagram.decoratedBracket]
    simp [trefoilSum]
  rw [LinkDiagram.coloredJones_eq_of_isIsotopic hrep (hrep.of_isIso trefoil_isIso_word)
      (Link.isIsotopic_refl _) (by unfold UnorientedDiagram.IsKnotDiagram; decide +kernel),
    coloredJones_closureDiagram le_rfl word_isKnotDiagram
      (kauffmanBracket_cable_closureDiagram word_isTouched (by norm_num) word_isAscending)
      (⟨0, hn⟩ : Fin n)]
  set hw := isTouched_of_isKnotDiagram le_rfl word_isKnotDiagram
  have hsum : ∑ l ∈ cutBox word.closureDiagram (edgeAt hw 0 0) n,
      colourStateWeight word.closureDiagram laurentVariable (laurentVariable ^ (n : ℤ))
        (axisTurning word) (edgeAt hw 0 0) l =
      ∑ b ∈ range n, colourStateWeight word.closureDiagram laurentVariable
        (laurentVariable ^ (n : ℤ)) (axisTurning word) (edgeAt hw 0 0) (label b) := by
    have ht : ∀ p, Touches word (cr 0) p := by
      unfold BraidWord.Touches
      decide
    have hv0 : edgeAt hw 0 0 = (cr 0, false) := by
      rw [edgeAt, crossingFrom_eq hw (c := cr 0) (Nat.zero_le _) (ht _) fun j _ hj =>
        absurd hj (Nat.not_lt_zero _)]
      rfl
    refine (sum_of_injOn label (fun b _ c _ h => ?_) (fun b hb => ?_) (fun l hl hl' => ?_)
      fun _ _ => rfl).symm
    · exact (if_pos (by decide : (cr 0, true) = (cr 0, true) ∨ _ ∨ _)).symm.trans
        ((congrFun h (cr 0, true)).trans (if_pos (by decide)))
    · refine mem_cutBox.2 ⟨fun v => ?_, ?_⟩
      · unfold label
        split_ifs
        exacts [mem_range.1 hb, hn]
      · exact (congrArg (label b) hv0).trans (if_neg (by decide))
    · refine colourStateWeight_eq_zero _ _ _ fun hflow => hl' ?_
      obtain ⟨h1, h2⟩ := mem_cutBox.1 hl
      exact ⟨l (cr 0, true), mem_range.2 (h1 _),
        (eq_label hflow ((congrArg l hv0).symm.trans h2)).symm⟩
  erw [hsum]
  rw [sum_congr rfl fun b _ => colourStateWeight_label hw n b, ← mul_assoc, mul_sum, trefoilSum]
  refine sum_congr rfl fun b _ => ?_
  have hb : qSub 1 * bracketQInt (n : ℤ) = qSub n := by
    have hu : (isUnit_T (R := ℤ) 2).unit = laurentVariable ^ (2 : ℤ) :=
      Units.ext (QHolonomicity.val_laurentVariable_zpow 2).symm
    have h := sub_inv_mul_qNat (laurentVariable ^ (2 : ℤ)) n
    rw [← zpow_mul, ← zpow_mul, ← zpow_neg] at h
    simp only [QHolonomicity.val_laurentVariable_zpow] at h
    rw [qSub, qSub, bracketQInt, qInt_natCast, hu]
    convert h using 3 <;> ring_nf
  rw [hb, fallingProd, prod_range_succ', Nat.cast_zero, sub_zero]
  ring

end Canon.Trefoil

end
