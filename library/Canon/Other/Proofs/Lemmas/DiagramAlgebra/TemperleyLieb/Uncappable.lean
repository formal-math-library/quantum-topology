import Canon.Other.Proofs.Lemmas.DiagramAlgebra.GaussianRepresentation.Coefficient
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.SpinWeight
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StandardModule
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Morphisms that every adjacent cup annihilates

Let `δ = q + q⁻¹` where `q ^ 2` is a primitive `m`-th root of unity. A non-zero combination of
matchings of one line of `n + 2` points that every cup on neighbouring points annihilates has
`n + 2 = 2 (m - 1)`, and two such combinations are proportional. In the spin model such a
combination is fixed by its value at the colouring with all signs `+` on the left, and this value
is zero unless certain sums of powers of `q ^ 2` vanish.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory PlanarMatching Sum

section Value

variable {R : Type*} [CommRing R] {δ : R} {n l : ℕ}

/-- The spin-model value of a combination of matchings of one line at a colouring. -/
def spinValue (q : R) : (TLCat.of δ l ⟶ TLCat.of δ 0) →ₗ[R] (Fin l → Bool) → R :=
  (basis δ l 0).constr R (spinWeight q)

/-- The value of a diagram is its weight. -/
theorem spinValue_diagram (q : R) (D : PlanarMatching l 0) :
    spinValue q (diagram δ D) = spinWeight q D := by
  rw [← basis_apply]
  exact (basis δ l 0).constr_basis R _ D

/-- The value is the combination of the weights. -/
theorem spinValue_apply (q : R) (x : TLCat.of δ l ⟶ TLCat.of δ 0) (w : Fin l → Bool) :
    spinValue q x w = ∑ D, (basis δ l 0).repr x D * spinWeight q D w := by
  conv_lhs => rw [← (basis δ l 0).sum_repr x]
  simp [basis_apply, spinValue_diagram, Finset.sum_apply]

/-- Composing with a cup contracts the value at two neighbouring points. -/
theorem spinValue_cupAt_comp {q q' : R} (hq : q' * q = 1) (hδ : δ = q + q') (i : Fin (n + 1))
    (x : TLCat.of δ (n + 2) ⟶ TLCat.of δ 0) (w : Fin n → Bool) :
    spinValue q (diagram δ (cupAt i) ≫ x) w =
      q' * spinValue q x (insertPair i true w) + spinValue q x (insertPair i false w) := by
  induction x using hom_induction with
  | h0 => simp
  | hadd f g hf hg =>
    rw [Preadditive.comp_add, map_add, map_add]
    simp only [Pi.add_apply, hf, hg]
    ring
  | hsingle D a =>
    rw [Linear.comp_smul, diagram_comp, map_smul, map_smul, map_smul, spinValue_diagram,
      spinValue_diagram]
    simp only [Pi.smul_apply, smul_eq_mul]
    subst hδ
    linear_combination -a * spinWeight_cupAt_comp hq i D w

/-- The value determines the combination. -/
theorem eq_zero_of_spinValue_eq_zero [NoZeroDivisors R] (q : R)
    (x : TLCat.of δ l ⟶ TLCat.of δ 0) (h : ∀ w, spinValue q x w = 0) : x = 0 := by
  classical
  by_contra hx
  let S := Finset.univ.filter fun D => (basis δ l 0).repr x D ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    refine hx ((basis δ l 0).repr.map_eq_zero_iff.1 (Finsupp.ext fun D => ?_))
    by_contra hD
    exact hS ⟨D, by simpa [S] using hD⟩
  obtain ⟨D, hD, hmin⟩ :=
    S.exists_min_image (fun D => plusSum fun a => decide (a < D.mate a)) hS
  have h0 := h fun a => decide (a < D.mate a)
  rw [spinValue_apply, Finset.sum_eq_single D, spinWeight_leftEnds, mul_one] at h0
  · exact (Finset.mem_filter.1 hD).2 h0
  · intro E _ hE
    by_contra hne
    obtain ⟨hle, heq⟩ := plusSum_leftEnds_le (right_ne_zero_of_mul hne)
    have := heq (le_antisymm hle (hmin E (by simp [S, left_ne_zero_of_mul hne])))
    exact hE (eq_of_left_ends fun a => decide_eq_decide.1 (this a).symm)
  · simp

end Value

/-- The colouring whose first `c` signs are `+`. -/
def plusFirst (l c : ℕ) : Fin l → Bool := fun a => decide ((a : ℕ) < c)

/-- The number of signs `+`. -/
def plusCount {l : ℕ} (w : Fin l → Bool) : ℕ :=
  (Finset.univ.filter fun a => w a = true).card

section Swap

variable {n : ℕ} (i : Fin (n + 1))

/-- The sum of the places with `+` after inserting a pair. -/
theorem plusSum_insertPair (b : Bool) (w : Fin n → Bool) :
    plusSum (insertPair i b w) + (if b then 1 else 0) = (i : ℕ) + 1 +
      ∑ x, if w x then (skipEquiv i (inr x) : ℕ) else 0 := by
  rw [plusSum, ← (skipEquiv i).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [insertPair_skip, Sum.elim_inl, Sum.elim_inr, skipEquiv_inl]
  cases b <;> simp
  ring

/-- An inserted pair adds one sign `+`. -/
theorem plusCount_insertPair (b : Bool) (w : Fin n → Bool) :
    plusCount (insertPair i b w) = plusCount w + 1 := by
  simp only [plusCount, Finset.card_filter]
  rw [← (skipEquiv i).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [insertPair_skip, Sum.elim_inl, Sum.elim_inr]
  cases b <;> simp <;> ring

/-- A colouring with opposite signs at neighbouring points arises by inserting a pair. -/
theorem eq_insertPair {w : Fin (n + 2) → Bool}
    (h : w (skipEquiv i (inl 1)) = !w (skipEquiv i (inl 0))) :
    w = insertPair i (w (skipEquiv i (inl 0))) fun x => w (skipEquiv i (inr x)) := by
  funext a
  obtain ⟨z, rfl⟩ := (skipEquiv i).surjective a
  rcases z with s | x
  · fin_cases s <;> simp [h]
  · simp

/-- Exchanging the two inserted points reverses their signs. -/
theorem insertPair_comp_swap (b : Bool) (w : Fin n → Bool) :
    insertPair i b w ∘ Equiv.swap (skipEquiv i (inl 0)) (skipEquiv i (inl 1)) =
      insertPair i (!b) w := by
  funext a
  obtain ⟨z, rfl⟩ := (skipEquiv i).surjective a
  rcases z with s | x
  · fin_cases s <;> simp
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    simp

end Swap

/-- A colouring without `-+` at neighbouring points has its signs `+` first. -/
theorem eq_plusFirst {n : ℕ} {w : Fin (n + 2) → Bool}
    (h : ∀ i : Fin (n + 1), w i.succ = true → w i.castSucc = true) :
    w = plusFirst (n + 2) (plusCount w) := by
  have hmono : ∀ a b : Fin (n + 2), b ≤ a → w a = true → w b = true := by
    intro a
    induction a using Fin.induction with
    | zero => intro b hb ha; rwa [le_antisymm hb (Fin.zero_le b)]
    | succ i ih =>
      intro b hb ha
      rcases hb.lt_or_eq with hlt | rfl
      · exact ih b (Fin.le_castSucc_iff.2 hlt) (h i ha)
      · exact ha
  funext a
  rw [eq_comm, plusFirst]
  rcases ha : w a with _ | _
  · simp only [decide_eq_false_iff_not, not_lt]
    calc plusCount w ≤ (Finset.Iio a).card := Finset.card_le_card fun b hb => by
          rw [Finset.mem_Iio, ← not_le]
          exact fun hab => by simp [hmono b a hab (Finset.mem_filter.1 hb).2] at ha
      _ = a := Fin.card_Iio a
  · simp only [decide_eq_true_eq]
    calc (a : ℕ) < (Finset.Iic a).card := by simp
      _ ≤ plusCount w := Finset.card_le_card fun b hb =>
          Finset.mem_filter.2 ⟨Finset.mem_univ b, hmono a b (Finset.mem_Iic.1 hb) ha⟩

/-- A colouring of non-zero weight has as many signs `+` as `-`. -/
theorem two_mul_plusCount {R : Type*} [CommRing R] {q : R} {l : ℕ} {D : PlanarMatching l 0}
    {w : Fin l → Bool} (h : spinWeight q D w ≠ 0) : 2 * plusCount w = l := by
  have hw := apply_mate_of_spinWeight_ne_zero h
  let f : Fin l → ℕ := fun a => if w a = true then 1 else 0
  have hc : plusCount w = ∑ a, f a := Finset.card_filter _ _
  calc 2 * plusCount w = ∑ a, f (D.mate a) + ∑ a, f a := by
        rw [show ∑ a, f (D.mate a) = ∑ a, f a from
          Equiv.sum_comp (Function.Involutive.toPerm _ D.mate_mate) f, ← two_mul, hc]
    _ = l := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun a _ => ?_).trans (by simp : ∑ _a : Fin l, 1 = l)
      simp only [f, hw a]
      cases w a <;> rfl

section Field

variable {K : Type*} [Field K] {q : Kˣ} {δ : K} {n p m : ℕ}

/-- For a morphism that all cups annihilate, the value times a sign power depends only on the
number of signs `+`. -/
theorem spinValue_mul_pow_eq (hδ : δ = q + ((q⁻¹ : Kˣ) : K))
    {x : TLCat.of δ (n + 2) ⟶ TLCat.of δ 0} (hx : ∀ i, diagram δ (cupAt i) ≫ x = 0)
    (w : Fin (n + 2) → Bool) :
    spinValue (q : K) x w * (-(q : K)) ^ plusSum w =
      spinValue (q : K) x (plusFirst (n + 2) (plusCount w)) *
        (-(q : K)) ^ plusSum (plusFirst (n + 2) (plusCount w)) := by
  induction hs : plusSum w using Nat.strong_induction_on generalizing w with
  | _ s ih =>
    by_cases h : ∃ i : Fin (n + 1), w i.succ = true ∧ w i.castSucc = false
    · obtain ⟨i, h₁, h₀⟩ := h
      have e₀ : skipEquiv i (inl 0) = i.castSucc := Fin.ext (by simp)
      have e₁ : skipEquiv i (inl 1) = i.succ := Fin.ext (by simp)
      obtain ⟨r, rfl⟩ : ∃ r, w = insertPair i false r :=
        ⟨_, (eq_insertPair i (by rw [e₀, e₁, h₀, h₁]; rfl)).trans (by rw [e₀, h₀])⟩
      have hsum : plusSum (insertPair i false r) = plusSum (insertPair i true r) + 1 := by
        have := plusSum_insertPair i true r
        have := plusSum_insertPair i false r
        simp only [if_true, Bool.false_eq_true, if_false] at *
        omega
      have hval := spinValue_cupAt_comp (q.inv_mul) hδ i x r
      rw [hx, map_zero, Pi.zero_apply] at hval
      have hrec := ih (plusSum (insertPair i true r)) (by omega) _ rfl
      rw [plusCount_insertPair] at hrec ⊢
      rw [← hrec, ← hs, hsum, pow_succ]
      linear_combination (q : K) * (-(q : K)) ^ plusSum (insertPair i true r) * hval +
        spinValue (q : K) x (insertPair i true r) * (-(q : K)) ^ plusSum (insertPair i true r) *
          q.inv_mul
    · push Not at h
      have hw := eq_plusFirst (w := w) fun i hi => Bool.eq_true_of_not_eq_false (h i hi)
      rw [← hs, ← hw]

/-- A morphism that all cups annihilate is fixed by one value. -/
theorem eq_zero_of_spinValue_plusFirst (hδ : δ = q + ((q⁻¹ : Kˣ) : K)) (hn : n + 2 = 2 * p)
    {x : TLCat.of δ (n + 2) ⟶ TLCat.of δ 0} (hx : ∀ i, diagram δ (cupAt i) ≫ x = 0)
    (h0 : spinValue (q : K) x (plusFirst (n + 2) p) = 0) : x = 0 := by
  refine eq_zero_of_spinValue_eq_zero (q : K) x fun w => ?_
  by_cases hc : plusCount w = p
  · have h := spinValue_mul_pow_eq hδ hx w
    rw [hc, h0, zero_mul, mul_eq_zero] at h
    exact h.resolve_right (pow_ne_zero _ (neg_ne_zero.2 q.ne_zero))
  · rw [spinValue_apply]
    refine Finset.sum_eq_zero fun D _ => mul_eq_zero_of_right _ ?_
    by_contra hD
    have := two_mul_plusCount hD
    omega

/-- The colourings with `p` signs `+`, all among the first `L` points. -/
def initialWords (l p L : ℕ) : Finset (Fin l → Bool) :=
  Finset.univ.filter fun w => plusCount w = p ∧ ∀ a : Fin l, L ≤ (a : ℕ) → w a = false

/-- A signed sum over initial words kills every matching once they cover more than half. -/
theorem sum_initialWords_spinWeight_eq_zero (q : Kˣ) {L : ℕ} (hL : n + 2 < 2 * L)
    (D : PlanarMatching (n + 2) 0) :
    ∑ w ∈ initialWords (n + 2) p L,
      ((-(q : K))⁻¹) ^ plusSum w * spinWeight (q : K) D w = 0 := by
  obtain ⟨a, ha, ha'⟩ : ∃ a : Fin (n + 2), (a : ℕ) < L ∧ (D.mate a : ℕ) < L := by
    by_contra! h
    have hmaps : (Finset.univ.filter fun a : Fin (n + 2) => (a : ℕ) < L).card ≤
        (Finset.univ.filter fun a : Fin (n + 2) => ¬(a : ℕ) < L).card :=
      Finset.card_le_card_of_injOn D.mate
        (fun a ha => by simpa using h a (by simpa using ha))
        ((Function.Involutive.injective D.mate_mate).injOn)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 2)))) fun a => (a : ℕ) < L
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at hsum
    rw [Fin.card_filter_val_lt] at hmaps
    omega
  obtain ⟨b, b', hb, hbb⟩ : ∃ b b' : Fin (n + 2), b < b' ∧ (b' : ℕ) < L ∧ D.mate b = b' := by
    rcases (D.mate_ne a).lt_or_gt with h | h
    exacts [⟨_, a, h, ha, mate_mate D a⟩, ⟨a, _, h, ha', rfl⟩]
  obtain ⟨i₀, j₀, -, hj, hij, hD⟩ := D.exists_mate_eq_succ hb hbb.2
  have hjL : (j₀ : ℕ) < L := lt_of_le_of_lt (Fin.le_def.1 hj) hbb.1
  obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), i.castSucc = i₀ := ⟨⟨i₀, by omega⟩, rfl⟩
  obtain rfl : i.succ = j₀ := Fin.ext (by simpa using hij.symm)
  obtain ⟨D', rfl⟩ := D.exists_eq_insertCap i (by rw [partner_inl_eq, hD])
  let τ := Equiv.swap (skipEquiv i (inl 0)) (skipEquiv i (inl 1))
  refine Finset.sum_involution (fun w _ => w ∘ τ) (fun w hw => ?_) (fun w hw hne => ?_)
    (fun w hw => ?_) (fun w _ => funext fun c => congrArg w (Equiv.swap_apply_self _ _ c))
  · by_cases hp : w (skipEquiv i (inl 1)) = !w (skipEquiv i (inl 0))
    · rw [eq_insertPair i hp]
      generalize w (skipEquiv i (inl 0)) = c
      generalize (fun x => w (skipEquiv i (inr x))) = r
      rw [insertPair_comp_swap, spinWeight_insertCap, spinWeight_insertCap]
      have := plusSum_insertPair i true r
      have := plusSum_insertPair i false r
      simp only [if_true, Bool.false_eq_true, if_false] at *
      have hsum : plusSum (insertPair i false r) = plusSum (insertPair i true r) + 1 := by omega
      have hq : (-(q : K))⁻¹ * q = -1 := by field_simp
      cases c <;> simp only [Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false,
        hsum, pow_succ] <;>
        linear_combination ((-(q : K))⁻¹) ^ plusSum (insertPair i true r) *
          spinWeight (q : K) D' r * hq
    · have hzero : ∀ v : Fin (n + 2) → Bool,
          v (skipEquiv i (inl 1)) ≠ (!v (skipEquiv i (inl 0))) →
            spinWeight (q : K) (insertCap i D') v = 0 := fun v hv => by
        by_contra h0
        apply hv
        rw [← apply_mate_of_spinWeight_ne_zero h0 (skipEquiv i (inl 0))]
        refine congrArg v ((eq_mate_iff _).2 ?_)
        exact inl_injective (by rw [← partner_inl_eq, insertCap_partner_inl]; rfl)
      rw [hzero w hp, hzero (w ∘ τ) fun h => hp ?_, mul_zero, mul_zero, add_zero]
      simp only [τ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
      rw [h, Bool.not_not]
  · intro heq
    have := congrFun heq (skipEquiv i (inl 0))
    simp only [τ, Function.comp_apply, Equiv.swap_apply_left] at this
    refine hne (mul_eq_zero_of_right _ ?_)
    by_contra h0
    have h' := apply_mate_of_spinWeight_ne_zero h0 (skipEquiv i (inl 0))
    rw [show (insertCap i D').mate (skipEquiv i (inl 0)) = skipEquiv i (inl 1) from
      inl_injective (by rw [← partner_inl_eq, insertCap_partner_inl]; rfl), this] at h'
    cases hw0 : w (skipEquiv i (inl 0)) <;> simp [hw0] at h'
  · simp only [initialWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨?_, fun c hc => ?_⟩
    · rw [← hw.1]
      simp only [plusCount, Finset.card_filter]
      exact Equiv.sum_comp τ fun c => if w c = true then 1 else 0
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
      · exact hw.2 c hc
      all_goals
        intro e
        rw [e, skipEquiv_inl] at hc
        simp only [Fin.val_succ] at hjL
        simp at hc
        omega

/-- The sum of `v ^ plusSum` over initial words is a coefficient of a product of linear
factors. -/
theorem sum_initialWords_pow (v : K) {l L r : ℕ} (hL : L ≤ l) (hp : p + r = L) :
    ∑ w ∈ initialWords l p L, v ^ plusSum w = (rootProd v L).coeff r := by
  classical
  let A : Finset (Fin l) := Finset.univ.map (Fin.castLEEmb hL)
  have hA : ∀ a : Fin l, a ∈ A ↔ (a : ℕ) < L := by
    intro a
    simp only [A, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨b, rfl⟩; exact b.isLt, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  have hprod : rootProd v L = ∏ a ∈ A, (Polynomial.X + Polynomial.C (v ^ (a : ℕ))) := by
    rw [Finset.prod_map, rootProd, ← Fin.prod_univ_eq_prod_range]
    rfl
  have hcard : A.card = L := by simp [A]
  rw [hprod, Finset.prod_X_add_C_coeff _ _ (by omega), hcard, show L - r = p by omega]
  refine Finset.sum_bij' (fun w _ => Finset.univ.filter fun a => w a = true)
    (fun t _ => fun a => decide (a ∈ t)) (fun w hw => ?_) (fun t ht => ?_) (fun w _ => ?_)
    (fun t _ => ?_) fun w _ => ?_
  · simp only [initialWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine Finset.mem_powersetCard.2 ⟨fun a ha => (hA a).2 ?_, hw.1⟩
    by_contra hlt
    simp [hw.2 a (not_lt.1 hlt)] at ha
  · rw [Finset.mem_powersetCard] at ht
    simp only [initialWords, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simpa [plusCount] using ht.2, fun a ha => ?_⟩
    simpa using fun hmem => not_lt.2 ha ((hA a).1 (ht.1 hmem))
  · funext a; simp
  · ext a; simp
  · rw [Finset.prod_pow_eq_pow_sum, Finset.sum_filter]
    rfl

variable [CharZero K]

/-- A non-zero morphism that all cups annihilate lives on `2 (m - 1)` points. -/
theorem eq_two_mul_of_forall_cupAt_comp_eq_zero (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) (hδ : δ = q + ((q⁻¹ : Kˣ) : K))
    {x : TLCat.of δ (n + 2) ⟶ TLCat.of δ 0} (hx : ∀ i, diagram δ (cupAt i) ≫ x = 0)
    (hne : x ≠ 0) : n + 2 = 2 * (m - 1) := by
  obtain ⟨D, -⟩ : ∃ D, (basis δ (n + 2) 0).repr x D ≠ 0 := by
    by_contra! h
    exact hne ((basis δ _ 0).repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨p, hp⟩ := even_add_of_planarMatching D
  by_contra hpm
  obtain ⟨r, hr, hrp, hcoeff⟩ : ∃ r, 0 < r ∧ r ≤ p ∧
      (rootProd ((q : K) ^ 2)⁻¹ (p + r)).coeff r ≠ 0 := by
    have hv := hq.inv
    by_cases hdvd : m ∣ p + 1
    · obtain ⟨a, ha⟩ := hdvd
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := by
        rcases a with _ | _ | a
        · simp at ha
        · simp at ha; omega
        · exact ⟨a, rfl⟩
      rw [Nat.mul_comm] at ha
      have e : p + m = (a' + 1 + 1) * m + (m - 1) := by rw [add_mul, add_mul] at *; omega
      refine ⟨m, by omega, by rw [add_mul] at ha; omega, ?_⟩
      rw [e]
      exact coeff_self_rootProd_ne_zero hv (by omega) _
    · exact ⟨1, by omega, by omega, coeff_one_rootProd_ne_zero hv hm hdvd⟩
  have hzero : ∑ w ∈ initialWords (n + 2) p (p + r),
      ((-(q : K))⁻¹) ^ plusSum w * spinValue (q : K) x w = 0 := by
    simp only [spinValue_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun E _ => ?_
    simp only [mul_left_comm _ ((basis δ (n + 2) 0).repr x E), ← Finset.mul_sum]
    rw [sum_initialWords_spinWeight_eq_zero q (by omega) E, mul_zero]
  set κ := spinValue (q : K) x (plusFirst (n + 2) p) *
    (-(q : K)) ^ plusSum (plusFirst (n + 2) p) with hκ
  have hterm : ∀ w ∈ initialWords (n + 2) p (p + r),
      ((-(q : K))⁻¹) ^ plusSum w * spinValue (q : K) x w =
        κ * (((q : K) ^ 2)⁻¹) ^ plusSum w := by
    intro w hw
    simp only [initialWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h := spinValue_mul_pow_eq hδ hx w
    rw [hw.1] at h
    rw [hκ, ← h, show ((q : K) ^ 2)⁻¹ = (-(q : K))⁻¹ * (-(q : K))⁻¹ by
      rw [← mul_inv]; ring_nf, mul_pow, inv_pow]
    field_simp [pow_ne_zero _ (neg_ne_zero.2 q.ne_zero)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_initialWords_pow _ (by omega) rfl,
    mul_eq_zero] at hzero
  have h0 := hzero.resolve_right hcoeff
  rw [hκ, mul_eq_zero] at h0
  exact hne (eq_zero_of_spinValue_plusFirst hδ (p := p) (by omega) hx
    (h0.resolve_right (pow_ne_zero _ (neg_ne_zero.2 q.ne_zero))))

omit [CharZero K] in
/-- Two morphisms that all cups annihilate are proportional. -/
theorem exists_eq_smul_of_forall_cupAt_comp_eq_zero (hδ : δ = q + ((q⁻¹ : Kˣ) : K))
    (hn : n + 2 = 2 * p) {x y : TLCat.of δ (n + 2) ⟶ TLCat.of δ 0}
    (hx : ∀ i, diagram δ (cupAt i) ≫ x = 0) (hy : ∀ i, diagram δ (cupAt i) ≫ y = 0)
    (hne : x ≠ 0) : ∃ c : K, y = c • x := by
  let w := plusFirst (n + 2) p
  have hxw : spinValue (q : K) x w ≠ 0 := fun h =>
    hne (eq_zero_of_spinValue_plusFirst hδ hn hx h)
  refine ⟨spinValue (q : K) y w / spinValue (q : K) x w, sub_eq_zero.1 ?_⟩
  refine eq_zero_of_spinValue_plusFirst (q := q) hδ hn (fun i => ?_) ?_
  · simp [Preadditive.comp_sub, hx i, hy i]
  · simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hxw, sub_self]

end Field

end Canon.TL
