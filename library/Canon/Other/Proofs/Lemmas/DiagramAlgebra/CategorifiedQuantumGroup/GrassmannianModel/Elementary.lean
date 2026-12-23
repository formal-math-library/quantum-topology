import Canon.Other.Proofs.Lemmas.Algebra.ResidueSums
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.GrassmannianModel.Basic

/-!
# Circles, bubbles and sideways crossings in the Grassmannian model

A bubble of degree `j` in a region with the subset `S` is the coefficient of `X ^ j` in the
expansion at infinity of the quotient of the products over the complement and over `S`, or of its
inverse; the sideways crossings are read off their definition as rotated crossings.
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

namespace GrassmannianModel

open Generator SignedIndex ResidueSums
open GradedTwoQuiver hiding degree source target

variable {N : ℕ} {K : Type*} [Field K] (x : Fin N → K) {k : Type*} [CommRing k] [Algebra k K]
  {S : Finset (Fin N)}

lemma coroot_apply (i : Fin 1) (w : ℤ) : sl2RootDatum.coroot i w = w := rfl

lemma root_apply (i : Fin 1) : sl2RootDatum.root i = 2 := rfl

lemma place_nil_nil (f : List (Fin N) →₀ K) : place [] [] f = f := by
  simp [place, show (fun m : List (Fin N) => m) = id from rfl]

variable {x}

/-- The weight of the upward edge into `S`. -/
lemma edgeWeight_erase {a : Fin N} (ha : a ∈ S) :
    edgeWeight x (S.erase a) a =
      (∏ t ∈ Sᶜ, (x a - x t)) / ∏ t ∈ S.erase a, (x a - x t) := by
  rw [edgeWeight, Finset.insert_erase ha]

/-- The inverse weight of the upward edge out of `S`. -/
lemma inv_edgeWeight {a : Fin N} :
    (edgeWeight x S a)⁻¹ = (∏ t ∈ S, (x a - x t)) / ∏ t ∈ Sᶜ.erase a, (x a - x t) := by
  rw [edgeWeight, inv_div, Finset.compl_insert]

variable (hx : Function.Injective x)

include hx in
lemma edgeWeight_ne_zero {a : Fin N} (ha : a ∉ S) : edgeWeight x S a ≠ 0 := by
  refine div_ne_zero ?_ ?_ <;> refine Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2
      fun e => ?_
  · obtain rfl := hx e
    simp at ht
  · exact ha (hx e ▸ ht)

include hx in
/-- Adding `a` below an edge divides its weight by the square of the difference. -/
lemma edgeWeight_insert {a b : Fin N} (hab : a ≠ b) (ha : a ∉ S) :
    edgeWeight x (insert a S) b = edgeWeight x S b / (x b - x a) ^ 2 := by
  have h : (insert b S)ᶜ = insert a (insert b (insert a S))ᶜ := by
    ext t
    by_cases ht : t = a
    · subst ht; simp [hab, ha]
    · simp [ht]
  have hne : x b - x a ≠ 0 := sub_ne_zero.2 fun e => hab (hx e).symm
  rw [edgeWeight, edgeWeight, h, Finset.prod_insert ha,
    Finset.prod_insert (show a ∉ (insert b (insert a S))ᶜ by simp)]
  field_simp

/-- A clockwise circle is a sum of residues. -/
lemma act_clockwiseCircle (i : Fin 1) (m : ℕ) :
    act x S (clockwiseCircle k sl2RootDatum i m) (Finsupp.single [] 1) =
      residueSum x S Sᶜ m • Finsupp.single [] 1 := by
  have hdot : ∀ (a : Fin N) (n : ℕ),
      (sliceMap x S ⟨[], dot (pos i), [neg i]⟩ ^ n) (Finsupp.single [a, a] (1 : K)) =
        x a ^ n • Finsupp.single [a, a] 1 := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        show [a, a] = [] ++ [a] ++ [a] from rfl, sliceMap_single x [] [neg i]
            (dot (pos i)) [a] rfl rfl]
      simp [genValue, place_single, pow_succ]
  rw [clockwiseCircle, act_mul, act_mul, act_slice, act_slice, act_pow, act_slice,
    show Finsupp.single ([] : List (Fin N)) (1 : K) = Finsupp.single ([] ++ [] ++ []) 1 from rfl,
    sliceMap_single x [] [] (cup (pos i)) [] rfl rfl, one_smul, place_nil_nil]
  simp only [genValue, region, map_sum, residueSum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finsupp.smul_single_one, map_smul, map_smul, hdot, map_smul,
    show [a, a] = [] ++ [a, a] ++ [] from rfl, sliceMap_single x [] [] (cap (pos i)) [] rfl rfl]
  simp [genValue, place_single, edgeWeight_erase ha]
  ring_nf

/-- A counterclockwise circle is a sum of residues over the complement. -/
lemma act_counterclockwiseCircle (i : Fin 1) (m : ℕ) :
    act x S (counterclockwiseCircle k sl2RootDatum i m) (Finsupp.single [] 1) =
      residueSum x Sᶜ S m • Finsupp.single [] 1 := by
  have hdot : ∀ (a : Fin N) (n : ℕ),
      (sliceMap x S ⟨[neg i], dot (pos i), []⟩ ^ n) (Finsupp.single [a, a] (1 : K)) =
        x a ^ n • Finsupp.single [a, a] 1 := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        show [a, a] = [a] ++ [a] ++ [] from rfl, sliceMap_single x [neg i] []
            (dot (pos i)) [] rfl rfl]
      simp [genValue, place_single, pow_succ]
  rw [counterclockwiseCircle, act_mul, act_mul, act_slice, act_slice, act_pow, act_slice,
    show Finsupp.single ([] : List (Fin N)) (1 : K) = Finsupp.single ([] ++ [] ++ []) 1 from rfl,
    sliceMap_single x [] [] (cup (neg i)) [] rfl rfl, one_smul, place_nil_nil]
  simp only [genValue, region, map_sum, residueSum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hdot, map_smul,
    show [a, a] = [] ++ [a, a] ++ [] from rfl, sliceMap_single x [] [] (cap (neg i)) [] rfl rfl]
  simp [genValue, region, place_single, inv_edgeWeight, mul_div_assoc]

/-- The weight of the regions carrying the subset `S`. -/
def weight (S : Finset (Fin N)) : ℤ := 2 * S.card - N

lemma card_compl_sub_card (S : Finset (Fin N)) : ((Sᶜ).card : ℤ) - S.card = -weight S := by
  have : S.card + (Sᶜ).card = N := by simp [Finset.card_add_card_compl]
  simp only [weight]
  omega

include hx in
lemma act_clockwiseCircle_eq (i : Fin 1) (m : ℕ) :
    act x S (clockwiseCircle k sl2RootDatum i m) (Finsupp.single [] 1) =
      coeffInt (ratioSeries x Sᶜ S) (m + 1 - weight S) • Finsupp.single [] 1 := by
  rw [act_clockwiseCircle, residueSum_eq hx]
  congr 2
  have := card_compl_sub_card S
  omega

include hx in
lemma act_counterclockwiseCircle_eq (i : Fin 1) (m : ℕ) :
    act x S (counterclockwiseCircle k sl2RootDatum i m) (Finsupp.single [] 1) =
      coeffInt (ratioSeries x S Sᶜ) (m + 1 + weight S) • Finsupp.single [] 1 := by
  rw [act_counterclockwiseCircle, residueSum_eq hx]
  congr 2
  have := card_compl_sub_card S
  omega

omit [Algebra k K] in
/-- The recursion of the inverse of a series with constant term one. -/
lemma coeff_succ_of_mul_eq_one {f g : PowerSeries K} (h : f * g = 1)
    (hg : PowerSeries.coeff 0 g = 1) (j : ℕ) :
    PowerSeries.coeff (j + 1) f =
      -∑ l : Fin (j + 1), PowerSeries.coeff l f * PowerSeries.coeff (j + 1 - l) g := by
  have e := congrArg (PowerSeries.coeff (j + 1)) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Nat.sub_self, hg, mul_one, PowerSeries.coeff_one,
    if_neg j.succ_ne_zero, Finset.sum_range] at e
  linear_combination e

include hx in
/-- The value of a clockwise bubble. -/
lemma act_clockwiseBubble (i : Fin 1) (j : ℕ) :
    act x S (clockwiseBubble k sl2RootDatum i (weight S) j) (Finsupp.single [] 1) =
      PowerSeries.coeff j (ratioSeries x Sᶜ S) • Finsupp.single [] 1 := by
  by_cases h : 0 ≤ weight S - 1 + j
  · rw [clockwiseBubble, if_pos (show 0 ≤ sl2RootDatum.coroot i (weight S) - 1 + (j : ℤ) from h),
        coroot_apply,
      act_clockwiseCircle_eq hx, coeffInt, if_pos (by omega)]
    congr 3
    omega
  · rw [clockwiseBubble, if_neg (show ¬ 0 ≤ sl2RootDatum.coroot i (weight S) - 1 + (j : ℤ) from h)]
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simp [fakeClockwiseBubble, coeff_zero_ratioSeries]
      | succ j =>
        rw [fakeClockwiseBubble, act_neg, act_sum,
          coeff_succ_of_mul_eq_one (ratioSeries_mul_ratioSeries Sᶜ S) (coeff_zero_ratioSeries _ _),
          LinearMap.neg_apply, LinearMap.sum_apply, neg_smul, Finset.sum_smul]
        refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
        rw [act_mul, ih l l.2 (by omega), map_smul, act_counterclockwiseCircle_eq hx, smul_smul,
          coeffInt, coroot_apply, if_pos (by omega)]
        congr 4
        omega

include hx in
/-- The value of a counterclockwise bubble. -/
lemma act_counterclockwiseBubble (i : Fin 1) (j : ℕ) :
    act x S (counterclockwiseBubble k sl2RootDatum i (weight S) j) (Finsupp.single [] 1) =
      PowerSeries.coeff j (ratioSeries x S Sᶜ) • Finsupp.single [] 1 := by
  by_cases h : 0 ≤ -weight S - 1 + j
  · rw [counterclockwiseBubble, if_pos (show 0 ≤ -sl2RootDatum.coroot i (weight S) - 1 + (j : ℤ) from h), coroot_apply,
      act_counterclockwiseCircle_eq hx, coeffInt, if_pos (by omega)]
    congr 3
    omega
  · rw [counterclockwiseBubble, if_neg (show ¬ 0 ≤ -sl2RootDatum.coroot i (weight S) - 1 + (j : ℤ) from h)]
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simp [fakeCounterclockwiseBubble, coeff_zero_ratioSeries]
      | succ j =>
        rw [fakeCounterclockwiseBubble, act_neg, act_sum,
          coeff_succ_of_mul_eq_one (ratioSeries_mul_ratioSeries S Sᶜ) (coeff_zero_ratioSeries _ _),
          LinearMap.neg_apply, LinearMap.sum_apply, neg_smul, Finset.sum_smul]
        refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
        rw [act_mul, ih l l.2 (by omega), map_smul, act_clockwiseCircle_eq hx, smul_smul,
          coeffInt, coroot_apply, if_pos (by omega)]
        congr 4
        omega

/-- A dot power on a strand multiplies by the power of its label. -/
lemma act_dotAt_pow (l r : SignedSequence (Fin 1)) (s : SignedIndex (Fin 1))
    {p : List (Fin N)} (a : Fin N) (q : List (Fin N)) (hp : p.length = l.length) (n : ℕ) :
    (act x S (dotAt k sl2RootDatum l s r) ^ n) (Finsupp.single (p ++ [a] ++ q) 1) =
      x a ^ n • Finsupp.single (p ++ [a] ++ q) 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, dotAt, act_slice,
      sliceMap_single x l r (dot s) q hp rfl]
    simp [genValue, place_single, pow_succ]

variable (x)

/-- The value of the crossing from `E F` to `F E`. -/
lemma act_crossEF (i j : Fin 1) {a b : Fin N} (h : IsState S [pos i, neg j] [a, b]) :
    act x S (crossEF k sl2RootDatum i j) (Finsupp.single [a, b] 1) =
      if a = b then ∑ c ∈ Sᶜ, Finsupp.single [c, c] (x c - x a)⁻¹
      else Finsupp.single [b, a] (x b - x a)⁻¹ := by
  obtain ⟨⟨-, hb⟩, ha⟩ := h
  simp only [region, step, CanStep] at ha hb
  rw [Finset.mem_erase, not_and] at ha
  rw [crossEF, act_mul, act_mul, act_slice, act_slice, act_slice,
    show [a, b] = [] ++ [] ++ [a, b] from rfl,
    sliceMap_single x [] [pos i, neg j] (cup (neg j)) [a, b] rfl rfl, one_smul]
  simp only [genValue, region, step, map_sum, place_single]
  have hterm : ∀ c : Fin N,
      sliceMap x S ⟨[neg j, pos i], cap (pos j), []⟩
        (sliceMap x S ⟨[neg j], crossUp j i, [neg j]⟩ (Finsupp.single ([] ++ [c, c] ++ [a, b]) 1)) =
      (if a = b then Finsupp.single [c, c] (x c - x a)⁻¹ else 0) +
        if c = b then Finsupp.single [c, a] (x c - x a)⁻¹ else 0 := by
    intro c
    rw [show ([] ++ [c, c] ++ [a, b] : List (Fin N)) = [c] ++ [c, a] ++ [b] from rfl,
      sliceMap_single x [neg j] [neg j] (crossUp j i) [b] rfl rfl, one_smul]
    simp only [genValue, map_add, place_single]
    rw [show ([c] ++ [c, a] ++ [b] : List (Fin N)) = [c, c] ++ [a, b] ++ [] from rfl,
      show ([c] ++ [a, c] ++ [b] : List (Fin N)) = [c, a] ++ [c, b] ++ [] from rfl,
      sliceMap_single x [neg j, pos i] [] (cap (pos j)) [] rfl rfl,
      sliceMap_single x [neg j, pos i] [] (cap (pos j)) [] rfl rfl]
    congr 1 <;> simp only [genValue] <;> split_ifs <;> simp [place_single]
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Finset.insert_erase hb]
    simp [hb]
  · simp [hab, Ne.symm hab]

/-- The value of the crossing from `F E` to `E F`. -/
lemma act_crossFE (i j : Fin 1) {b a : Fin N} (h : IsState S [neg i, pos j] [b, a]) :
    act x S (crossFE k sl2RootDatum i j) (Finsupp.single [b, a] 1) =
      if a = b then ∑ c ∈ S, Finsupp.single [c, c]
        (edgeWeight x (S.erase c) c * (x a - x c)⁻¹ * (edgeWeight x S a)⁻¹)
      else Finsupp.single [a, b] (edgeWeight x (S.erase b) b * (x a - x b)⁻¹ *
        (edgeWeight x (insert a (S.erase b)) b)⁻¹) := by
  obtain ⟨⟨-, ha⟩, hb⟩ := h
  simp only [region, step, CanStep, Finset.mem_insert] at ha hb
  rw [crossFE, act_mul, act_mul, act_slice, act_slice, act_slice,
    show [b, a] = [b, a] ++ [] ++ [] from rfl,
    sliceMap_single x [neg i, pos j] [] (cup (pos i)) [] rfl rfl, one_smul]
  simp only [genValue, region, map_sum, place_single]
  have hterm : ∀ c ∈ S, ∀ g : K,
      sliceMap x S ⟨[], cap (neg i), [pos j, neg i]⟩
        (sliceMap x S ⟨[neg i], crossUp j i, [neg i]⟩
          (Finsupp.single ([b, a] ++ [c, c] ++ []) g)) =
      (if a = b then Finsupp.single [c, c] (g * (x a - x c)⁻¹ * (edgeWeight x S a)⁻¹) else 0) +
        if c = b then Finsupp.single [a, c] (g * (x a - x c)⁻¹ *
          (edgeWeight x (insert a (S.erase c)) b)⁻¹) else 0 := by
    intro c hc g
    rw [show ([b, a] ++ [c, c] ++ [] : List (Fin N)) = [b] ++ [a, c] ++ [c] from rfl,
      sliceMap_single x [neg i] [neg i] (crossUp j i) [c] rfl rfl]
    simp only [genValue, map_smul, map_add, place_single, smul_add]
    rw [show ([b] ++ [a, c] ++ [c] : List (Fin N)) = [] ++ [b, a] ++ [c, c] from rfl,
      show ([b] ++ [c, a] ++ [c] : List (Fin N)) = [] ++ [b, c] ++ [a, c] from rfl,
      sliceMap_single x [] [pos j, neg i] (cap (neg i)) [c, c] rfl rfl,
      sliceMap_single x [] [pos j, neg i] (cap (neg i)) [a, c] rfl rfl]
    simp only [genValue, region, step, Finset.insert_erase hc]
    congr 1
    · by_cases hab : a = b
      · subst hab; simp [place_single, mul_assoc]
      · simp [hab, Ne.symm hab]
    · by_cases hcb : c = b
      · subst hcb; simp [place_single, mul_assoc]
      · simp [hcb, Ne.symm hcb]
  rw [Finset.sum_congr rfl fun c hc => hterm c hc _, Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hab : a = b
  · subst hab
    simp [ha]
  · have hbS : b ∈ S := hb.resolve_left (Ne.symm hab)
    simp [hab, hbS]

end GrassmannianModel

end CategorifiedQuantumGroup

end Canon
