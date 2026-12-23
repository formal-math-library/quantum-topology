/-
The signed product of differences of labelled variables.
-/
import Canon.Lemmas.YangianWord.Block
import Canon.Lemmas.YangianWord.Interpolation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Signed Vandermonde products

With all pair constants zero the pair product of a word does not depend on the order.  This is
the product of differences of the variables of a set of labels, and it absorbs sums over the
letter standing first or last of a block.

## Main declarations

* `YangianWord.vdm i s`: the product for a set of labels of one colour.
* `YangianWord.sum_first_eq`, `YangianWord.sum_serre_eq`: the two summation identities.
-/

noncomputable section

open MvPolynomial

namespace YangianWord

variable {K : Type*} [CommRing K] {ι : Type*}

/-- With zero constants a pair factor is symmetric. -/
theorem pairFactor_zero_comm (x y : ι × ℕ) :
    pairFactor (K := K) (fun _ _ => 0) x y = pairFactor (fun _ _ => 0) y x := by
  unfold pairFactor pairSign
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · rw [if_pos h, if_neg h.not_gt]; simp
  · rw [h]
  · rw [if_neg h.not_gt, if_pos h]; simp

/-- With zero constants the pair product depends only on the letters. -/
theorem pairProd_zero_perm {w w' : List (ι × ℕ)} (h : w.Perm w') :
    pairProd (K := K) (fun _ _ => 0) w = pairProd (fun _ _ => 0) w' := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [pairProd, ih, (h.map _).prod_eq]
  | swap x y w =>
    simp only [pairProd, List.map_cons, List.prod_cons, pairFactor_zero_comm x y]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The signed product of differences of the variables of a set of labels. -/
def vdm (K : Type*) [CommRing K] {ι : Type*} (i : ι) (s : Finset ℕ) : MvPolynomial ℕ K :=
  pairProd (fun _ _ => 0) (s.toList.map fun a => (i, a))

@[simp] theorem vdm_empty (i : ι) : vdm K i ∅ = 1 := by simp [vdm, pairProd]

/-- Splitting off one label from the product of differences. -/
theorem vdm_eq_mul_erase (i : ι) {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) :
    vdm K i s = (∏ z ∈ s.erase a, pairSign (i, a) (i, z) * (X a - X z)) * vdm K i (s.erase a) := by
  have hperm : s.toList.Perm (a :: (s.erase a).toList) := by
    rw [List.perm_ext_iff_of_nodup s.nodup_toList (List.nodup_cons.2 ⟨by simp, (s.erase a).nodup_toList⟩)]
    intro b
    by_cases h : b = a <;> simp [h, ha]
  rw [vdm, pairProd_zero_perm (hperm.map _), List.map_cons, pairProd, List.map_map, vdm,
    Finset.prod_map_toList]
  congr 1
  exact Finset.prod_congr rfl fun z _ => by simp [pairFactor]

variable {K : Type*} [Field K] [CharZero K] {ι : Type*}

omit [CharZero K] in
/-- Distinct variables differ. -/
theorem X_sub_X_ne_zero {a z : ℕ} (h : a ≠ z) : (X a - X z : MvPolynomial ℕ K) ≠ 0 :=
  sub_ne_zero.2 fun he => h (MvPolynomial.X_injective he)

omit [CharZero K] in
/-- A weighted sum over the letter split off, computed by the interpolation sum of the weights. -/
theorem sum_weight_mul_vdm_erase (i : ι) (s : Finset ℕ) (N : ℕ → MvPolynomial ℕ K)
    (κ : MvPolynomial ℕ K)
    (hκ : ∀ v : ℕ → FractionRing (MvPolynomial ℕ K),
      (∀ a, v a = algebraMap (MvPolynomial ℕ K) _ (X a)) → Set.InjOn v s →
      ∑ a ∈ s, algebraMap (MvPolynomial ℕ K) _ (N a) / ∏ z ∈ s.erase a, (v a - v z)
        = algebraMap (MvPolynomial ℕ K) _ κ) :
    ∑ a ∈ s, (∏ z ∈ s.erase a, pairSign (i, a) (i, z)) * N a * vdm K i (s.erase a)
      = κ * vdm K i s := by
  set φ := algebraMap (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  refine hφ ?_
  rw [map_sum, map_mul, ← hκ (fun a => φ (X a)) (fun _ => rfl)
    (fun a _ b _ h => MvPolynomial.X_injective (hφ h)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hne : (∏ z ∈ s.erase a, (φ (X a) - φ (X z))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun z hz => by
    rw [← map_sub, map_ne_zero_iff φ hφ]
    exact X_sub_X_ne_zero (Finset.ne_of_mem_erase hz).symm
  rw [vdm_eq_mul_erase i ha, Finset.prod_mul_distrib]
  simp only [map_mul, map_prod, map_sub]
  field_simp

/-- Summing over the first letter of a symmetrised block of one colour. -/
theorem sum_first_eq (B : ι → ι → K) (i : ι) (hd : B i i ≠ 0) (s : Finset ℕ) :
    ∑ a ∈ s, (∏ z ∈ s.erase a, pairFactor B (i, a) (i, z)) * vdm K i (s.erase a)
      = (s.card : MvPolynomial ℕ K) * vdm K i s := by
  rw [← sum_weight_mul_vdm_erase i s (fun a => ∏ z ∈ s.erase a, (X a - X z - C (B i i))) _ ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.prod_mul_distrib]; rfl
  · intro v hv hinj
    have : CharZero (FractionRing (MvPolynomial ℕ K)) :=
      charZero_of_injective_ringHom (IsFractionRing.injective (MvPolynomial ℕ K) _)
    rw [map_natCast, ← sum_prod_sub_div v (algebraMap (MvPolynomial ℕ K) _ (C (B i i)))
      (by rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]; simpa using hd) hinj]
    simp only [map_prod, map_sub, hv]

/-- Summing over the letter standing first or last of a Serre block. -/
theorem sum_serre_eq (B : ι → ι → K) (hB : ∀ i j, B i j = B j i) (i j : ι) (hd : B i i ≠ 0)
    (s : Finset ℕ) (y : ℕ) (hy : ∀ a ∈ s, a < y) :
    ∑ a ∈ s, (pairFactor B (i, a) (j, y) * (∏ z ∈ s.erase a, pairFactor B (i, a) (i, z))
        - (∏ z ∈ s.erase a, pairFactor B (i, z) (i, a)) * pairFactor B (j, y) (i, a))
          * vdm K i (s.erase a)
      = C (-(s.card : K) * ((s.card - 1) * B i i + 2 * B i j)) * vdm K i s := by
  rw [← sum_weight_mul_vdm_erase i s
    (fun a => (X a - X y - C (B i j)) * ∏ z ∈ s.erase a, (X a - X z - C (B i i))
      - (X a - X y + C (B i j)) * ∏ z ∈ s.erase a, (X a - X z + C (B i i))) _ ?_]
  · refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    have h : a < y := hy a ha
    have hfl : ∀ z ∈ s.erase a, pairFactor B (i, z) (i, a)
        = pairSign (i, a) (i, z) * (X a - X z + C (B i i)) := fun z hz => by
      unfold pairFactor pairSign
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hz) with h' | h'
      · rw [if_pos h', if_neg h'.not_gt]; ring
      · rw [if_neg h'.not_gt, if_pos h']; ring
    rw [Finset.prod_congr rfl hfl, Finset.prod_mul_distrib, show
      (∏ z ∈ s.erase a, pairFactor B (i, a) (i, z))
        = ∏ z ∈ s.erase a, pairSign (i, a) (i, z) * (X a - X z - C (B i i)) from rfl,
      Finset.prod_mul_distrib]
    unfold pairFactor pairSign
    simp only
    rw [if_pos h, if_neg h.not_gt, hB j i]
    ring
  · intro v hv hinj
    have : CharZero (FractionRing (MvPolynomial ℕ K)) :=
      charZero_of_injective_ringHom (IsFractionRing.injective (MvPolynomial ℕ K) _)
    have := sum_serre_div v (algebraMap (MvPolynomial ℕ K) _ (C (B i i)))
      (by rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]; simpa using hd)
      (v y) (algebraMap (MvPolynomial ℕ K) _ (C (B i j))) hinj
    simp only [map_sub, map_mul, map_add, map_prod, hv, map_neg, map_natCast, map_one,
      map_ofNat] at this ⊢
    exact this

end YangianWord
