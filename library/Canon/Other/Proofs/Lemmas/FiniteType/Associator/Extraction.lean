import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

/-!
# Extracting the multilinear part of a polynomial function of natural numbers

Values of a polynomial function of several natural arguments, of degree at most `M` in each,
determine its multilinear coefficient through the weights `linearWeight`.
-/

open Finset Polynomial

namespace Canon.Multilinear

variable (k : Type*) [Field k] [CharZero k] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] {M : ℕ}

/-- The weights with `∑ s, linearWeight s * f s = f.coeff 1` for polynomials of degree at most
`M`. -/
noncomputable def linearWeight (M : ℕ) (s : Fin (M + 1)) : k :=
  (Lagrange.basis (Finset.univ : Finset (Fin (M + 1))) (fun i => ((i : ℕ) : k)) s).coeff 1

theorem sum_linearWeight_mul_pow {a : ℕ} (h : a ≤ M) :
    ∑ s, linearWeight k M s * ((s : ℕ) : k) ^ a = if a = 1 then 1 else 0 := by
  have hv : Set.InjOn (fun i : Fin (M + 1) => ((i : ℕ) : k))
      ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))) :=
    fun i _ j _ e => Fin.val_injective (Nat.cast_injective e)
  have e := congrArg (fun P : k[X] => P.coeff 1)
    (Lagrange.eq_interpolate (f := X ^ a) hv (by
      rw [degree_X_pow, card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le h))
  simp only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow,
    eval_X] at e
  rw [show (if a = 1 then (1 : k) else 0) = if 1 = a then 1 else 0 by simp [eq_comm], e]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

variable (ι M) in
/-- The functions of `ι`-indexed natural arguments that are polynomial of degree at most `M` in
each argument. -/
def boundedPoly (W : Type*) [AddCommGroup W] [Module k W] : Submodule k ((ι → ℕ) → W) :=
  Submodule.span k {P | ∃ (b : ι → ℕ) (w : W), (∀ i, b i ≤ M) ∧
    P = fun u => (∏ i, ((u i : ℕ) : k) ^ b i) • w}

omit [CharZero k] [DecidableEq ι] in
/-- Two linear operations agree on polynomial functions if they do on monomials. -/
theorem eqOn_boundedPoly (A B : ((ι → ℕ) → W) →ₗ[k] W')
    (h : ∀ (b : ι → ℕ) (w : W), (∀ i, b i ≤ M) →
      A (fun u => (∏ i, ((u i : ℕ) : k) ^ b i) • w) =
        B (fun u => (∏ i, ((u i : ℕ) : k) ^ b i) • w)) {P : (ι → ℕ) → W}
    (hP : P ∈ boundedPoly k ι M W) : A P = B P :=
  LinearMap.eqOn_span' (f := A) (g := B) (by
    rintro _ ⟨b, w, hb, rfl⟩
    exact h b w hb) hP

omit [CharZero k] [DecidableEq ι] in
/-- A linear map takes polynomial functions to polynomial functions. -/
theorem map_mem_boundedPoly (f : W →ₗ[k] W') {P : (ι → ℕ) → W}
    (hP : P ∈ boundedPoly k ι M W) : (fun u => f (P u)) ∈ boundedPoly k ι M W' := by
  refine Submodule.span_le (p := (boundedPoly k ι M W').comap (f.compLeft (ι → ℕ))) |>.2 ?_ hP
  rintro _ ⟨b, w, hb, rfl⟩
  exact Submodule.subset_span ⟨b, f w, hb, funext fun u => map_smul f _ _⟩

omit [CharZero k] [DecidableEq ι] in
/-- Renaming the arguments of a polynomial function. -/
theorem comp_equiv_mem_boundedPoly [Fintype κ] (e : κ ≃ ι) {P : (ι → ℕ) → W}
    (hP : P ∈ boundedPoly k ι M W) :
    (fun v : κ → ℕ => P (v ∘ e.symm)) ∈ boundedPoly k κ M W := by
  refine Submodule.span_le (p := (boundedPoly k κ M W).comap
    (LinearMap.funLeft k W fun v : κ → ℕ => v ∘ e.symm)) |>.2 ?_ hP
  rintro _ ⟨b, w, hb, rfl⟩
  refine Submodule.subset_span ⟨b ∘ e, w, fun i => hb _, funext fun v => ?_⟩
  simp only [LinearMap.funLeft_apply]
  rw [← e.prod_comp]
  simp

variable (ι) in
/-- The multilinear coefficient of a polynomial function. -/
noncomputable def extract (M : ℕ) : ((ι → ℕ) → W) →ₗ[k] W :=
  ∑ s : ι → Fin (M + 1), (∏ i, linearWeight k M (s i)) • LinearMap.proj fun i => (s i : ℕ)

omit [CharZero k] in
theorem extract_apply (P : (ι → ℕ) → W) :
    extract k ι M P =
      ∑ s : ι → Fin (M + 1), (∏ i, linearWeight k M (s i)) • P fun i => (s i : ℕ) := by
  simp [extract]

omit [CharZero k] in
theorem map_extract (f : W →ₗ[k] W') (P : (ι → ℕ) → W) :
    f (extract k ι M P) = extract k ι M fun u => f (P u) := by
  simp [extract_apply]

theorem extract_monomial {b : ι → ℕ} (hb : ∀ i, b i ≤ M) (w : W) :
    extract k ι M (fun u => (∏ i, ((u i : ℕ) : k) ^ b i) • w) =
      (if ∀ i, b i = 1 then (1 : k) else 0) • w := by
  simp only [extract_apply, smul_smul, ← Finset.prod_mul_distrib, ← Finset.sum_smul,
    ← Fintype.prod_sum fun i s => linearWeight k M s * ((s : ℕ) : k) ^ b i,
    sum_linearWeight_mul_pow k (hb _)]
  congr 1
  by_cases h : ∀ i, b i = 1
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

section Diagonal

variable [Fintype κ] [DecidableEq κ]

/-- A function on the fibres of `π` with diagonal arguments: its multilinear part is the sum
over the sections of `π` of the parts with the arguments placed along the section. -/
theorem extract_diag (π : κ → ι) {N : ℕ} (hfib : ∀ i, (univ.filter fun l => π l = i).card * N ≤ M)
    {P : (κ → ℕ) → W} (hP : P ∈ boundedPoly k κ N W) (hN : N ≤ M) :
    extract k ι M (fun u => P fun l => u (π l)) =
      ∑ χ : (i : ι) → {l : κ // π l = i},
        extract k ι M (fun u => P fun l => if (χ (π l)).1 = l then u (π l) else 0) := by
  let A : ((κ → ℕ) → W) →ₗ[k] W :=
    (extract k ι M).comp (LinearMap.funLeft k W fun (u : ι → ℕ) l => u (π l))
  let B : ((κ → ℕ) → W) →ₗ[k] W := ∑ χ : (i : ι) → {l : κ // π l = i},
    (extract k ι M).comp
      (LinearMap.funLeft k W fun (u : ι → ℕ) l => if (χ (π l)).1 = l then u (π l) else 0)
  have hB : B P = ∑ χ : (i : ι) → {l : κ // π l = i},
      extract k ι M (fun u => P fun l => if (χ (π l)).1 = l then u (π l) else 0) := by
    rw [LinearMap.sum_apply]
    rfl
  rw [← hB]
  refine eqOn_boundedPoly k A B (fun b w hb => ?_) hP
  have hA : (fun u : ι → ℕ => (∏ l, ((u (π l) : ℕ) : k) ^ b l) • w) = fun u : ι → ℕ =>
      (∏ i, ((u i : ℕ) : k) ^ ∑ l ∈ univ.filter (fun l => π l = i), b l) • w := by
    funext u
    congr 1
    rw [← Finset.prod_fiberwise (s := univ) (g := π)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]
  have hB' : ∀ χ : (i : ι) → {l : κ // π l = i}, (fun u : ι → ℕ =>
      (∏ l, (((if (χ (π l)).1 = l then u (π l) else 0 : ℕ)) : k) ^ b l) • w) = fun u : ι → ℕ =>
      ((∏ i, ((u i : ℕ) : k) ^ b (χ i).1) * ∏ i, ∏ l ∈ univ.filter (fun l => π l = i),
        if (χ i).1 = l then 1 else (0 : k) ^ b l) • w := by
    intro χ
    funext u
    congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_fiberwise (s := univ) (g := π)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (χ i).1 ∈ univ.filter fun l => π l = i := by simp [(χ i).2]
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
    have e : π (χ i).1 = i := (χ i).2
    congr 1
    · rw [congrArg (fun j => (χ j).1) e, if_pos rfl, e]
    refine (one_mul (∏ l ∈ _, _)).symm.trans ?_
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      obtain ⟨hne, hl⟩ := Finset.mem_erase.1 hl
      have hl := (Finset.mem_filter.1 hl).2
      rw [congrArg (fun j => (χ j).1) hl, if_neg (Ne.symm hne), if_neg (Ne.symm hne), Nat.cast_zero]
  show extract k ι M (fun u => (∏ l, ((u (π l) : ℕ) : k) ^ b l) • w) = B _
  rw [LinearMap.sum_apply]
  show _ = ∑ χ : (i : ι) → {l : κ // π l = i}, extract k ι M (fun u =>
    (∏ l, (((if (χ (π l)).1 = l then u (π l) else 0 : ℕ)) : k) ^ b l) • w)
  simp only [hA, hB']
  have hsum : ∀ i, ∑ l ∈ univ.filter (fun l => π l = i), b l ≤ M := fun i =>
    (Finset.sum_le_card_nsmul _ _ N fun l _ => hb l).trans (by simpa using hfib i)
  rw [extract_monomial k hsum]
  have hχ : ∀ χ : (i : ι) → {l : κ // π l = i},
      extract k ι M (fun u : ι → ℕ => ((∏ i, ((u i : ℕ) : k) ^ b (χ i).1) *
        ∏ i, ∏ l ∈ univ.filter (fun l => π l = i),
          if (χ i).1 = l then 1 else (0 : k) ^ b l) • w) =
      (∏ i, ((if b (χ i).1 = 1 then (1 : k) else 0) *
        ∏ l ∈ univ.filter (fun l => π l = i), if (χ i).1 = l then 1 else (0 : k) ^ b l)) • w := by
    intro χ
    simp only [mul_smul]
    rw [extract_monomial k (fun i => (hb _).trans hN), smul_smul, Finset.prod_mul_distrib]
    congr 2
    rw [Fintype.prod_boole]
  simp only [hχ, ← Finset.sum_smul]
  congr 1
  rw [← Fintype.prod_sum fun i (l : {l : κ // π l = i}) => (if b l.1 = 1 then (1 : k) else 0) *
        ∏ l' ∈ univ.filter (fun l => π l = i), if l.1 = l' then 1 else (0 : k) ^ b l',
    ← Fintype.prod_boole]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · obtain ⟨l, hl, hl1⟩ : ∃ l ∈ univ.filter (fun l => π l = i), b l ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
    have hrest : ∀ l' ∈ univ.filter (fun l => π l = i), l' ≠ l → b l' = 0 := by
      intro l' hl' hne
      have := Finset.add_sum_erase _ b hl
      have h2 := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hne, hl'⟩)
      omega
    have h1 : b l = 1 := by
      rw [← h, Finset.sum_eq_single_of_mem l hl hrest]
    rw [Fintype.sum_eq_single (⟨l, (Finset.mem_filter.1 hl).2⟩ : {l // π l = i})]
    · rw [if_pos h1, one_mul, Finset.prod_eq_one]
      intro l' hl'
      by_cases e : l = l'
      · simp [e]
      · simp [e, hrest l' hl' (Ne.symm e)]
    · rintro ⟨l', hl'⟩ hne
      have : l' ≠ l := fun e => hne (Subtype.ext e)
      simp [hrest l' (by simp [hl']) this]
  · refine (Finset.sum_eq_zero ?_).symm
    rintro ⟨l, hl⟩ -
    by_cases hb1 : b l = 1
    · have hl' : l ∈ univ.filter fun l => π l = i := by simp [hl]
      obtain ⟨l', hl'', hne'⟩ : ∃ l' ∈ (univ.filter fun l => π l = i).erase l, b l' ≠ 0 := by
        refine Finset.exists_ne_zero_of_sum_ne_zero fun e => h ?_
        rw [← Finset.add_sum_erase _ b hl', e, hb1, add_zero]
      obtain ⟨hne, hl''⟩ := Finset.mem_erase.1 hl''
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero hl'' (by simp [Ne.symm hne, hne']))
    · simp [hb1]

end Diagonal

/-- A function that does not depend on one of its arguments has no multilinear part. -/
theorem extract_eq_zero_of_update (P : (ι → ℕ) → W) (i : ι)
    (h : ∀ u t, P (Function.update u i t) = P u) : extract k ι M P = 0 := by
  have h0 : ∑ s, linearWeight k M s = 0 := by
    simpa using sum_linearWeight_mul_pow k (a := 0) (M := M) (Nat.zero_le _)
  rw [extract_apply, ← (Equiv.funSplitAt i (Fin (M + 1))).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  have key : ∀ a, (∏ j, linearWeight k M ((Equiv.funSplitAt i (Fin (M + 1))).symm (a, r) j)) •
      P (fun j => (((Equiv.funSplitAt i (Fin (M + 1))).symm (a, r) j : Fin (M + 1)) : ℕ)) =
      linearWeight k M a • ((∏ j : {j // j ≠ i}, linearWeight k M (r j)) •
        P (Function.update (fun j => (((Equiv.funSplitAt i (Fin (M + 1))).symm (0, r) j :
          Fin (M + 1)) : ℕ)) i 0)) := by
    intro a
    rw [smul_smul]
    congr 1
    · rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
      congr 1
      · simp [Equiv.funSplitAt, Equiv.piSplitAt]
      · exact Finset.prod_congr rfl fun j _ => by simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]
    · rw [← h (fun j => (((Equiv.funSplitAt i (Fin (M + 1))).symm (a, r) j : Fin (M + 1)) : ℕ)) 0]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  simp only [key, ← Finset.sum_smul, h0, zero_smul]

/-- Polynomiality from the vanishing of high differences in each argument. -/
theorem mem_boundedPoly {P : (ι → ℕ) → W}
    (h : ∀ (u : ι → ℕ) (i : ι) (r : ℕ), M < r →
      ∑ l ∈ range (r + 1), ((-1 : k) ^ (r - l) * r.choose l) • P (Function.update u i l) = 0) :
    P ∈ boundedPoly k ι M W := by
  suffices key : ∀ S : Finset ι, ∀ P : (ι → ℕ) → W, (∀ u u', (∀ i ∈ S, u i = u' i) → P u = P u') →
      (∀ (u : ι → ℕ) (i : ι) (r : ℕ), M < r → ∑ l ∈ range (r + 1),
        ((-1 : k) ^ (r - l) * r.choose l) • P (Function.update u i l) = 0) →
      P ∈ boundedPoly k ι M W from
    key univ P (fun u u' e => congrArg P (funext fun i => e i (Finset.mem_univ i))) h
  intro S
  induction S using Finset.induction with
  | empty =>
    intro P hP _
    refine Submodule.subset_span ⟨0, P 0, fun i => Nat.zero_le _, funext fun u => ?_⟩
    simp [hP u 0 (by simp)]
  | @insert i S hi ih =>
    intro P hP hv
    let D : ℕ → (ι → ℕ) → W := fun r u =>
      ∑ l ∈ range (r + 1), ((-1 : k) ^ (r - l) * r.choose l) • P (Function.update u i l)
    have hD : ∀ r, D r ∈ boundedPoly k ι M W := by
      intro r
      refine ih _ (fun u u' e => Finset.sum_congr rfl fun l _ => congrArg _ (hP _ _ fun j hj => ?_))
        fun u j r' hr' => ?_
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simp
        · rw [Function.update_of_ne (fun e' : _ = i => hi (by rw [← e']; exact hj)),
            Function.update_of_ne (fun e' : _ = i => hi (by rw [← e']; exact hj)), e j hj]
      · simp only [D, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_idem]
          have h0 : ∑ x ∈ range (r' + 1), ((-1 : k) ^ (r' - x) * r'.choose x) = 0 := by
            have := add_pow (1 : k) (-1) r'
            rw [add_neg_cancel, zero_pow (by omega)] at this
            simpa [mul_comm] using this.symm
          rw [← Finset.sum_smul, h0, zero_smul]
        · simp only [smul_comm _ ((-1 : k) ^ (r - l) * r.choose l),
            Function.update_comm hji, ← Finset.smul_sum]
          rw [hv _ j r' hr', smul_zero]
    have hexp : P = ∑ r ∈ range (M + 1), fun u => ((u i).choose r : k) • D r u := by
      funext u
      rw [Finset.sum_apply]
      have hf := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun t => P (Function.update u i t)) (u i) 0
      rw [zero_add, smul_eq_mul, mul_one, Function.update_eq_self] at hf
      rw [hf]
      have hDr : ∀ r, (fwdDiff (1 : ℕ))^[r] (fun t => P (Function.update u i t)) 0 = D r u := by
        intro r
        rw [fwdDiff_iter_eq_sum_shift]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Int.cast_smul_eq_zsmul k]
        simp
      simp only [hDr, ← Nat.cast_smul_eq_nsmul k]
      have hz : ∀ r, M < r → D r u = 0 := fun r hr => hv u i r hr
      rcases le_total (u i) M with hle | hle
      · exact Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun r _ hr => by
          rw [Nat.choose_eq_zero_of_lt (by simp at hr; omega), Nat.cast_zero, zero_smul]
      · exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun r _ hr => by
          rw [hz r (by simp at hr; omega), smul_zero]).symm
    rw [hexp]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hrM : r ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    let T : ((ι → ℕ) → W) →ₗ[k] ((ι → ℕ) → W) :=
      { toFun := fun Q u => ((u i).choose r : k) • Q (Function.update u i 0)
        map_add' := fun Q Q' => funext fun u => smul_add _ _ _
        map_smul' := fun c Q => funext fun u => smul_comm _ c _ }
    have hT : (fun u : ι → ℕ => ((u i).choose r : k) • D r u) = T (D r) := funext fun u => by
      simp [T, D, Function.update_idem]
    rw [hT]
    suffices ∀ Q ∈ boundedPoly k ι M W, T Q ∈ boundedPoly k ι M W from this _ (hD r)
    intro Q hQ
    refine Submodule.span_le (p := (boundedPoly k ι M W).comap T) |>.2 ?_ hQ
    rintro _ ⟨b, w, hb, rfl⟩
    show T _ ∈ boundedPoly k ι M W
    have e : T (fun u => (∏ j, ((u j : ℕ) : k) ^ b j) • w) =
        ∑ a ∈ range (M + 1), fun u => (∏ j, ((u j : ℕ) : k) ^ Function.update b i a j) •
          ((((descPochhammer k r).coeff a / (r.factorial : k)) * (0 : k) ^ b i) • w) := by
      funext u
      rw [Finset.sum_apply]
      show ((u i).choose r : k) • (∏ j, ((Function.update u i 0 j : ℕ) : k) ^ b j) • w = _
      rw [Nat.cast_choose_eq_descPochhammer_div, Polynomial.eval_eq_sum_range'
        (n := M + 1) (by rw [descPochhammer_natDegree]; omega), div_eq_mul_inv, Finset.sum_mul,
        Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [smul_smul, div_eq_mul_inv]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
        Function.update_self, Nat.cast_zero]
      have e1 : ∀ j ∈ univ.erase i, ((Function.update u i 0 j : ℕ) : k) ^ b j =
          ((u j : ℕ) : k) ^ Function.update b i a j := fun j hj => by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Finset.prod_congr rfl e1]
      ring
    rw [e]
    refine Submodule.sum_mem _ fun a ha => Submodule.subset_span ⟨_, _, fun j => ?_, rfl⟩
    by_cases hj : j = i
    · subst hj
      simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    · simpa [Function.update_of_ne hj] using hb j

end Canon.Multilinear
