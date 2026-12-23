import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSpanning
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix

/-!
# The Weyl group symmetries at `ℏ = 0`

In the classical limit the automorphism `exp (ad E i) exp (-ad F i) exp (ad E i)` is the constant
term in `ℏ` of the symmetry `T i` of the quantum group.

## Main definitions

* `Canon.FormalQuantumGroup.Classical.symmetry`: the automorphism.

## Main statements

* `Canon.FormalQuantumGroup.Classical.mk_constantCoeff_braidWord`: the constant term of a
  composite of the `T i` is the composite of the automorphisms.
-/

noncomputable section

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FormalQuantumGroup.Classical

open ExpAdjoint

variable {I : Type*} (D : CartanDatum I) (k : Type*) [CommRing k]

/-- The powers of `ad E i` vanish eventually on every element. -/
lemma adNilSubalgebra_E (i : I) : adNilSubalgebra k (E D.a k i) = ⊤ := by
  refine eq_top_of_generators _ (fun j => ⟨2, ?_⟩) (fun j => ?_) fun j => ?_
  · rw [pow_two, Module.End.mul_apply, show adjoint k (E D.a k i) (H D.a k j) =
      -(adjoint k (H D.a k j) (E D.a k i)) by simp, ad_H_E, map_neg, map_smul]
    simp
  · rcases eq_or_ne i j with rfl | h
    · exact ⟨1, by simp⟩
    · exact ⟨_, serre_E h⟩
  · rcases eq_or_ne i j with rfl | h
    · refine ⟨3, ?_⟩
      rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, ad_E_F_self,
        show adjoint k (E D.a k i) (H D.a k i) = -(adjoint k (H D.a k i) (E D.a k i)) by simp,
        ad_H_E, map_neg, map_smul]
      simp
    · exact ⟨1, by rw [pow_one, ad_E_F_ne h]⟩

/-- The powers of `ad F i` vanish eventually on every element. -/
lemma adNilSubalgebra_F (i : I) : adNilSubalgebra k (F D.a k i) = ⊤ := by
  refine eq_top_of_generators _ (fun j => ⟨2, ?_⟩) (fun j => ?_) fun j => ?_
  · rw [pow_two, Module.End.mul_apply, show adjoint k (F D.a k i) (H D.a k j) =
      -(adjoint k (H D.a k j) (F D.a k i)) by simp, ad_H_F, map_neg, map_smul]
    simp
  · have e : adjoint k (F D.a k i) (E D.a k j) = -(adjoint k (E D.a k j) (F D.a k i)) := by simp
    rcases eq_or_ne j i with rfl | h
    · refine ⟨3, ?_⟩
      rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, e, ad_E_F_self,
        map_neg, show adjoint k (F D.a k j) (H D.a k j) =
          -(adjoint k (H D.a k j) (F D.a k j)) by simp, ad_H_F, neg_neg, map_smul]
      simp
    · exact ⟨1, by rw [pow_one, e, ad_E_F_ne h, neg_zero]⟩
  · rcases eq_or_ne i j with rfl | h
    · exact ⟨1, by simp⟩
    · exact ⟨_, serre_F h⟩

/-- The powers of `ad (-F i)` vanish eventually on every element. -/
lemma adNilSubalgebra_neg_F (i : I) : adNilSubalgebra k (-F D.a k i) = ⊤ :=
  eq_top_iff.2 fun a _ => by
    obtain ⟨n, hn⟩ : a ∈ adNilSubalgebra k (F D.a k i) := by
      rw [adNilSubalgebra_F]; exact Algebra.mem_top
    exact ⟨n, by rw [ad_neg_pow, hn, smul_zero]⟩

variable [Algebra ℚ k]

/-- The automorphism `exp (ad E i) exp (-ad F i) exp (ad E i)`, which lifts the simple
reflection. -/
def symmetry (i : I) : Classical D.a k ≃ₐ[k] Classical D.a k :=
  ((expAdEquiv (E D.a k i) (adNilSubalgebra_E D k i)).trans
    (expAdEquiv (-F D.a k i) (adNilSubalgebra_neg_F D k i))).trans
    (expAdEquiv (E D.a k i) (adNilSubalgebra_E D k i))

variable {D k}

/-- The three factors of the automorphism. -/
lemma symmetry_apply (i : I) (x : Classical D.a k) :
    symmetry D k i x =
      expAd k (E D.a k i) (expAd k (-F D.a k i) (expAd k (E D.a k i) x)) := rfl

/-- `exp (ad x)` at an element whose second commutator with `x` vanishes. -/
lemma expAd_two {A : Type*} [Ring A] [Algebra k A] {x a : A}
    (h : adjoint k x (adjoint k x a) = 0) : expAd k x a = a + adjoint k x a := by
  rw [expAd_eq_sum (N := 2) (by simpa [pow_two] using h), sum_range_succ, sum_range_one]
  simp [invFact]

/-- `σ i (H j) = H j - a_ji H i`. -/
lemma symmetry_H (i j : I) :
    symmetry D k i (H D.a k j) = H D.a k j - (D.a j i : k) • H D.a k i := by
  set e := E D.a k i
  set f := F D.a k i
  set h := H D.a k i
  set g := H D.a k j
  set c : k := (D.a j i : k)
  have hge : adjoint k e g = -(c • e) := by
    rw [← ad_H_E j i]; simp [e, g]
  have hgf : adjoint k (-f) g = -(c • f) := by
    rw [← neg_smul, ← ad_H_F j i, adjoint_neg, LinearMap.neg_apply]
    simp [f, g]
  have hhe : adjoint k e h = -((2 : k) • e) := by
    have := ad_H_E (a := D.a) (k := k) i i
    rw [D.a_self, Int.cast_ofNat] at this
    rw [← this]; simp [e, h]
  have hhf : adjoint k (-f) h = -((2 : k) • f) := by
    have := ad_H_F (a := D.a) (k := k) i i
    rw [D.a_self, Int.cast_ofNat, neg_smul] at this
    rw [← this, adjoint_neg, LinearMap.neg_apply]; simp [f, h]
  have hee : adjoint k e e = 0 := by simp
  have hff : adjoint k (-f) f = 0 := by simp
  have hef : adjoint k e f = h := ad_E_F_self i
  have hfe : adjoint k (-f) e = h := by
    rw [← hef, adjoint_neg, LinearMap.neg_apply]; simp
  rw [symmetry_apply, expAd_two (a := g) (by rw [hge, map_neg, map_smul, hee, smul_zero, neg_zero]),
    hge]
  have h2 : adjoint k (-f) (g + -(c • e)) = -(c • f) + -(c • h) := by
    rw [map_add, hgf, map_neg, map_smul, hfe]
  have h3 : adjoint k (-f) (adjoint k (-f) (g + -(c • e))) = c • (2 : k) • f := by
    rw [h2, map_add, map_neg, map_neg, map_smul, map_smul, hff, hhf]
    simp
  have h4 : (adjoint k (-f) ^ 3) (g + -(c • e)) = 0 := by
    rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, h3, map_smul, map_smul,
      hff]
    simp
  rw [expAd_eq_sum h4, sum_range_succ, sum_range_succ, sum_range_one, pow_two,
    Module.End.mul_apply, h3, pow_one, h2]
  have hc : invFact k 2 * (c * 2) = c := by
    rw [invFact, mul_left_comm, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  rw [smul_smul, smul_smul, mul_assoc, hc]
  have e0 : invFact k 0 • (adjoint k (-f) ^ 0) (g + -(c • e)) + invFact k 1 •
      (-(c • f) + -(c • h)) + c • f = g - c • e - c • h := by
    simp [invFact]
    abel
  have h5 : adjoint k e (g - c • e - c • h) = c • e := by
    rw [map_sub, map_sub, map_smul, map_smul, hge, hee, hhe]
    simp only [smul_zero, sub_zero, smul_neg, smul_smul]
    module
  rw [e0, expAd_two (by rw [h5, map_smul, hee, smul_zero]), h5]
  abel

/-- `σ i (E i) = -F i`. -/
lemma symmetry_E_self (i : I) : symmetry D k i (E D.a k i) = -F D.a k i := by
  set e := E D.a k i
  set f := F D.a k i
  set h := H D.a k i
  have hee : adjoint k e e = 0 := by simp
  have hff : adjoint k (-f) f = 0 := by simp
  have hhe : adjoint k e h = -((2 : k) • e) := by
    have := ad_H_E (a := D.a) (k := k) i i
    rw [D.a_self, Int.cast_ofNat] at this
    rw [← this]; simp [e, h]
  have hhf : adjoint k (-f) h = -((2 : k) • f) := by
    have := ad_H_F (a := D.a) (k := k) i i
    rw [D.a_self, Int.cast_ofNat, neg_smul] at this
    rw [← this, adjoint_neg, LinearMap.neg_apply]; simp [f, h]
  have hef : adjoint k e f = h := ad_E_F_self i
  have hfe : adjoint k (-f) e = h := by
    rw [← hef, adjoint_neg, LinearMap.neg_apply]; simp
  rw [symmetry_apply, expAd_of_ad_eq_zero hee]
  have h4 : (adjoint k (-f) ^ 3) e = 0 := by
    rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, hfe, hhf, map_neg,
      map_smul, hff]
    simp
  have hc : invFact k 2 * 2 = 1 := by
    rw [invFact, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  rw [expAd_eq_sum h4, sum_range_succ, sum_range_succ, sum_range_one, pow_two,
    Module.End.mul_apply, pow_one, hfe, hhf, smul_neg, smul_smul, hc, one_smul]
  have e0 : invFact k 0 • (adjoint k (-f) ^ 0) e + invFact k 1 • h + -f = e + h - f := by
    simp [invFact]
    abel
  have h5 : adjoint k e (e + h - f) = -((2 : k) • e) - h := by
    rw [map_sub, map_add, hee, hhe, hef, zero_add]
  have h6 : adjoint k e (adjoint k e (e + h - f)) = (2 : k) • e := by
    rw [h5, map_sub, map_neg, map_smul, hee, hhe]
    simp
  have h7 : (adjoint k e ^ 3) (e + h - f) = 0 := by
    rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, h6, map_smul, hee,
      smul_zero]
  rw [e0, expAd_eq_sum h7, sum_range_succ, sum_range_succ, sum_range_one, pow_two,
    Module.End.mul_apply, h6, pow_one, h5, smul_smul, hc]
  simp [invFact]
  module

/-- `σ i (F i) = -E i`. -/
lemma symmetry_F_self (i : I) : symmetry D k i (F D.a k i) = -E D.a k i := by
  set e := E D.a k i
  set f := F D.a k i
  set h := H D.a k i
  have hee : adjoint k e e = 0 := by simp
  have hff : adjoint k (-f) f = 0 := by simp
  have hhe : adjoint k e h = -((2 : k) • e) := by
    have := ad_H_E (a := D.a) (k := k) i i
    rw [D.a_self, Int.cast_ofNat] at this
    rw [← this]; simp [e, h]
  have hhf : adjoint k (-f) h = -((2 : k) • f) := by
    have := ad_H_F (a := D.a) (k := k) i i
    rw [D.a_self, Int.cast_ofNat, neg_smul] at this
    rw [← this, adjoint_neg, LinearMap.neg_apply]; simp [f, h]
  have hef : adjoint k e f = h := ad_E_F_self i
  have hfe : adjoint k (-f) e = h := by
    rw [← hef, adjoint_neg, LinearMap.neg_apply]; simp
  have hc : invFact k 2 * 2 = 1 := by
    rw [invFact, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  have h4 : (adjoint k e ^ 3) f = 0 := by
    rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, hef, hhe, map_neg,
      map_smul, hee]
    simp
  rw [symmetry_apply, expAd_eq_sum h4, sum_range_succ, sum_range_succ, sum_range_one, pow_two,
    Module.End.mul_apply, pow_one, hef, hhe, smul_neg, smul_smul, hc, one_smul]
  have e0 : invFact k 0 • (adjoint k e ^ 0) f + invFact k 1 • h + -e = f + h - e := by
    simp [invFact]
    abel
  have h5 : adjoint k (-f) (f + h - e) = -((2 : k) • f) - h := by
    rw [map_sub, map_add, hff, hhf, hfe, zero_add]
  have h6 : adjoint k (-f) (adjoint k (-f) (f + h - e)) = (2 : k) • f := by
    rw [h5, map_sub, map_neg, map_smul, hff, hhf]
    simp
  have h7 : (adjoint k (-f) ^ 3) (f + h - e) = 0 := by
    rw [pow_succ', pow_two, Module.End.mul_apply, Module.End.mul_apply, h6, map_smul, hff,
      smul_zero]
  have e1 : expAd k (-f) (f + h - e) = -e := by
    rw [expAd_eq_sum h7, sum_range_succ, sum_range_succ, sum_range_one, pow_two,
      Module.End.mul_apply, h6, pow_one, h5, smul_smul, hc]
    simp [invFact]
    module
  rw [e0, e1]
  exact expAd_of_ad_eq_zero (by simp [e])

omit [Algebra ℚ k] in
/-- The string through `y` under `ad x`: with `[z, x] = h`, `[z, y] = 0`, `[h, x] = -2 x` and
`[h, y] = r y` one has `[z, (ad x)^(n+1) y] = (n + 1)(r - n) (ad x)^n y`. -/
lemma ad_string {A : Type*} [Ring A] [Algebra k A] {z x y h : A} {r : ℕ}
    (hzx : adjoint k z x = h) (hzy : adjoint k z y = 0) (hhx : adjoint k h x = -((2 : k) • x))
    (hhy : adjoint k h y = (r : k) • y) : ∀ n : ℕ,
    adjoint k z ((adjoint k x ^ (n + 1)) y) =
        (((n : k) + 1) * ((r : k) - n)) • (adjoint k x ^ n) y ∧
      adjoint k h ((adjoint k x ^ n) y) = ((r : k) - 2 * n) • (adjoint k x ^ n) y := by
  have jac : ∀ u v w : A, adjoint k u (adjoint k v w) =
      adjoint k (adjoint k u v) w + adjoint k v (adjoint k u w) := fun u v w => by
    simp only [adjoint_apply]; noncomm_ring
  intro n
  induction n with
  | zero =>
    refine ⟨?_, by simp [hhy]⟩
    rw [zero_add, pow_one, jac, hzx, hzy, map_zero, hhy]
    simp
  | succ n ih =>
    have hH : adjoint k h ((adjoint k x ^ (n + 1)) y) =
        ((r : k) - 2 * (n + 1 : ℕ)) • (adjoint k x ^ (n + 1)) y := by
      rw [pow_succ', Module.End.mul_apply, jac, hhx, ih.2, map_smul,
        adjoint_neg, LinearMap.neg_apply]
      simp only [adjoint_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub]
      push_cast
      module
    refine ⟨?_, hH⟩
    rw [pow_succ' _ (n + 1), Module.End.mul_apply, jac, hzx, hH, ih.1, map_smul,
      ← Module.End.mul_apply, ← pow_succ']
    push_cast
    module

/-- `(m + 1) / (m + 1)! = 1 / m!`. -/
lemma invFact_succ_mul (m : ℕ) : invFact k (m + 1) * ((m : k) + 1) = invFact k m := by
  rw [invFact, invFact, show ((m : k) + 1) = algebraMap ℚ k ((m : ℚ) + 1) by simp, ← map_mul,
    Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

/-- `σ i (E j) = (ad E i)^r (E j) / r!` for `r = -a_ij`. -/
lemma symmetry_E_of_ne {i j : I} (h : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ)) :
    symmetry D k i (E D.a k j) = invFact k r • (adjoint k (E D.a k i) ^ r) (E D.a k j) := by
  set e := E D.a k i
  set f := F D.a k i
  set w : ℕ → Classical D.a k := fun n => invFact k n • (adjoint k e ^ n) (E D.a k j) with hw
  have hser : (adjoint k e ^ (r + 1)) (E D.a k j) = 0 := by
    have := serre_E (a := D.a) (k := k) (Ne.symm h)
    rwa [show (1 - D.a i j).toNat = r + 1 by omega] at this
  have hnf : ∀ y, adjoint k (-f) y = -adjoint k f y := fun y => by
    rw [adjoint_neg, LinearMap.neg_apply]
  have hstr : ∀ n : ℕ, adjoint k f ((adjoint k e ^ (n + 1)) (E D.a k j)) =
      (((n : k) + 1) * ((r : k) - n)) • (adjoint k e ^ n) (E D.a k j) := by
    intro n
    have hzx : adjoint k f e = -H D.a k i := by
      rw [← ad_E_F_self i]; simp [e, f]
    have hzy : adjoint k f (E D.a k j) = 0 := by
      rw [← neg_eq_zero, ← ad_E_F_ne (k := k) (a := D.a) h]; simp [f]
    have hhx : adjoint k (-H D.a k i) e = -((2 : k) • e) := by
      rw [adjoint_neg, LinearMap.neg_apply, ad_H_E, D.a_self]; simp [e]
    have hhy : adjoint k (-H D.a k i) (E D.a k j) = (r : k) • E D.a k j := by
      rw [adjoint_neg, LinearMap.neg_apply, ad_H_E, hr]; simp
    exact (ad_string hzx hzy hhx hhy n).1
  have h1 : expAd k e (E D.a k j) = ∑ n ∈ range (r + 1), w n := expAd_eq_sum hser
  have h2 : expAd k f (w r) = ∑ n ∈ range (r + 1), w n := by
    refine expAd_string (fun n hn => ?_) ?_
    · rw [hw]
      simp only
      rw [map_smul, hstr, smul_smul, ← mul_assoc, invFact_succ_mul, Nat.cast_sub hn.le, mul_comm,
        mul_smul]
    · rw [hw]
      simp only [pow_zero, Module.End.one_apply, map_smul]
      rw [show adjoint k f (E D.a k j) = 0 by
        rw [← neg_eq_zero, ← ad_E_F_ne (k := k) (a := D.a) h]; simp [f], smul_zero]
  rw [symmetry_apply, h1, ← h2, expAd_neg_expAd (by rw [adNilSubalgebra_F]; exact Algebra.mem_top)]
  refine expAd_of_ad_eq_zero ?_
  rw [hw]
  simp only
  rw [map_smul, ← Module.End.mul_apply, ← pow_succ', hser, smul_zero]

/-- `σ i (F j) = (-ad F i)^r (F j) / r!` for `r = -a_ij`. -/
lemma symmetry_F_of_ne {i j : I} (h : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ)) :
    symmetry D k i (F D.a k j) =
      ((-1) ^ r * invFact k r) • (adjoint k (F D.a k i) ^ r) (F D.a k j) := by
  set e := E D.a k i
  set f := F D.a k i
  set w : ℕ → Classical D.a k := fun n => invFact k n • (adjoint k (-f) ^ n) (F D.a k j) with hw
  have hser : (adjoint k (-f) ^ (r + 1)) (F D.a k j) = 0 := by
    have := serre_F (a := D.a) (k := k) (Ne.symm h)
    rw [show (1 - D.a i j).toNat = r + 1 by omega] at this
    rw [ad_neg_pow, this, smul_zero]
  have hzy : adjoint k (-e) (F D.a k j) = 0 := by
    rw [adjoint_neg, LinearMap.neg_apply, ad_E_F_ne (Ne.symm h), neg_zero]
  have hstr : ∀ n : ℕ, adjoint k (-e) ((adjoint k (-f) ^ (n + 1)) (F D.a k j)) =
      (((n : k) + 1) * ((r : k) - n)) • (adjoint k (-f) ^ n) (F D.a k j) := by
    intro n
    have hzx : adjoint k (-e) (-f) = H D.a k i := by
      rw [← ad_E_F_self i]; simp [e, f]
    have hhx : adjoint k (H D.a k i) (-f) = -((2 : k) • -f) := by
      rw [map_neg, ad_H_F, D.a_self]; simp [f]
    have hhy : adjoint k (H D.a k i) (F D.a k j) = (r : k) • F D.a k j := by
      rw [ad_H_F, hr]; simp
    exact (ad_string hzx hzy hhx hhy n).1
  have h2 : expAd k (-e) (w r) = ∑ n ∈ range (r + 1), w n := by
    refine expAd_string (fun n hn => ?_) ?_
    · rw [hw]
      simp only
      rw [map_smul, hstr, smul_smul, ← mul_assoc, invFact_succ_mul, Nat.cast_sub hn.le, mul_comm,
        mul_smul]
    · rw [hw]
      simp only [pow_zero, Module.End.one_apply, map_smul, hzy, smul_zero]
  have h1 : expAd k (-f) (F D.a k j) = ∑ n ∈ range (r + 1), w n := expAd_eq_sum hser
  have h0 : adjoint k e (F D.a k j) = 0 := ad_E_F_ne (Ne.symm h)
  have h3 : ∀ x : Classical D.a k, expAd k e (expAd k (-e) x) = x := fun x => by
    have := expAd_neg_expAd (k := k) (x := -e) (a := x) ?_
    · rwa [neg_neg] at this
    · obtain ⟨n, hn⟩ : x ∈ adNilSubalgebra k e := by
        rw [adNilSubalgebra_E]; exact Algebra.mem_top
      exact ⟨n, by rw [ad_neg_pow, hn, smul_zero]⟩
  rw [symmetry_apply, expAd_of_ad_eq_zero h0, h1, ← h2, h3, hw]
  simp only
  rw [ad_neg_pow, smul_smul, mul_comm]

variable (D k)

/-- The automorphisms and their inverses map the generators into the Lie algebra they generate. -/
lemma symmetry_mem_lieSpan (i : I) (x : Classical D.a k)
    (hx : x ∈ Set.range (E D.a k) ∪ Set.range (F D.a k) ∪ Set.range (H D.a k)) :
    symmetry D k i x ∈ LieSubalgebra.lieSpan k (Classical D.a k)
        (Set.range (E D.a k) ∪ Set.range (F D.a k) ∪ Set.range (H D.a k)) ∧
      (symmetry D k i).symm x ∈ LieSubalgebra.lieSpan k (Classical D.a k)
        (Set.range (E D.a k) ∪ Set.range (F D.a k) ∪ Set.range (H D.a k)) := by
  set L := LieSubalgebra.lieSpan k (Classical D.a k)
    (Set.range (E D.a k) ∪ Set.range (F D.a k) ∪ Set.range (H D.a k))
  have key : ∀ z ∈ L, adNilSubalgebra k z = ⊤ → ∀ y ∈ L, expAd k z y ∈ L := by
    intro z hz hnil y hy
    obtain ⟨n, hn⟩ : y ∈ adNilSubalgebra k z := by rw [hnil]; exact Algebra.mem_top
    rw [expAd_eq_sum hn]
    refine sum_mem fun m hm => L.smul_mem _ ?_
    clear hn hm
    induction m with
    | zero => exact hy
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, adjoint_apply, ← Ring.lie_def]
      exact L.lie_mem hz ih
  have hE : E D.a k i ∈ L := LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ⟨i, rfl⟩))
  have hF : F D.a k i ∈ L := LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩))
  have hE' : adNilSubalgebra k (-E D.a k i) = ⊤ := eq_top_iff.2 fun a _ => by
    obtain ⟨n, hn⟩ : a ∈ adNilSubalgebra k (E D.a k i) := by
      rw [adNilSubalgebra_E]; exact Algebra.mem_top
    exact ⟨n, by rw [ad_neg_pow, hn, smul_zero]⟩
  have hx' : x ∈ L := LieSubalgebra.subset_lieSpan hx
  refine ⟨?_, ?_⟩
  · exact key _ hE (adNilSubalgebra_E D k i) _ (key _ (neg_mem hF) (adNilSubalgebra_neg_F D k i) _
      (key _ hE (adNilSubalgebra_E D k i) _ hx'))
  · refine key _ (neg_mem hE) hE' _
      (key _ (neg_mem (neg_mem hF)) ?_ _ (key _ (neg_mem hE) hE' _ hx'))
    rw [neg_neg]
    exact adNilSubalgebra_F D k i

variable {D k}

/-- The alternating sum of a symmetry of the quantum group, at `ℏ = 0`. -/
lemma sum_divided_eq_adjoint_pow {A : Type*} [Ring A] [Algebra k A] (x y : A) (r : ℕ) :
    ∑ s ∈ range (r + 1), ((-1 : k) ^ s * (invFact k (r - s) * invFact k s)) •
      (x ^ (r - s) * y * x ^ s) = invFact k r • (adjoint k x ^ r) y := by
  rw [adjoint_pow_apply, smul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [smul_smul, mul_left_comm (invFact k r), invFact_mul_choose (show s + (r - s) = r by omega),
    mul_comm (invFact k (r - s))]

variable (d : I → kˣ)

/-- The constant term of `1 / [n]!` is `1 / n!`. -/
lemma constantCoeff_invFactorial (i : I) (n : ℕ) :
    PowerSeries.constantCoeff (invFactorial d i n) = invFact k n := by
  have h : PowerSeries.constantCoeff (qFactorial (q d i) n) = (n.factorial : k) := by
    rw [map_qFactorial, constantCoeff_q, qFactorial_unit_one]
  have hu : IsUnit (qFactorial (q d i) n) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h, ← map_natCast (algebraMap ℚ k)]
    exact (isUnit_iff_ne_zero.2 (by exact_mod_cast n.factorial_ne_zero)).map _
  have h1 : (n.factorial : k) * PowerSeries.constantCoeff (invFactorial d i n) = 1 := by
    rw [← h, ← map_mul, invFactorial, Ring.mul_inverse_cancel _ hu, map_one]
  calc PowerSeries.constantCoeff (invFactorial d i n)
      = invFact k n * ((n.factorial : k) * PowerSeries.constantCoeff (invFactorial d i n)) := by
        rw [← mul_assoc, invFact, ← map_natCast (algebraMap ℚ k), ← map_mul,
          inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), map_one, one_mul]
    _ = invFact k n := by rw [h1, mul_one]

/-- The constant term of an integral power of `q_i` is one. -/
lemma constantCoeff_q_zpow (i : I) (s : ℤ) :
    PowerSeries.constantCoeff ((q d i ^ s : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  have := congrArg (fun u : kˣ => (u : k)) (map_zpow
    (Units.map ((PowerSeries.constantCoeff (R := k)) : PowerSeries k →* k)) (q d i) s)
  rw [constantCoeff_q, one_zpow] at this
  exact this

variable [Fintype I] [DecidableEq I]

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- The constant term of a series of scalars. -/
lemma constantCoeff_scalarSeries {A : Type*} [Ring A] [Algebra k A] (u : PowerSeries k) :
    PowerSeries.constantCoeff (scalarSeries (A := A) u) =
      algebraMap k A (PowerSeries.constantCoeff u) := by
  rw [scalarSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

omit [Fintype I] in
/-- The constant term of `T i` is the classical symmetry. -/
lemma mk_constantCoeff_braidSymmetry (i : I) (u : Free I k) :
    mk D.a k (PowerSeries.constantCoeff (braidSymmetry D.a d i u)) =
      symmetry D k i (mk D.a k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [PowerSeries.algebraMap_apply]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]
  | grade1 g =>
    have hK : ∀ x : Free I k, PowerSeries.constantCoeff (kSeries d i x) = 1 := fun x => by
      simp [kSeries, expSeries]
    rcases g with j | j | j
    · rw [show FreeAlgebra.ι k (Sum.inl j) = freeH j from rfl, mk_freeH, symmetry_H]
      simp [braidSymmetry, freeH, H]
    · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inl j)) = freeE j from rfl, mk_freeE]
      rcases eq_or_ne j i with rfl | h
      · rw [symmetry_E_self]
        simp [braidSymmetry, freeE, hK]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
          ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm h); omega⟩
        rw [symmetry_E_of_ne h hr, ← sum_divided_eq_adjoint_pow]
        simp only [braidSymmetry, freeE, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
          if_neg h, map_sum, show (-D.a i j).toNat = r by omega]
        refine sum_congr rfl fun s _ => ?_
        rw [map_mul PowerSeries.constantCoeff, constantCoeff_scalarSeries,
            PowerSeries.constantCoeff_C,
          map_mul (mk D.a k), AlgHom.commutes]
        simp only [map_mul, map_pow, map_neg, map_one, constantCoeff_q_zpow,
          constantCoeff_invFactorial, mul_one]
        simp [Algebra.smul_def, E, freeE]
    · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inr j)) = freeF j from rfl, mk_freeF]
      rcases eq_or_ne j i with rfl | h
      · rw [symmetry_F_self]
        simp [braidSymmetry, freeF, hK]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
          ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm h); omega⟩
        rw [symmetry_F_of_ne h hr, mul_smul, ← sum_divided_eq_adjoint_pow, smul_sum,
          ← sum_range_reflect]
        simp only [braidSymmetry, freeF, FreeAlgebra.lift_ι_apply, Sum.elim_inr, if_neg h,
          map_sum, show (-D.a i j).toNat = r by omega]
        refine sum_congr rfl fun s hs => ?_
        rw [mem_range] at hs
        obtain ⟨t, rfl⟩ : ∃ t, r = s + t := ⟨r - s, by omega⟩
        rw [show s + t + 1 - 1 - s = t by omega, show s + t - t = s by omega,
          show s + t - s = t by omega, map_mul PowerSeries.constantCoeff,
              constantCoeff_scalarSeries,
          PowerSeries.constantCoeff_C, map_mul (mk D.a k), AlgHom.commutes, smul_smul]
        have hsign : (-1 : k) ^ (s + t) * (-1) ^ t = (-1) ^ s := by
          rw [← pow_add, show s + t + t = 2 * t + s by ring, pow_add, pow_mul, neg_one_sq,
            one_pow, one_mul]
        simp only [map_mul, map_pow, map_neg, map_one, constantCoeff_q_zpow,
          constantCoeff_invFactorial, mul_one]
        rw [← mul_assoc ((-1 : k) ^ (s + t)), hsign]
        simp [Algebra.smul_def, F, freeF]

end Canon.FormalQuantumGroup.Classical

namespace Canon.FormalQuantumGroup.Classical

variable {I : Type*} [DecidableEq I] {D : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k]
  (d : I → kˣ)

/-- The constant term of a composite of the `T i` is the composite of the classical symmetries,
the rightmost letter acting first. -/
lemma mk_constantCoeff_braidWord (w : List I) (u : Free I k) :
    mk D.a k (PowerSeries.constantCoeff (braidWord D.a d w u)) =
      CartanDatum.ChevalleyRelations.wordApply (symmetry D k) w (mk D.a k u) := by
  induction w generalizing u with
  | nil => simp [braidWord, CartanDatum.ChevalleyRelations.wordApply, constSeries]
  | cons i w ih =>
    rw [show CartanDatum.ChevalleyRelations.wordApply (symmetry D k) (i :: w) (mk D.a k u) =
        symmetry D k i (CartanDatum.ChevalleyRelations.wordApply (symmetry D k) w (mk D.a k u))
        from rfl, ← ih, ← mk_constantCoeff_braidSymmetry (d := d),
      show braidWord D.a d (i :: w) u =
        HAdic.extend (braidSymmetry D.a d i) (braidWord D.a d w u) from rfl,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, HAdic.coeff_extend]
    simp

end Canon.FormalQuantumGroup.Classical

end
