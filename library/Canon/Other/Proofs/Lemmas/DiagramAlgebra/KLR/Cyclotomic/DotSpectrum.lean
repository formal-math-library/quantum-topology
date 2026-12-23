import Canon.Other.Proofs.DiagramAlgebra.KLR.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Passing the spectrum of a dot through a crossing

If a polynomial `ψ` kills the dot `x` of a strand, then the relations of a crossing with a strand
of the same colour show that `ψ²` kills the dot `x'` of that strand. For strands of different
colours `ψ (x') Q (x, x')` vanishes, so `x'` is nilpotent if `x` is, and is invertible and integral
if `x` is.
-/

noncomputable section

namespace Canon.KLR

universe u v

open Polynomial

section equalColours

variable {k : Type v} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- Two dots of one colour: if `ψ` kills the first, its square kills the second. -/
theorem aeval_sq_mul_eq_zero {x x' t p : B} (hxx' : Commute x x') (hx : Commute p x)
    (hx' : Commute p x') (ht : Commute p t) (hp : p * p = p) (h₁ : (t * x - x' * t) * p = p)
    (h₂ : (x * t - t * x') * p = p) (h₃ : t * t * p = 0) {ψ : k[X]} (hψ : aeval x ψ * p = 0) :
    aeval x' (ψ ^ 2) * p = 0 := by
  rw [sub_mul, sub_eq_iff_eq_add'] at h₁ h₂
  have hcomm : ∀ {z : B}, Commute x' z → ∀ f : k[X], Commute (aeval x' f) z := fun {z} hz f => by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add_left hg
    | monomial m c =>
      rw [aeval_monomial]
      exact (Algebra.commute_algebraMap_left c z).mul_left (hz.pow_left m)
  have key : ∃ h, Commute h p ∧ Commute h (x' - x) ∧
      t * aeval x ψ * p = aeval x' ψ * t * p + h * p ∧
      aeval x ψ * t * p = t * aeval x' ψ * p + h * p ∧
      (x' - x) * h = aeval x' ψ - aeval x ψ := by
    clear hψ
    induction ψ using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨hf, a1, a2, a3, a4, a5⟩ := hf
      obtain ⟨hg, b1, b2, b3, b4, b5⟩ := hg
      refine ⟨hf + hg, a1.add_left b1, a2.add_left b2, ?_, ?_, ?_⟩
      · simp only [map_add, mul_add, add_mul, a3, b3]; abel
      · simp only [map_add, mul_add, add_mul, a4, b4]; abel
      · simp only [map_add, mul_add, a5, b5]; abel
    | monomial m c =>
      obtain ⟨h, a0, a1, a2, a3, a4, a5⟩ : ∃ h, Commute h x ∧ Commute h p ∧ Commute h (x' - x) ∧
          t * x ^ m * p = x' ^ m * t * p + h * p ∧ x ^ m * t * p = t * x' ^ m * p + h * p ∧
          (x' - x) * h = x' ^ m - x ^ m := by
        induction m with
        | zero => exact ⟨0, by simp⟩
        | succ m ih =>
          obtain ⟨h, a0, a1, a2, a3, a4, a5⟩ := ih
          have hxd : Commute x (x' - x) := hxx'.sub_right (Commute.refl x)
          have hx'd : Commute x' (x' - x) := (Commute.refl x').sub_right hxx'.symm
          refine ⟨x' ^ m + h * x, (hxx'.symm.pow_left m).add_left (a0.mul_left (Commute.refl x)),
            (hx'.symm.pow_left m).add_left (a1.mul_left hx.symm),
            (hx'd.pow_left m).add_left (a2.mul_left hxd), ?_, ?_, ?_⟩
          · calc t * x ^ (m + 1) * p = t * x ^ m * p * x := by
                  rw [pow_succ, mul_assoc _ p x, hx.eq]; simp only [mul_assoc]
              _ = x' ^ m * (t * x * p) + h * x * p := by
                  rw [a3, add_mul, mul_assoc _ p x, hx.eq, mul_assoc h p x, hx.eq]
                  simp only [mul_assoc]
              _ = x' ^ (m + 1) * t * p + (x' ^ m + h * x) * p := by
                  rw [h₁]
                  rw [pow_succ]
                  simp only [mul_add, add_mul, mul_assoc]
                  abel
          · calc x ^ (m + 1) * t * p = x * (x ^ m * t * p) := by
                  rw [pow_succ']; simp only [mul_assoc]
              _ = (x * t * p) * x' ^ m + h * x * p := by
                  rw [a4, mul_add, ← mul_assoc x h p, ← a0.eq, mul_assoc (x * t) p,
                    (hx'.pow_right m).eq]
                  simp only [mul_assoc]
              _ = t * x' ^ (m + 1) * p + (x' ^ m + h * x) * p := by
                  rw [h₂]
                  rw [add_mul, add_mul (x' ^ m), (hx'.pow_right m).eq, mul_assoc (t * x') p,
                    (hx'.pow_right m).eq, pow_succ']
                  simp only [mul_assoc]
                  abel
          · rw [mul_add, ← mul_assoc, a5, sub_mul, sub_mul, ← pow_succ', (hxx'.pow_right m).eq,
              ← pow_succ]
            abel
      refine ⟨algebraMap k B c * h, (Algebra.commute_algebraMap_left c p).mul_left a1,
        (Algebra.commute_algebraMap_left c _).mul_left a2, ?_, ?_, ?_⟩
      · simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, ← smul_add,
          a3]
      · simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, ← smul_add,
          a4]
      · simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, a5, smul_sub]
  obtain ⟨h, hhp, hhd, e₁, e₂, e₃⟩ := key
  set u := aeval x' ψ
  have hup : Commute u p := hcomm hx'.symm ψ
  have hz (z : B) : z * aeval x ψ * p = 0 := by rw [mul_assoc, hψ, mul_zero]
  have htz : aeval x ψ * t * p = 0 := by
    rw [mul_assoc, ← ht.eq, ← mul_assoc, hψ, zero_mul]
  have h4 : h * p = -(u * t * p) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← e₁, hz]
  have h5 : h * p = -(t * u * p) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← e₂, htz]
  have h6 : h * p * (h * p) = 0 := by
    nth_rewrite 1 [h4]
    rw [h5, neg_mul_neg]
    calc u * t * p * (t * u * p) = u * (t * (p * t)) * (u * p) := by simp only [mul_assoc]
      _ = u * (t * t * p) * (u * p) := by rw [ht.eq, mul_assoc t t p]
      _ = 0 := by rw [h₃, mul_zero, zero_mul]
  have h7 : u * p = (x' - x) * (h * p) := by
    rw [← mul_assoc, e₃, sub_mul, hψ, sub_zero]
  have hd : Commute (x' - x) (h * p) := (hhd.mul_left (hx'.sub_right hx)).symm
  rw [map_pow, pow_two]
  calc u * u * p = u * p * (u * p) := by
        rw [mul_assoc u p (u * p), ← mul_assoc p u, ← hup.eq, mul_assoc u p p, hp, mul_assoc]
    _ = (x' - x) * (x' - x) * (h * p * (h * p)) := by rw [h7, hd.symm.mul_mul_mul_comm]
    _ = 0 := by rw [h6, mul_zero]

end equalColours

section distinctColours

variable {I : Type u} {D : CartanDatum I} {k : Type v}

/-- A monomial of `Q i j` free of `u` or of `v`, or of top degree in `v`, is a pure power. -/
lemma Q_eq_pure_power [CommRing k] (P : KLRParameters D k) {i j : I} (h : i ≠ j)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (P.Q i j).support) :
    (m 1 = 0 → m = Finsupp.single 0 (-D.a i j).toNat) ∧
      ((m 0 = 0 ∨ (-D.a j i).toNat ≤ m 1) → m = Finsupp.single 1 (-D.a j i).toNat) ∧
      m 1 ≤ (-D.a j i).toNat := by
  have hw := P.isWeightedHomogeneous h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul] at hw
  have hi : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  have hj : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have ha : ((-D.a i j).toNat : ℤ) = -D.a i j :=
    Int.toNat_of_nonneg (by have := D.a_nonpos h; omega)
  have hb : ((-D.a j i).toNat : ℤ) = -D.a j i :=
    Int.toNat_of_nonneg (by have := D.a_nonpos h.symm; omega)
  have hs := D.symmetrizable i j
  have key : (m 0 : ℤ) * D.d i + m 1 * D.d j = (-D.a j i).toNat * D.d j ∧
      ((-D.a j i).toNat : ℤ) * D.d j = (-D.a i j).toNat * D.d i := by
    simp only [CartanDatum.dot, D.a_self] at hw
    rw [ha, hb]
    constructor <;> linarith
  have h0 : (0 : ℤ) ≤ m 0 * D.d i := by positivity
  have hle : (m 1 : ℤ) ≤ (-D.a j i).toNat := le_of_mul_le_mul_right (by linarith) hj
  refine ⟨fun h1 => ?_, fun h1 => ?_, by exact_mod_cast hle⟩
  · refine Finsupp.ext fun q => ?_
    have e : (m 0 : ℤ) = (-D.a i j).toNat := by
      have := key.1
      rw [h1, Nat.cast_zero, zero_mul, add_zero, key.2] at this
      exact mul_right_cancel₀ hi.ne' this
    fin_cases q
    · simpa using Int.ofNat.inj e
    · simpa using h1
  · refine Finsupp.ext fun q => ?_
    have e : (m 1 : ℤ) = (-D.a j i).toNat ∧ (m 0 : ℤ) = 0 := by
      rcases h1 with h1 | h1
      · have := key.1
        rw [h1, Nat.cast_zero, zero_mul, zero_add] at this
        exact ⟨mul_right_cancel₀ hj.ne' this, by simp [h1]⟩
      · have e : (m 1 : ℤ) = (-D.a j i).toNat := le_antisymm hle (by exact_mod_cast h1)
        have := key.1
        rw [e] at this
        exact ⟨e, (mul_eq_zero.1 (show (m 0 : ℤ) * D.d i = 0 by linarith)).resolve_right hi.ne'⟩
    fin_cases q
    · simpa using Int.natCast_eq_zero.1 e.2
    · simpa using Int.ofNat.inj e.1

section nilpotent

variable [CommRing k] (P : KLRParameters D k) {i j : I} {R : Type*} [CommRing R] [Algebra k R]
  {x y : R}

lemma isUnit_coeff_Q_single_one (h : i ≠ j) :
    IsUnit (MvPolynomial.coeff (Finsupp.single 1 (-D.a j i).toNat) (P.Q i j)) := by
  rw [← P.Q_swap j i,
    show Finsupp.single (1 : Fin 2) (-D.a j i).toNat =
      (Finsupp.single (0 : Fin 2) (-D.a j i).toNat).mapDomain (Equiv.swap 0 1) by simp,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]
  exact P.isUnit_coeff h.symm

/-- A dot of another colour next to a nilpotent one is nilpotent. -/
theorem isNilpotent_of_mul_evalPair_eq_zero (h : i ≠ j) (hx : IsNilpotent x) {M : ℕ}
    (hy : y ^ M * evalPair (P.Q i j) x y = 0) : IsNilpotent y := by
  nontriviality R
  have : Nontrivial k := (algebraMap k R).domain_nontrivial
  let m₀ : Fin 2 →₀ ℕ := Finsupp.single 1 (-D.a j i).toNat
  have hc : IsUnit (MvPolynomial.coeff m₀ (P.Q i j)) := isUnit_coeff_Q_single_one P h
  rw [evalPair, Finset.mul_sum, ← Finset.add_sum_erase _ _
    (MvPolynomial.mem_support_iff.2 hc.ne_zero : m₀ ∈ (P.Q i j).support),
    add_eq_zero_iff_eq_neg] at hy
  have hrest : IsNilpotent (∑ m ∈ (P.Q i j).support.erase m₀,
      y ^ M * MvPolynomial.coeff m (P.Q i j) • (x ^ m 0 * y ^ m 1)) := by
    refine isNilpotent_sum fun m hm => ?_
    obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
    have : m 0 ≠ 0 := fun h0 => hne ((Q_eq_pure_power P h hm).2.1 (.inl h0))
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero this
    rw [he, pow_succ', mul_smul_comm, mul_assoc x, mul_left_comm _ x, ← smul_mul_assoc]
    exact (Commute.all _ _).isNilpotent_mul_right (hx.smul _)
  have h2 : IsNilpotent (y ^ (M + (-D.a j i).toNat)) := by
    have h1 : y ^ M * MvPolynomial.coeff m₀ (P.Q i j) • (x ^ m₀ 0 * y ^ m₀ 1) =
        MvPolynomial.coeff m₀ (P.Q i j) • y ^ (M + (-D.a j i).toNat) := by
      simp [m₀, pow_add]
    rw [h1] at hy
    have := hrest.neg.smul (↑hc.unit⁻¹ : k)
    rw [← hy, smul_smul, IsUnit.val_inv_mul, one_smul] at this
    exact this
  exact h2.of_pow

end nilpotent

variable [Field k] (P : KLRParameters D k) {i j : I} {R : Type*} [CommRing R] [Algebra k R]
  {x y : R}

/-- A dot of another colour next to an invertible integral one is invertible and integral. -/
theorem exists_aeval_eq_zero_of_mul_evalPair_eq_zero (h : i ≠ j) {ψ : k[X]} (hψ : ψ.Monic)
    (hψ0 : ψ.eval 0 ≠ 0) (hx : aeval x ψ = 0) (hy : aeval y ψ * evalPair (P.Q i j) x y = 0) :
    ∃ φ : k[X], φ.Monic ∧ φ.eval 0 ≠ 0 ∧ aeval y φ = 0 := by
  let a := (-D.a i j).toNat
  let b := (-D.a j i).toNat
  have hxu : IsUnit x := by
    obtain ⟨S, hS⟩ : (X : k[X]) ∣ ψ - C (ψ.eval 0) := by
      rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, coeff_C_zero, sub_self]
    have h0 := congrArg (aeval x) hS
    rw [map_sub, hx, map_mul, aeval_X, aeval_C, zero_sub] at h0
    exact isUnit_of_mul_isUnit_left (h0 ▸ (hψ0.isUnit.map _).neg)
  have hyu : IsUnit y := by
    obtain ⟨S, hS⟩ : (X : k[X]) ∣ ψ - C (ψ.eval 0) := by
      rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero, coeff_C_zero, sub_self]
    have hyS := congrArg (aeval y) (sub_eq_iff_eq_add.1 hS)
    rw [map_add, map_mul, aeval_X, aeval_C] at hyS
    have hQ : ∃ T, evalPair (P.Q i j) x y =
        MvPolynomial.coeff (Finsupp.single 0 a) (P.Q i j) • x ^ a + y * T := by
      refine ⟨∑ m ∈ (P.Q i j).support.erase (Finsupp.single 0 a),
        MvPolynomial.coeff m (P.Q i j) • (x ^ m 0 * y ^ (m 1 - 1)), ?_⟩
      rw [evalPair, ← Finset.add_sum_erase _ _ (MvPolynomial.mem_support_iff.2
        (P.isUnit_coeff h).ne_zero : Finsupp.single 0 a ∈ (P.Q i j).support), Finset.mul_sum]
      refine congrArg₂ _ (by simp [a]) (Finset.sum_congr rfl fun m hm => ?_)
      obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hm
      have : m 1 ≠ 0 := fun h1 => hne ((Q_eq_pure_power P h hm).1 h1)
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [he, mul_smul_comm, Nat.succ_sub_one, pow_succ']
      ring_nf
    obtain ⟨T, hR⟩ := hQ
    rw [hR, hyS] at hy
    have hu : IsUnit (algebraMap k R (ψ.eval 0) *
        MvPolynomial.coeff (Finsupp.single 0 a) (P.Q i j) • x ^ a) := by
      rw [Algebra.smul_def]
      exact (hψ0.isUnit.map _).mul (((P.isUnit_coeff h).map _).mul (hxu.pow a))
    have h3 : y * -(aeval y S * (MvPolynomial.coeff (Finsupp.single 0 a) (P.Q i j) • x ^ a) +
          (y * aeval y S + algebraMap k R (ψ.eval 0)) * T) =
        algebraMap k R (ψ.eval 0) *
          MvPolynomial.coeff (Finsupp.single 0 a) (P.Q i j) • x ^ a := by
      linear_combination -hy
    exact isUnit_of_mul_isUnit_left (h3 ▸ hu)
  have hint : IsIntegral k y := by
    let K := Algebra.adjoin k ({x} : Set R)
    have hK : Algebra.IsIntegral k K :=
      Algebra.IsIntegral.adjoin fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]; exact ⟨ψ, hψ, hx⟩
    let xK : K := ⟨x, Algebra.self_mem_adjoin_singleton k x⟩
    let c := MvPolynomial.coeff (Finsupp.single (1 : Fin 2) b) (P.Q i j)
    have hc : c ≠ 0 := (isUnit_coeff_Q_single_one P h).ne_zero
    let q : K[X] := c⁻¹ • ∑ m ∈ (P.Q i j).support,
      MvPolynomial.coeff m (P.Q i j) • monomial (m 1) (xK ^ m 0)
    have hq : q.Monic := by
      refine monic_of_natDegree_le_of_coeff_eq_one b ?_ ?_
      · refine (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun m hm => ?_)
        exact (natDegree_smul_le _ _).trans
          ((natDegree_monomial_le _).trans (Q_eq_pure_power P h hm).2.2)
      · rw [coeff_smul, finsetSum_coeff, Finset.sum_eq_single (Finsupp.single (1 : Fin 2) b)]
        · simp [c, smul_smul, inv_mul_cancel₀ hc]
        · intro m hm hne
          rw [coeff_smul, coeff_monomial, if_neg fun h1 => hne
            ((Q_eq_pure_power P h hm).2.1 (.inr h1.ge)), smul_zero]
        · intro hns
          exact absurd (MvPolynomial.notMem_support_iff.1 hns) hc
    refine isIntegral_trans (A := K) y ⟨ψ.map (algebraMap k K) * q, (hψ.map _).mul hq, ?_⟩
    rw [← aeval_def, map_mul, aeval_map_algebraMap]
    let f := ((aeval y : K[X] →ₐ[K] R).restrictScalars k)
    show aeval y ψ * f q = 0
    rw [show q = c⁻¹ • ∑ m ∈ (P.Q i j).support,
      MvPolynomial.coeff m (P.Q i j) • monomial (m 1) (xK ^ m 0) from rfl, map_smul, map_sum,
      mul_smul_comm]
    refine (congrArg _ (Eq.trans ?_ hy)).trans (smul_zero c⁻¹)
    rw [evalPair]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [map_smul]
    congr 1
    exact (aeval_monomial (R := K) y).trans (by rw [map_pow]; rfl)
  obtain ⟨φ, hφ, hφy⟩ := hint
  rw [← aeval_def] at hφy
  clear hψ hψ0 hx hy
  generalize hd : φ.natDegree = d
  induction d using Nat.strong_induction_on generalizing φ with
  | _ d ih =>
    by_cases h0 : φ.eval 0 = 0
    · obtain ⟨φ', rfl⟩ : X ∣ φ := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
      rcases subsingleton_or_nontrivial R with _ | _
      · exact ⟨1, monic_one, by simp, Subsingleton.elim _ _⟩
      have hm : φ'.Monic := monic_X.of_mul_monic_left hφ
      rw [map_mul, aeval_X] at hφy
      refine ih φ'.natDegree ?_ φ' hm (hyu.mul_right_eq_zero.1 hφy) rfl
      rw [← hd, natDegree_X_mul hm.ne_zero]
      omega
    · exact ⟨φ, hφ, h0, hφy⟩

end distinctColours

end Canon.KLR

end
