/-
The commutative R-matrix of two loop modules and the currents of the factors.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.CartanNumerator
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ContinuedExchange
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FormalExchange
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopPairRMatrix

/-!
# The commutative R-matrix and the currents of the factors

The commutative R-matrix of two loop modules moves past a current of one factor by the Cartan
current of the other factor.  Times a denominator of the Cartan current this is a relation between
polynomials in the spectral parameter, which holds off a discrete set as it holds for the formal
R-matrix.

## Main results

* `StatementNotions.MeromorphicTensor.isExpansion_commutativeRMatrix`
-/

noncomputable section

open Filter Topology Finset PowerSeries
open scoped TensorProduct

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W] {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

omit [DecidableEq I] in
/-- The operators `q ^ (-θ Ω)` exist. -/
theorem exists_isWeightOperator (hq : ‖(q : ℂ)‖ ≠ 1) (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (θ : ℤˣ) : ∃ Q : Module.End ℂ (V ⊗[ℂ] W), IsWeightOperator C q ħ l c θ Q :=
  exists_weightOperator hq hV hW _

/-- **The expansion of the commutative R-matrix at `0`.** -/
theorem isExpansion_commutativeRMatrix (hR : IsCommutativeRMatrix C q ħ l c R)
    {Q : Module.End ℂ (V ⊗[ℂ] W)} (hQ : IsWeightOperator C q ħ l c 1 Q) :
    IsExpansion (mk fun n => expCoeff (logRMatrixCoeff C q V W l c) n * Q) R := by
  intro φ t
  set p : V ⊗[ℂ] W → Prop := fun t => ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
    (fun n => φ ((expCoeff (logRMatrixCoeff C q V W l c) n * Q) t) * ζ ^ n) (φ (R ζ t)) with hp
  let S : Submodule ℂ (V ⊗[ℂ] W) :=
    { carrier := {t | p t}
      add_mem' := fun {a b} (ha : p a) (hb : p b) => show p (a + b) from
        (ha.and hb).mono fun ζ h => by simpa [add_mul] using h.1.add h.2
      zero_mem' := show p 0 from Eventually.of_forall fun ζ => by simp [hasSum_zero]
      smul_mem' := fun r t (ht : p t) => show p (r • t) from
        ht.mono fun ζ h => by simpa [mul_assoc] using h.mul_left r }
  suffices h : t ∈ S by simpa [S, hp] using h
  refine mem_of_tmul_weightSpace_mem hR.isTypeOne.1 hR.isTypeOne.2 S (fun μ ν v hv w hw => ?_) t
  refine (hR.hasSum_expansion μ ν v hv w hw φ).mono fun ζ h => h.congr_fun fun n => ?_
  rw [Module.End.mul_apply, hQ μ ν v hv w hw, map_smul, formalRMatrixCoeff, LinearMap.smul_apply]
  simp

/-- The exponentials of opposite series, with constants inverse to each other, are inverse. -/
theorem mk_expCoeff_mul_eq_one {A : Type*} [Ring A] [Algebra ℂ A] {a : ℕ → A} {Q Q' : A}
    (ha : ∀ i j, Commute (a i) (a j)) (hQa : ∀ m, Commute Q (a m)) (hQ : Q * Q' = 1) :
    (mk fun n => expCoeff a n * Q) * (mk fun n => expCoeff (fun m => -a m) n * Q') = 1 := by
  have hQE : ∀ n, Commute Q (expCoeff (fun m => -a m) n) :=
    commute_expCoeff fun m => (hQa m).neg_right
  ext n
  have h := expCoeff_add_of_commute ha (fun i j => (ha i j).neg_left.neg_right)
    (fun i j => (ha i j).neg_right) n
  simp only [add_neg_cancel] at h
  simp only [coeff_mul, coeff_mk]
  trans (∑ x ∈ antidiagonal n, expCoeff a x.1 * expCoeff (fun m => -a m) x.2) * (Q * Q')
  · rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← mul_assoc Q, (hQE x.2).eq]
    simp only [mul_assoc]
  · rw [← h, hQ, mul_one, coeff_one]
    rcases n with _ | n
    · simp [expCoeff_zero]
    · rw [if_neg n.succ_ne_zero, expCoeff]
      refine sum_eq_zero fun l _ => ?_
      rw [show (mk fun m : ℕ => if m = 0 then (0 : A) else 0) = 0 by ext m; simp]
      rcases l with _ | l <;> simp [coeff_one]

omit [Fintype I] [DecidableEq I] in
/-- The Cartan current times a polynomial, expanded at `0`. -/
theorem sum_antidiagonal_phi_neg_one (j : I) (g : Polynomial ℂ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, g.coeff x.1 • phi C q (-1) j (((-1 : ℤˣ) : ℤ) * x.2) =
      cartanNum C q (-1) j g n := by
  rw [cartanNum, GTL.evalSeq_apply, LinearRecurrence.starProd,
    Polynomial.sum_over_range' g (fun k => by simp) (max g.natDegree n + 1) (by omega),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans (sum_congr rfl fun k hk => ?_)
    (sum_subset (range_mono (by omega)) fun k _ hk => ?_)
  · have := mem_range.1 hk
    rw [show ((-1 : ℤˣ) : ℤ) * ((n - k : ℕ) : ℤ) = k - n by push_cast [show k ≤ n by omega]; simp]
  · rw [mem_range] at hk
    rw [phi_eq_zero j (by simp; omega), smul_zero]

omit [Fintype I] [DecidableEq I] in
/-- The Cartan current times a polynomial, expanded at `∞`. -/
theorem sum_antidiagonal_phi_one (j : I) (g : Polynomial ℂ) (n : ℕ) :
    ∑ x ∈ antidiagonal n, (if x.1 ≤ g.natDegree then g.coeff (g.natDegree - x.1) else 0) •
        phi C q 1 j (((1 : ℤˣ) : ℤ) * x.2) = cartanNum C q 1 j g (g.natDegree - n) := by
  set d := g.natDegree
  rw [cartanNum, GTL.evalSeq_apply, LinearRecurrence.starProd,
    Polynomial.sum_over_range g (fun k => by simp), ← sum_flip,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set F : ℕ → QuantumAffine C q := fun k =>
    (if k ≤ d then g.coeff (d - k) else 0) • phi C q 1 j ((n : ℤ) - k)
  trans ∑ k ∈ range (max d n + 1), F k
  · refine Eq.trans (sum_congr rfl fun k hk => ?_)
      (sum_subset (range_mono (by omega)) fun k _ hk => ?_)
    · have := mem_range.1 hk
      rw [show ((1 : ℤˣ) : ℤ) * ((n - k : ℕ) : ℤ) = n - k by push_cast [show k ≤ n by omega]; simp]
    · rw [mem_range] at hk
      simp only [F]
      rw [phi_eq_zero j (by simp; omega), smul_zero]
  · refine Eq.symm (Eq.trans (sum_congr rfl fun k hk => ?_)
      (sum_subset (range_mono (by omega)) fun k _ hk => ?_))
    · have : k ≤ d := by have := mem_range.1 hk; omega
      simp only [F, if_pos this]
      rw [show ((d - k : ℕ) : ℤ) - (d - n) = n - k by push_cast [this]; ring]
    · simp only [F]
      rw [if_neg (by rw [mem_range] at hk; omega), zero_smul]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The R-matrix commutes with the Cartan elements of the factors. -/
theorem eventually_commute_factorAct (hR : IsCommutativeRMatrix C q ħ l c R) (σ : ℤˣ)
    {a : QuantumAffine C q} (ha : a ∈ cartanPart C q) :
    ∀ᶠ ζ in codiscrete ℂ, Commute (R ζ) (factorAct C q V W σ a) := by
  obtain ⟨hV, hW⟩ := hR.isTypeOne
  obtain ⟨Q, hQ⟩ := exists_isWeightOperator (ħ := ħ) (l := l) (c := c) hR.norm_ne_one hV hW 1
  set A := factorAct C q V W σ a
  have hE : ∀ n, Commute A (expCoeff (logRMatrixCoeff C q V W l c) n) := commute_expCoeff fun m =>
    (commute_logRMatrixCoeff_factorAct hV.1 hW.1 hR.isTCartanInverse m σ ha).symm
  filter_upwards [eventually_mul_sum_eq (isExpansion_commutativeRMatrix hR hQ) hR.meromorphic
    (A := fun _ => A) (B := fun _ => A) (D := 1) (by
      ext n
      simp [((hE n).symm.mul_left (hQ.commute_factorAct hV hW σ ha)).eq])] with ζ hζ
  exact (by simpa using hζ : R ζ * A = A * R ζ)

/-- **The R-matrix and one mode of a current**, times a denominator of the Cartan current. -/
theorem eventually_exchange_mode (hR : IsCommutativeRMatrix C q ħ l c R) (s ε : ℤˣ) (j : I)
    {g : Polynomial ℂ} (hgV : IsCurrentDenominator C q V g) (hgW : IsCurrentDenominator C q W g)
    (k : ℤ) :
    ∀ᶠ ζ in codiscrete ℂ, exchangeDefect (s * ε) (R ζ)
      (∑ n ∈ range (g.natDegree + 1), (ζ ^ (ε : ℤ)) ^ n •
          g.coeff n • factorAct C q V W ε (x C q s j (k + n)),
        ∑ n ∈ range (g.natDegree + 1), (ζ ^ (ε : ℤ)) ^ n •
          (factorAct C q V W ε (x C q s j (k + n)) *
            factorAct C q V W (-ε) (cartanNum C q 1 j g n))) = 0 := by
  obtain ⟨hV, hW⟩ := hR.isTypeOne
  have hc := hR.isTCartanInverse
  have hv := qPow_pow_four_ne_one (C := C) hR.norm_ne_one j
  have hg : ∀ m : ℤ, factorAct C q V W (-ε) (cartanNum C q (-1) j g m) =
      factorAct C q V W (-ε) (cartanNum C q 1 j g m) := fun m => factorAct_congr
    (lsmul_cartanNum_neg_one hV.1 hv hgV m) (lsmul_cartanNum_neg_one hW.1 hv hgW m) _
  choose Q hQ using exists_isWeightOperator (ħ := ħ) (l := l) (c := c) hR.norm_ne_one hV hW
  set S : ℤˣ → (Module.End ℂ (V ⊗[ℂ] W))⟦X⟧ := fun θ =>
    mk fun n => expCoeff (fun m => ((θ : ℤ) : ℂ) • logRMatrixCoeff C q V W l c m) n * Q θ
  have hS : ∀ θ, S θ * S (-θ) = 1 := fun θ => by
    have hQL : ∀ m, Commute (Q θ) (logRMatrixCoeff C q V W l c m) := fun m => by
      rw [logRMatrixCoeff_eq_factorAct hc 1]
      exact (Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
        (((hQ θ).commute_factorAct hV hW _ (hMode_mem_cartanPart _ i m)).mul_right
          ((hQ θ).commute_factorAct hV hW _ (hMode_mem_cartanPart _ j m))).smul_right _).neg_right
    have h := mk_expCoeff_mul_eq_one (a := fun m => ((θ : ℤ) : ℂ) • logRMatrixCoeff C q V W l c m)
      (fun i j => ((commute_logRMatrixCoeff hV.1 hW.1 i j).smul_left _).smul_right _)
      (fun m => (hQL m).smul_right _) ((hQ θ).mul_eq_one hV hW (hQ (-θ)))
    have hneg : (fun m => (((-θ : ℤˣ) : ℤ) : ℂ) • logRMatrixCoeff C q V W l c m) =
        fun m => -(((θ : ℤ) : ℂ) • logRMatrixCoeff C q V W l c m) := funext fun m => by
      rw [Units.val_neg, Int.cast_neg]
      exact neg_smul ((θ : ℤ) : ℂ) (logRMatrixCoeff C q V W l c m)
    simpa only [S, hneg] using h
  have hf : IsExpansion (S 1) R := by
    simpa [S] using isExpansion_commutativeRMatrix hR (hQ 1)
  have hex := fun t n => formal_exchange (hQ (s * ε)) hR.q_eq hR.norm_ne_one hV hW hc rfl j n t
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hsum : ∀ n : ℕ, ∑ y ∈ antidiagonal n, g.coeff y.1 •
        factorAct C q V W (-1) (phi C q (-1) j (((-1 : ℤˣ) : ℤ) * y.2)) =
          factorAct C q V W (-1) (cartanNum C q 1 j g n) := fun n => by
      rw [← hg, ← sum_antidiagonal_phi_neg_one, map_sum]
      exact sum_congr rfl fun y _ => (map_smul _ _ _).symm
    have h := mul_sum_C_mul_X_pow_eq (D := g.natDegree + 1) (G := g.coeff)
      (r := fun n => expCoeff (fun m => (((s * 1 : ℤˣ) : ℤ) : ℂ) •
        logRMatrixCoeff C q V W l c m) n * Q (s * 1))
      (u := fun t => factorAct C q V W 1 (x C q s j (k + t)))
      (φ := fun p => factorAct C q V W (-1) (phi C q (-1) j (((-1 : ℤˣ) : ℤ) * p)))
      (fun n t => by simpa [add_assoc] using hex (k + t) n)
      (fun n hn => Polynomial.coeff_eq_zero_of_natDegree_lt hn)
      fun n hn => by rw [hsum, cartanNum_one_eq_zero j (by omega), map_zero]
    simp only [hsum] at h
    simpa using eventually_exchangeDefect_eq_zero hS hf hR.meromorphic h
  · set d := g.natDegree
    set G : ℕ → ℂ := fun n => if n ≤ d then g.coeff (d - n) else 0 with hGdef
    have hsum : ∀ n : ℕ, ∑ y ∈ antidiagonal n, G y.1 •
        factorAct C q V W 1 (phi C q 1 j (((1 : ℤˣ) : ℤ) * y.2)) =
          factorAct C q V W 1 (cartanNum C q 1 j g (d - n)) := fun n => by
      rw [← sum_antidiagonal_phi_one, map_sum]
      exact sum_congr rfl fun y _ => (map_smul _ _ _).symm
    have h := mul_sum_C_mul_X_pow_eq (D := d + 1) (G := G)
      (r := fun n => expCoeff (fun m => (((s * -1 : ℤˣ) : ℤ) : ℂ) •
        logRMatrixCoeff C q V W l c m) n * Q (s * -1))
      (u := fun t => factorAct C q V W (-1) (x C q s j (k + d - t)))
      (φ := fun p => factorAct C q V W 1 (phi C q 1 j (((1 : ℤˣ) : ℤ) * p)))
      (fun n t => by
        have := hex (k + d - t) n
        simp only [neg_neg, Units.val_neg, Units.val_one, neg_mul, one_mul, ← sub_eq_add_neg,
          sub_sub, ← Nat.cast_add] at this ⊢
        exact this)
      (fun n hn => if_neg (by omega))
      fun n hn => by
        rw [neg_neg] at hg
        rw [hsum, ← hg, cartanNum_neg_one_eq_zero j (by omega), map_zero]
    simp only [hsum] at h
    have h0 : ∀ᶠ ζ in codiscrete ℂ, ζ ≠ 0 := (Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete
    filter_upwards [eventually_exchangeDefect_eq_zero hS hf hR.meromorphic h, h0] with ζ hζ hne
    have key : ∀ {E : Type _} [AddCommGroup E] [Module ℂ E] (f f' : ℕ → E),
        (∀ n ≤ d, f' n = f (d - n)) → ∑ n ∈ range (d + 1), (ζ ^ ((-1 : ℤˣ) : ℤ)) ^ n • f n =
          (ζ ^ d)⁻¹ • ∑ n ∈ range (d + 1), ζ ^ n • f' n := fun f f' hf => by
      rw [smul_sum, ← sum_flip]
      refine sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := by have := mem_range.1 hn; omega
      rw [hf n hn', smul_smul]
      congr 1
      rw [Units.val_neg, Units.val_one, zpow_neg_one, inv_pow, inv_eq_iff_eq_inv, mul_inv, inv_inv,
        ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hne), ← pow_add, Nat.sub_add_cancel hn']
    have hcast : ∀ n ≤ d, k + ((d - n : ℕ) : ℤ) = k + d - n := fun n hn => by push_cast [hn]; ring
    rw [key _ (fun n => G n • factorAct C q V W (-1) (x C q s j (k + d - n))) fun n hn => by
        rw [hcast n hn, hGdef]; simp only [if_pos hn],
      key _ (fun n => factorAct C q V W (-1) (x C q s j (k + d - n)) *
        factorAct C q V W 1 (cartanNum C q 1 j g (d - n))) fun n hn => by
        rw [hcast n hn, neg_neg, Nat.cast_sub hn]]
    exact exchangeDefect_smul_eq_zero hζ _

end StatementNotions.MeromorphicTensor
