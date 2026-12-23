/-
Elements of the half `H` of the Cartan part are determined by their values on highest vectors.
-/
import Canon.Lemmas.Checks.QuantumAffine.WeightForm
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterTop
import Canon.Lemmas.Published5.QCharacterTrace.HighestVector
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumAffine.TrivialModule
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ExponentialExchange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Values on highest vectors

The algebra `H` acts on the highest vectors of tensor products of fundamental modules by characters.
These separate its elements: the values of the `h_{j,-n}` of bounded degree are power sums, which
take all values for each large weight, and the characters of the `k̃_λ` on the large weights are
linearly independent.

## Main results

* `Published5.QCharacterTrace.exists_multiset_powerSum`: power sums take all values.
* `Published5.QCharacterTrace.exists_highest_values`: the values on highest vectors.
* `Published5.QCharacterTrace.eq_zero_of_forall_highest`: they determine an element of `H`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine GarsideBaxter.Transfer
open FurtherNotions.TransferMatrixCharacter StatementNotions.MeromorphicTensor

namespace Published5.QCharacterTrace

/-- The exponents of an exponential series up to a degree are determined by its coefficients. -/
theorem eq_of_expCoeff_eq_of_le {a b : ℕ → ℂ} {N : ℕ}
    (h : ∀ n ≤ N, expCoeff a n = expCoeff b n) : ∀ n ≠ 0, n ≤ N → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hN
    have h1 := natCast_smul_expCoeff (a := a) (fun _ _ => Commute.all _ _) n
    have h2 := natCast_smul_expCoeff (a := b) (fun _ _ => Commute.all _ _) n
    rw [h n hN, h2, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (n, 0) (by simp) fun x hx hne => ?_] at h1
    · simpa [expCoeff_zero, hn, sub_eq_zero, eq_comm] using h1
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.1 with h0 | h0
      · simp [h0]
      · have : x.2 ≠ 0 := fun h => hne (Prod.ext (by omega) h)
        rw [ih x.1 (by omega) h0.ne' (by omega), h x.2 (by omega), sub_self]

/-- The exponential of zero. -/
theorem mk_expCoeff_zero : PowerSeries.mk (expCoeff fun _ => (0 : ℂ)) = 1 :=
  map_one expHom

/-- The exponential of the power sums of a multiset inverts the product of the `1 - b z`. -/
theorem mk_expCoeff_powerSum_mul (s : Multiset ℂ) :
    PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * (s.map (· ^ n)).sum) *
      (s.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [mk_expCoeff_zero]
  | cons b s ih =>
    have h := mk_expCoeff_ratio_mul (a := fun n => (n : ℂ)⁻¹ * b ^ n) b 0 fun n hn => by
      rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn), zero_pow hn, sub_zero, mul_one]
    have h2 := mk_expCoeff_add (fun n => (n : ℂ)⁻¹ * b ^ n) fun n => (n : ℂ)⁻¹ * (s.map (· ^ n)).sum
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, mul_add]
    refine (congrArg (· * _) h2).trans ?_
    rw [zero_mul, map_zero, zero_mul, sub_zero] at h
    linear_combination h * (PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * (s.map (· ^ n)).sum) *
      (s.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod) + ih

/-- **Power sums take all values.**  Any `N` numbers are the first power sums of `r > N` nonzero
complex numbers. -/
theorem exists_multiset_powerSum {N r : ℕ} (hr : N < r) (p : ℕ → ℂ) : ∃ s : Multiset ℂˣ,
    s.card = r ∧ ∀ n ≠ 0, n ≤ N → (s.map fun b : ℂˣ => (b : ℂ) ^ n).sum = p n := by
  set E := PowerSeries.mk (expCoeff fun n => -((n : ℂ)⁻¹ * p n)) with hE
  set P : Polynomial ℂ := Polynomial.X ^ r + PowerSeries.trunc (N + 1) E with hP
  have hdeg : (PowerSeries.trunc (N + 1) E).degree < r :=
    (PowerSeries.degree_trunc_lt E (N + 1)).trans_le (Nat.cast_le.2 hr)
  have hmonic : P.Monic := Polynomial.monic_X_pow_add hdeg
  have hnat : P.natDegree = r := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [hP, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  have hcoeff : ∀ n ≤ N, P.coeff n = PowerSeries.coeff n E := fun n hn => by
    rw [hP, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
      PowerSeries.coeff_trunc, if_pos (by omega)]
  have hzero : P.coeff 0 = 1 := by
    rw [hcoeff 0 (Nat.zero_le N), hE, PowerSeries.coeff_mk, expCoeff_zero]
  have hprod := (IsAlgClosed.splits P).eq_prod_roots_of_monic hmonic
  have h0 : ∀ ρ ∈ P.roots, ρ ≠ 0 := by
    rintro _ hρ rfl
    have := (Polynomial.mem_roots hmonic.ne_zero).1 hρ
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hzero] at this
    exact one_ne_zero this
  obtain ⟨t, ht⟩ : ∃ t, t = P.roots.map fun ρ => ρ⁻¹ := ⟨_, rfl⟩
  -- the polynomial is the product of the `1 - b z`
  have hneg : (P.roots.map fun ρ => Polynomial.C (-ρ)).prod = 1 := by
    have := congrArg (Polynomial.eval 0) hprod
    rw [← Polynomial.coeff_zero_eq_eval_zero, hzero, Polynomial.eval_multiset_prod,
      Multiset.map_map] at this
    have h2 : (P.roots.map fun ρ => Polynomial.C (-ρ)).prod =
        Polynomial.C (P.roots.map fun ρ => -ρ).prod := by
      rw [← Multiset.prod_hom, Multiset.map_map]
      rfl
    rw [h2, ← Polynomial.C_1, this]
    exact congrArg (fun m : Multiset ℂ => Polynomial.C m.prod)
      (Multiset.map_congr rfl fun ρ _ => by simp)
  have hfac : P = (t.map fun b => 1 - Polynomial.C b * Polynomial.X).prod := by
    refine hprod.trans (Eq.trans ?_ ((congrArg (· * _) hneg).trans (one_mul _)))
    rw [ht, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ hρ => ?_)
    rw [Function.comp_apply, mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul,
      mul_inv_cancel₀ (h0 ρ hρ)]
    simp
    ring
  have hU := mk_expCoeff_powerSum_mul t
  have hPt : (t.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod = (P : PowerSeries ℂ) := by
    refine Eq.trans ?_ (congrArg Polynomial.coeToPowerSeries.ringHom hfac.symm)
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun b _ => by simp)
  rw [hPt] at hU
  have hV : PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * p n) * E = 1 := by
    refine (mk_expCoeff_add _ _).symm.trans ?_
    simp [mk_expCoeff_zero]
  have hdvd : PowerSeries.X ^ (N + 1) ∣ E - (P : PowerSeries ℂ) :=
    PowerSeries.X_pow_dvd_iff.2 fun n hn => by
      rw [map_sub, Polynomial.coeff_coe, hcoeff n (by omega), sub_self]
  have hUV : ∀ n ≤ N, expCoeff (fun n => (n : ℂ)⁻¹ * (t.map (· ^ n)).sum) n =
      expCoeff (fun n => (n : ℂ)⁻¹ * p n) n := fun n hn => by
    have h1 : PowerSeries.X ^ (N + 1) ∣
        PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * (t.map (· ^ n)).sum) -
          PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * p n) := by
      refine (hdvd.mul_left (PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * (t.map (· ^ n)).sum) *
        PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * p n))).trans (dvd_of_eq ?_)
      linear_combination PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * (t.map (· ^ n)).sum) * hV -
        PowerSeries.mk (expCoeff fun n => (n : ℂ)⁻¹ * p n) * hU
    have h2 := PowerSeries.X_pow_dvd_iff.1 h1 n (by omega)
    rwa [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at h2
  have hcard : t.card = r := by
    rw [ht, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hnat]
  lift t to Multiset ℂˣ using by
    rw [ht]
    exact Multiset.forall_mem_map_iff.2 fun ρ hρ => (inv_ne_zero (h0 ρ hρ)).isUnit
  refine ⟨t, by rwa [Multiset.card_map] at hcard, fun n hn hN => ?_⟩
  have h1 := mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 hn))
    (eq_of_expCoeff_eq_of_le hUV n hn hN)
  rwa [Multiset.map_map] at h1

/-- A character of `H` is given by the values of the generators. -/
theorem algHom_single {I : Type} (χ : CartanHalf I →ₐ[ℂ] ℂ) (y : I → ℤ)
    (g : MvPolynomial (I × ℕ+) ℂ) :
    χ (AddMonoidAlgebra.single y g) =
      MvPolynomial.aeval (fun x => χ (hNeg x.1 x.2)) g * χ (kTilde y) := by
  have h1 : χ.comp AddMonoidAlgebra.singleZeroAlgHom =
      MvPolynomial.aeval fun x => χ (hNeg x.1 x.2) :=
    MvPolynomial.algHom_ext fun x => by simp [hNeg]
  rw [← h1, AlgHom.comp_apply, ← map_mul]
  refine congrArg χ ?_
  rw [AddMonoidAlgebra.singleZeroAlgHom_apply, kTilde, AddMonoidAlgebra.single_mul_single, zero_add,
    mul_one]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- Every product of variables `Y_{i,a}` is the highest monomial of a tensor product of fundamental
modules. -/
theorem exists_isTensorOfSimples_hasTopMonomial (S : Multiset (I × ℂˣ)) :
    ∃ W : TypeOneModule C q, IsTensorOfSimples C q W ∧
      HasTopMonomial C q (qCharacter C q W) (S.map fun x => Finsupp.single x (1 : ℤ)).sum := by
  induction S using Multiset.induction_on with
  | empty =>
    obtain ⟨V, hV⟩ := exists_isTrivialModule (C := C) (q := q)
    refine ⟨V, .simple V (isSimpleModule_of_isTrivialModule hV), ?_⟩
    rw [qCharacter_of_isTrivialModule hq V hV]
    exact hasTopMonomial_one
  | cons x S ih =>
    obtain ⟨W, hW, hWtop⟩ := ih
    obtain ⟨V, hV⟩ := exists_fundamental hq hC x.1 x.2
    obtain ⟨T, hT⟩ := exists_isTensorProduct hC hind hq W V
    refine ⟨T, .tensor W V T hW hV.2.2.1 hT, ?_⟩
    have h1 := GarsideBaxter.hasTopMonomial_of_isKirillovReshetikhin hC hq hV
    rw [qCharacter_of_isTensorProduct hC hind hq W V T hT, Multiset.map_cons, Multiset.sum_cons,
      add_comm]
    refine hWtop.mul hC hq ?_
    simpa [stringExponent] using h1

/-- Highest vectors exist for all large weights and all values of the `h_{j,-n}` of bounded
degree. -/
theorem exists_highest_values (hgcd : Finset.univ.gcd C.d = 1) {N : ℕ} {ω : I → ℕ}
    (hω : ∀ i, N < ω i) (c : I → ℕ → ℂ) :
    ∃ (W : TypeOneModule C q) (top : I × ℂˣ →₀ ℤ), IsTensorOfSimples C q W ∧
      IsHighestMonomial C q W (fun i => (ω i : ℤ)) top ∧
      ∀ i n, n ≠ 0 → n ≤ N → baxterLog C q top i n = c i n := by
  -- the power sums at each node
  choose s hs hsum using fun j => exists_multiset_powerSum (hω j)
    fun n => (n : ℂ) * (quantumCartanMatrix C (q ^ n)).mulVec (fun i => c i n) j
  obtain ⟨W, hW, htop⟩ := exists_isTensorOfSimples_hasTopMonomial hC hind hq
    (∑ j, (s j).map fun b => (j, b⁻¹))
  obtain ⟨top, htop'⟩ : ∃ top, top = (Multiset.map (fun x => Finsupp.single x (1 : ℤ))
    (∑ j, (s j).map fun b => (j, b⁻¹))).sum := ⟨_, rfl⟩
  rw [← htop'] at htop
  have key : ∀ {M : Type} [AddCommMonoid M] (φ : (I × ℂˣ →₀ ℤ) →+ M),
      φ top = ∑ j, ((s j).map fun b => φ (Finsupp.single (j, b⁻¹) 1)).sum := fun φ => by
    rw [htop', map_multiset_sum, Multiset.map_map]
    refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom
      (φ ∘ fun x => Finsupp.single x (1 : ℤ)))) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg Multiset.sum (Multiset.map_map _ _ _)
  refine ⟨W, top, hW, ?_, fun i n hn hN => ?_⟩
  · have h1 : monomialWeight top = fun i => (ω i : ℤ) := by
      rw [key]
      funext i
      simp [monomialWeight_single, hs, Pi.single_apply]
    exact h1 ▸ isHighestMonomial_of_hasTopMonomial hC hq htop
  · have h1 := key (AddMonoidHom.mk' (fun top => baxterLog C q top i n) fun top top' => by
      rw [baxterLog, baxterLog, baxterLog, ← mul_add]
      exact congrArg _ (Finsupp.sum_add_index' (fun x => by simp) fun x e e' => by push_cast; ring))
    refine h1.trans ?_
    have h2 : ∀ j, ((s j).map fun b => baxterLog C q (Finsupp.single (j, b⁻¹) 1) i n).sum =
        (quantumCartanMatrix C (q ^ n))⁻¹ i j *
          (quantumCartanMatrix C (q ^ n)).mulVec (fun i => c i n) j := fun j => by
      have h3 := hsum j n hn hN
      rw [← mul_right_inj' (Nat.cast_ne_zero.2 hn : (n : ℂ) ≠ 0), mul_left_comm, ← h3,
        ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ => ?_)
      rw [baxterLog, Finsupp.sum_single_index (by simp),
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]
      simp [mul_comm]
    refine (Finset.sum_congr rfl fun j _ => h2 j).trans ?_
    change (quantumCartanMatrix C (q ^ n))⁻¹.mulVec _ i = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_det_quantumCartanMatrix hC hind hgcd hq hn), Matrix.one_mulVec]

omit hind in
/-- The characters `exp (h (y, ·))` of the dominant weights are different. -/
theorem injective_weightCharacter {h : ℂ} (hh : Complex.exp h = q) {y y' : I → ℤ}
    (H : ∀ ν : I → ℕ, Complex.exp (h * (weightPairing C y fun i => (ν i : ℤ) : ℚ)) =
      Complex.exp (h * (weightPairing C y' fun i => (ν i : ℤ) : ℚ))) : y = y' := by
  have hroot : ∀ (y : I → ℤ) (i : I), Complex.exp (h * (weightPairing C y (C.simpleRoot i) : ℚ)) =
      ((q ^ ((C.d i : ℤ) * y i) : ℂˣ) : ℂ) := fun y i => by
    rw [Checks.WeightForm.weightPairing_simpleRoot_right hC, Units.val_zpow_eq_zpow_val, ← hh,
      ← Complex.exp_int_mul]
    push_cast
    ring_nf
  funext i
  set ν : I → ℕ := fun j => (C.simpleRoot i j).toNat
  set ν' : I → ℕ := fun j => (-C.simpleRoot i j).toNat
  have hν : (fun j => (ν j : ℤ)) = C.simpleRoot i + fun j => (ν' j : ℤ) := by
    funext j
    simp only [Pi.add_apply, ν, ν']
    omega
  have h1 := H ν
  rw [hν, weightPairing_add_right, weightPairing_add_right, Rat.cast_add, Rat.cast_add, mul_add,
    mul_add, Complex.exp_add, Complex.exp_add, H ν', hroot, hroot] at h1
  have h2 := Units.ext (mul_right_cancel₀ (Complex.exp_ne_zero _) h1)
  have h3 := (injective_zpow_iff_not_isOfFinOrder.2 hq) h2
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne') h3

/-- The values of the `h_{j,-n}` on a highest vector are those that give the exponents of Baxter's
series. -/
theorem map_hNeg_eq (hgcd : Finset.univ.gcd C.d = 1) {W : TypeOneModule C q}
    (hW : IsTensorOfSimples C q W) {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (htop : IsHighestMonomial C q W ω top) {w : W} (hw0 : w ≠ 0)
    (hw : w ∈ QuantumAffine.weightSpace C q W ω) {χ : CartanHalf I →ₐ[ℂ] ℂ}
    (hχ : ∀ j (n : ℕ+), (qInt q (C.d j) • QuantumAffine.h C q j ⟨-(n : ℤ), by simp⟩) • w =
      χ (hNeg j n) • w) {n : ℕ+} {b : I → ℂ}
    (hb : ∀ i, baxterLog C q top i n = (qInt q (C.d i) * qInt (qPow C q i) (n : ℕ))⁻¹ *
      Matrix.vecMul b (quantumCartanMatrix C (q ^ (n : ℕ)))⁻¹ i) (j : I) : χ (hNeg j n) = b j := by
  have h1 : Matrix.vecMul (fun j => χ (hNeg j n)) (quantumCartanMatrix C (q ^ (n : ℕ)))⁻¹ =
      Matrix.vecMul b (quantumCartanMatrix C (q ^ (n : ℕ)))⁻¹ := by
    funext i
    have h2 := map_hTilde hC hind hgcd hq hW htop hw0 hw hχ i n.ne_zero
    have h3 : qInt q (C.d i) * qInt (qPow C q i) (n : ℕ) ≠ 0 := mul_ne_zero
      (qInt_ne_zero hq (Nat.cast_ne_zero.2 (C.d_pos i).ne'))
      (qInt_ne_zero (fun h => hq (h.of_pow (C.d_pos i).ne')) (Nat.cast_ne_zero.2 n.ne_zero))
    rw [hb, mul_inv_cancel_left₀ h3, PNat.coe_toPNat', hTilde, map_sum] at h2
    rw [← h2, Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h4 := congrArg (fun v => Matrix.vecMul v (quantumCartanMatrix C (q ^ (n : ℕ)))) h1
  simp only [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
    (isUnit_det_quantumCartanMatrix hC hind hgcd hq n.ne_zero), Matrix.vecMul_one] at h4
  exact congrFun h4 j

/-- **An element of `H` is determined by its values on highest vectors.** -/
theorem eq_zero_of_forall_highest (hgcd : Finset.univ.gcd C.d = 1) {h : ℂ} (hh : Complex.exp h = q)
    {f : CartanHalf I}
    (hf : ∀ W : TypeOneModule C q, IsTensorOfSimples C q W → ∀ ω top,
      IsHighestMonomial C q W ω top → ∀ w ∈ QuantumAffine.weightSpace C q W ω, w ≠ 0 →
      ∀ χ : CartanHalf I →ₐ[ℂ] ℂ,
        (∀ y, χ (kTilde y) = Complex.exp (h * (weightPairing C y ω : ℂ))) →
        (∀ j (n : ℕ+), (qInt q (C.d j) • QuantumAffine.h C q j ⟨-(n : ℤ), by simp⟩) • w =
          χ (hNeg j n) • w) → χ f = 0) : f = 0 := by
  classical
  -- the degrees of the `h_{j,-n}` in `f`
  set N := f.coeff.support.sup fun y => (f.coeff y).vars.sup fun x => (x.2 : ℕ) with hN
  have hvars : ∀ y, ∀ x ∈ (f.coeff y).vars, (x.2 : ℕ) ≤ N := fun y x hx =>
    (Finset.le_sup (f := fun x : I × ℕ+ => (x.2 : ℕ)) hx).trans
      (Finset.le_sup (f := fun y => (f.coeff y).vars.sup fun x => (x.2 : ℕ))
        (Finsupp.mem_support_iff.2 fun h0 => by simp [h0] at hx))
  -- all values of the `h_{j,-n}` occur
  have key : ∀ ω : I → ℕ, (∀ i, N < ω i) → f.coeff.sum (fun y g =>
      Complex.exp (h * (weightPairing C y fun i => (ω i : ℤ) : ℚ)) • g) = 0 := fun ω hω => by
    refine MvPolynomial.funext fun b => ?_
    obtain ⟨W, top, hW, htop, hL⟩ := exists_highest_values hC hind hq hgcd hω fun i n =>
      (qInt q (C.d i) * qInt (qPow C q i) n)⁻¹ *
        Matrix.vecMul (fun j => b (j, n.toPNat')) (quantumCartanMatrix C (q ^ n))⁻¹ i
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop.1
    obtain ⟨χ, hκ, hχ⟩ := exists_algHom_highest hC hind hq hW htop hw h
    have hval : ∀ x : I × ℕ+, (x.2 : ℕ) ≤ N → χ (hNeg x.1 x.2) = b x := fun x hx =>
      map_hNeg_eq hC hind hq hgcd hW htop hw0 hw hχ (b := fun j => b (j, x.2)) (fun i => by
        rw [hL i x.2 x.2.ne_zero hx, PNat.coe_toPNat']) x.1
    rw [map_zero, ← hf W hW _ top htop w hw hw0 χ hκ hχ]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f, map_finsuppSum]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [algHom_single, MvPolynomial.smul_eval, hκ, mul_comm]
    refine congrArg (· * _) (MvPolynomial.eval₂Hom_congr' rfl (fun x hx _ => ?_) rfl)
    exact (hval x (hvars y x hx)).symm
  -- the characters of the dominant weights are independent
  have hψ : ∀ y : I → ℤ, ∃ ψ : Multiplicative (I → ℕ) →* ℂ, ∀ ν : I → ℕ, ψ (.ofAdd ν) =
      Complex.exp (h * (weightPairing C y fun i => (ν i : ℤ) : ℚ)) := fun y =>
    ⟨Complex.expMonoidHom.comp (AddMonoidHom.toMultiplicative ((AddMonoidHom.mulLeft h).comp
      ((Rat.castHom ℂ).toAddMonoidHom.comp (AddMonoidHom.mk'
        (fun ν : I → ℕ => weightPairing C y fun i => (ν i : ℤ)) fun ν ν' => by
          rw [← weightPairing_add_right]
          congr 1)))), fun _ => rfl⟩
  choose ψ hψ using hψ
  have hli := (linearIndependent_monoidHom (Multiplicative (I → ℕ)) ℂ).comp ψ fun y y' hy =>
    injective_weightCharacter hC hq hh fun ν => by rw [← hψ, ← hψ, hy]
  rw [linearIndependent_iff'] at hli
  ext y d
  by_cases hy : y ∈ f.coeff.support
  · have h1 := hli f.coeff.support (fun y => Complex.exp (h * (weightPairing C y fun _ =>
      ((N + 1 : ℕ) : ℤ) : ℚ)) * (f.coeff y).coeff d) (funext fun ν => ?_) y hy
    · simpa using h1
    · have h2 := congrArg (MvPolynomial.coeff d)
        (key (fun i => N + 1 + ν.toAdd i) fun i => by omega)
      rw [Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at h2
      rw [Finset.sum_apply, Pi.zero_apply, ← h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h3 : (fun i => ((N + 1 + ν.toAdd i : ℕ) : ℤ)) =
          (fun _ => ((N + 1 : ℕ) : ℤ)) + fun i => (ν.toAdd i : ℤ) :=
        funext fun i => Nat.cast_add _ _
      rw [MvPolynomial.coeff_smul, h3, weightPairing_add_right, Rat.cast_add, mul_add,
        Complex.exp_add, ← hψ y ν.toAdd]
      exact mul_right_comm _ _ _
  · rw [Finsupp.notMem_support_iff.1 hy]
    rfl

end Published5.QCharacterTrace
