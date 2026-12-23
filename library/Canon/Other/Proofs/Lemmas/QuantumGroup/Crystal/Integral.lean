import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPowerCoproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralFormWords
import Canon.Other.Proofs.QuantumGroup.Crystal.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Qify

/-!
# The integral form and the string decomposition of `f`

For `x = ∑ θ_i^(a) u_a` with `e'_i u_a = 0` the component `u_a` is
`q_i^(a(a-1)/2) ∑ₘ (-1)^m q_i^(-m(m-1)/2) θ_i^(m) e'_i^(m+a) x`. Hence the components of an element
of the integral form lie in it, and the integral form is the sum of its homogeneous parts.

## Main definitions

* `Canon.NegativeHalf.kerComponent`: the component `u_a`.

## Main statements

* `Canon.NegativeHalf.kerComponent_mem_integralForm`
* `Canon.NegativeHalf.exists_theta_pow_mul_eq`
* `Canon.NegativeHalf.mem_iSup_integralPart`
-/

noncomputable section

open Finset

namespace Canon.NegativeHalf

variable {I : Type*} (D : CartanDatum I) (i : I)

/-- The component `u_a` of `x = ∑ θ_i^(a) u_a` in the kernel of `e'_i`. -/
def kerComponent (a : ℕ) : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D :=
  (LinearMap.ker (skewDerivation (D := D) i)).subtype ∘ₗ Finsupp.lapply a ∘ₗ
    (dividedPowerEquiv D i).symm.toLinearMap

variable {D i}

@[simp] lemma skewDerivation_kerComponent (a : ℕ) (x : NegativeHalf D) :
    skewDerivation i (kerComponent D i a x) = 0 :=
  LinearMap.mem_ker.1 ((dividedPowerEquiv D i).symm x a).2

lemma kerComponent_dividedPower_mul {u : NegativeHalf D} (hu : skewDerivation i u = 0)
    (a b : ℕ) : kerComponent D i a (dividedPower i b * u) = if b = a then u else 0 := by
  simp only [kerComponent, LinearMap.comp_apply, LinearEquiv.coe_coe,
    dividedPowerEquiv_symm_apply hu, Finsupp.lapply_apply, Finsupp.single_apply]
  split_ifs <;> rfl

lemma dividedPowerEquiv_apply (c : ℕ →₀ LinearMap.ker (skewDerivation (D := D) i)) :
    dividedPowerEquiv D i c = c.sum fun a u => dividedPower i a * (u : NegativeHalf D) := by
  simp [dividedPowerEquiv, Finsupp.lsum_apply, LinearEquiv.ofBijective_apply, Finsupp.sum]

/-- Only finitely many components are non-zero, and they give `x` back. -/
lemma exists_sum_kerComponent (x : NegativeHalf D) :
    ∃ N, (∀ a, N ≤ a → kerComponent D i a x = 0) ∧
      ∑ a ∈ range N, dividedPower i a * kerComponent D i a x = x := by
  set c := (dividedPowerEquiv D i).symm x with hc
  refine ⟨c.support.sup id + 1, fun a ha => ?_, ?_⟩
  · have : a ∉ c.support := fun h => by
      have := le_sup (f := id) h
      simp only [id_eq] at this
      omega
    change ((c a : LinearMap.ker (skewDerivation (D := D) i)) : NegativeHalf D) = 0
    rw [Finsupp.notMem_support_iff.1 this, ZeroMemClass.coe_zero]
  · have hx : dividedPowerEquiv D i c = x := LinearEquiv.apply_symm_apply _ x
    conv_rhs => rw [← hx]
    rw [dividedPowerEquiv_apply]
    refine (Finsupp.sum_of_support_subset c (s := range (c.support.sup id + 1)) (fun a ha => ?_)
      (fun a (u : LinearMap.ker (skewDerivation (D := D) i)) =>
        dividedPower i a * (u : NegativeHalf D)) fun _ _ => by simp).symm
    have := le_sup (f := id) ha
    simp only [id_eq] at this
    exact mem_range.2 (by omega)

/-- A linear condition on `θ_i^(b) u`, `e'_i u = 0`, holds everywhere. -/
lemma linearMap_ext_dividedPower_mul {N : Type*} [AddCommMonoid N] [Module (RatFunc ℚ) N]
    {f g : NegativeHalf D →ₗ[RatFunc ℚ] N}
    (h : ∀ (b : ℕ) (u : NegativeHalf D), skewDerivation i u = 0 →
      f (dividedPower i b * u) = g (dividedPower i b * u)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨N, -, hx⟩ := exists_sum_kerComponent (i := i) x
  rw [← hx, map_sum, map_sum]
  exact sum_congr rfl fun a _ => h a _ (skewDerivation_kerComponent a x)

lemma pow_skewDerivation_dividedPower_mul {u : NegativeHalf D} (hu : skewDerivation i u = 0)
    (k r : ℕ) :
    ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ k)
        (dividedPower i (k + r) * u) =
      (((qVar ^ D.d i) ^ ((r.choose 2 : ℤ) - ((k + r).choose 2 : ℤ)) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • (dividedPower i r * u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, show k + 1 + r = k + r + 1 by omega,
      skewDerivation_dividedPower_mul hu, map_smul, ih, smul_smul, ← Units.val_mul, ← zpow_add,
      Nat.choose_succ_succ' (k + r) 1, Nat.choose_one_right]
    congr 3
    push_cast
    ring

lemma pow_skewDerivation_eq_zero {u : NegativeHalf D} (hu : skewDerivation i u = 0) {b k : ℕ}
    (h : b < k) :
    ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ k) (dividedPower i b * u) =
      0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + b := ⟨k - b - 1, by omega⟩
  have h0 := pow_skewDerivation_dividedPower_mul hu b 0
  rw [add_zero] at h0
  rw [pow_add, Module.End.mul_apply, h0, map_smul, pow_succ, Module.End.mul_apply,
    show dividedPower (D := D) i 0 = 1 by simp [dividedPower, qFactorial_zero], one_mul, hu,
    map_zero, smul_zero]

variable (D i) in
/-- The operator `∑ (m < N) (-1)^m q_i^(-m(m-1)/2) θ_i^(m) e'_i^(m+a)`, scaled by
`q_i^(a(a-1)/2)`. -/
def componentFormula (N a : ℕ) : Module.End (RatFunc ℚ) (NegativeHalf D) :=
  (((qVar ^ D.d i) ^ (a.choose 2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • ∑ m ∈ range N,
    ((-1 : RatFunc ℚ) ^ m *
      (((qVar ^ D.d i) ^ (-(m.choose 2 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
      (LinearMap.mulLeft (RatFunc ℚ) (dividedPower i m) ∘ₗ
        (skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ (m + a))

lemma componentFormula_dividedPower_mul {u : NegativeHalf D} (hu : skewDerivation i u = 0)
    {N b : ℕ} (hb : b < N) (a : ℕ) :
    componentFormula D i N a (dividedPower i b * u) = if b = a then u else 0 := by
  rw [componentFormula, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rcases lt_or_ge b a with hba | hab
  · rw [sum_eq_zero fun m _ => ?_, smul_zero, if_neg hba.ne]
    rw [pow_skewDerivation_eq_zero hu (by omega), mul_zero, smul_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [smul_sum, ← sum_subset (range_subset_range.2 (show r + 1 ≤ N by omega)) fun m _ hm => ?_]
  swap
  · rw [mem_range] at hm
    rw [pow_skewDerivation_eq_zero hu (by omega), mul_zero, smul_zero, smul_zero]
  have hterm : ∀ m ∈ range (r + 1),
      (((qVar ^ D.d i) ^ (a.choose 2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((-1 : RatFunc ℚ) ^ m *
          (((qVar ^ D.d i) ^ (-(m.choose 2 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
          (dividedPower i m *
            ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ (m + a))
              (dividedPower i (a + r) * u)) =
      (((-1 : RatFunc ℚ) ^ m *
          (((qVar ^ D.d i) ^ (-((m : ℤ) * ((r : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          qBinom (qVar ^ D.d i) r m) *
        (((qVar ^ D.d i) ^ (-((a : ℤ) * r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) •
        (dividedPower i r * u) := by
    intro m hm
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hm))
    rw [show a + (m + s) = m + a + s by omega, pow_skewDerivation_dividedPower_mul hu,
      mul_smul_comm, ← mul_assoc, dividedPower_mul, smul_mul_assoc, smul_smul, smul_smul,
      smul_smul]
    congr 1
    have hexp : (((qVar ^ D.d i) ^ (a.choose 2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        (((qVar ^ D.d i) ^ (-(m.choose 2 : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        (((qVar ^ D.d i) ^ ((s.choose 2 : ℤ) - ((m + a + s).choose 2 : ℤ)) : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) =
        (((qVar ^ D.d i) ^ (-((m : ℤ) * (((m + s : ℕ) : ℤ) - 1))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          (((qVar ^ D.d i) ^ (-((a : ℤ) * (m + s : ℕ))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 2
      qify
      simp only [Nat.cast_choose_two]
      push_cast
      ring
    linear_combination (-1 : RatFunc ℚ) ^ m * qBinom (qVar ^ D.d i) (m + s) m * hexp
  rw [sum_congr rfl hterm, ← sum_smul, ← sum_mul]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [dividedPower, qFactorial_zero]
  · rw [sum_neg_one_pow_mul_qBinom _ hr, zero_mul, zero_smul, if_neg (by omega)]

/-- The formula for the components. -/
lemma kerComponent_eq_componentFormula {N : ℕ} {x : NegativeHalf D}
    (hN : ∀ b, N ≤ b → kerComponent D i b x = 0) (a : ℕ) :
    kerComponent D i a x = componentFormula D i N a x := by
  obtain ⟨M, hM, hx⟩ := exists_sum_kerComponent (i := i) x
  conv_rhs => rw [← hx, map_sum]
  conv_lhs => rw [← hx, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rcases lt_or_ge b N with hb | hb
  · rw [componentFormula_dividedPower_mul (skewDerivation_kerComponent b x) hb,
      kerComponent_dividedPower_mul (skewDerivation_kerComponent b x)]
  · rw [hN b hb, mul_zero, map_zero, map_zero]

/-! ### Weights -/

/-- `e'_i` lowers the weight by `α_i`, with the truncated difference. -/
lemma skewDerivation_mem_weightSpace_tsub (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace ν) :
    skewDerivation i x ∈ weightSpace (ν - Finsupp.single i 1) ∧
      (ν i = 0 → skewDerivation i x = 0) := by
  classical
  refine ⟨?_, fun h => skewDerivation_eq_zero_of_apply_eq_zero i h hx⟩
  rcases Nat.eq_zero_or_pos (ν i) with h | h
  · rw [skewDerivation_eq_zero_of_apply_eq_zero i h hx]
    exact zero_mem _
  · refine skewDerivation_mem_weightSpace i ?_
    rwa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h)]

lemma pow_skewDerivation_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace ν) : ∀ k : ℕ,
    ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ k) x ∈
        weightSpace (ν - Finsupp.single i k) ∧
      (ν i < k → ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ k) x = 0)
  | 0 => ⟨by simpa using hx, fun h => by omega⟩
  | k + 1 => by
    have ih := pow_skewDerivation_mem_weightSpace i hx k
    have h := skewDerivation_mem_weightSpace_tsub i ih.1
    rw [pow_succ', Module.End.mul_apply]
    rw [Finsupp.single_add, ← tsub_tsub]
    refine ⟨h.1, fun hk => ?_⟩
    rcases Nat.lt_or_ge (ν i) k with hlt | hge
    · rw [ih.2 hlt, map_zero]
    · refine h.2 ?_
      simp
      omega

/-- The components of a homogeneous element are homogeneous. -/
lemma kerComponent_mem_weightSpace {ν : I →₀ ℕ} {x : NegativeHalf D} (hx : x ∈ weightSpace ν)
    (a : ℕ) : kerComponent D i a x ∈ weightSpace (ν - Finsupp.single i a) ∧
      (ν i < a → kerComponent D i a x = 0) := by
  obtain ⟨N, hN, -⟩ := exists_sum_kerComponent (i := i) x
  rw [kerComponent_eq_componentFormula hN, componentFormula, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine ⟨Submodule.smul_mem _ _ (sum_mem fun m _ => Submodule.smul_mem _ _ ?_), fun h => ?_⟩
  · rcases Nat.lt_or_ge (ν i) (m + a) with hlt | hge
    · rw [LinearMap.comp_apply, (pow_skewDerivation_mem_weightSpace i hx _).2 hlt, map_zero]
      exact zero_mem _
    · have := mul_mem_weightSpace (dividedPower_mem_weightSpace (D := D) i m)
        (pow_skewDerivation_mem_weightSpace i hx (m + a)).1
      rw [show Finsupp.single i m + (ν - Finsupp.single i (m + a)) = ν - Finsupp.single i a from
        Finsupp.ext fun j => by
          rcases eq_or_ne j i with rfl | hj
          · simp
            omega
          · simp [Finsupp.single_eq_of_ne hj]] at this
      exact this
  · rw [sum_eq_zero fun m _ => ?_, smul_zero]
    rw [LinearMap.smul_apply, LinearMap.comp_apply,
      (pow_skewDerivation_mem_weightSpace i hx _).2 (by omega), map_zero, smul_zero]

/-! ### The integral form -/

lemma smul_mem_integralForm {c : RatFunc ℚ} (hc : c ∈ integralLaurent) {x : NegativeHalf D}
    (hx : x ∈ integralForm D) : c • x ∈ integralForm D := by
  obtain ⟨p, rfl⟩ := hc
  exact Subalgebra.smul_mem _ hx p

lemma qi_zpow_mem_integralLaurent (D : CartanDatum I) (i : I) (n : ℤ) :
    (((qVar ^ D.d i) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ integralLaurent := by
  rw [← zpow_natCast qVar (D.d i), ← zpow_mul]
  exact qVar_zpow_mem_integralLaurent _

/-- The integral form is stable under `e'_i`. -/
lemma skewDerivation_mem_integralForm (i : I) {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    skewDerivation i x ∈ integralForm D := by
  suffices h : skewDerivation i x ∈ integralForm D ∧ twist i x ∈ integralForm D from h.1
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨⟨l, n⟩, rfl⟩ := hy
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne l i with rfl | hl
      · cases n with
        | zero => simp [dividedPower, qFactorial_zero]
        | succ n =>
          rw [skewDerivation_dividedPower]
          exact smul_mem_integralForm (qi_zpow_mem_integralLaurent D l _)
            (dividedPower_mem_integralForm l n)
      · have h0 : skewDerivation i (dividedPower (D := D) l n) = 0 :=
          (skewDerivation_mem_weightSpace_tsub i (dividedPower_mem_weightSpace l n)).2
            (Finsupp.single_eq_of_ne' hl)
        rw [h0]
        exact zero_mem _
    · rw [twist_of_mem i (dividedPower_mem_weightSpace l n)]
      exact smul_mem_integralForm (qVar_zpow_mem_integralLaurent _)
        (dividedPower_mem_integralForm l n)
  | algebraMap c =>
    rw [algebraMap_laurent, AlgHom.commutes, ← algebraMap_laurent]
    refine ⟨?_, Subalgebra.algebraMap_mem _ c⟩
    rw [algebraMap_laurent, Algebra.algebraMap_eq_smul_one, map_smul, skewDerivation_one,
      smul_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  | mul a b ha' hb' ha hb =>
    rw [skewDerivation_mul, map_mul]
    exact ⟨add_mem (mul_mem ha.1 hb') (mul_mem ha.2 hb.1), mul_mem ha.2 hb.2⟩

lemma pow_skewDerivation_mem_integralForm (i : I) {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    ∀ k : ℕ, ((skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)) ^ k) x ∈ integralForm D
  | 0 => by simpa using hx
  | k + 1 => by
    rw [pow_succ', Module.End.mul_apply]
    exact skewDerivation_mem_integralForm i (pow_skewDerivation_mem_integralForm i hx k)

/-- The components of an element of the integral form lie in it. -/
theorem kerComponent_mem_integralForm {x : NegativeHalf D} (hx : x ∈ integralForm D) (a : ℕ) :
    kerComponent D i a x ∈ integralForm D := by
  obtain ⟨N, hN, -⟩ := exists_sum_kerComponent (i := i) x
  rw [kerComponent_eq_componentFormula hN, componentFormula, LinearMap.smul_apply,
    LinearMap.sum_apply]
  refine smul_mem_integralForm (qi_zpow_mem_integralLaurent D i _) (sum_mem fun m _ => ?_)
  refine smul_mem_integralForm (mul_mem (pow_mem (neg_mem (one_mem _)) m)
    (qi_zpow_mem_integralLaurent D i _)) ?_
  exact mul_mem (dividedPower_mem_integralForm i m) (pow_skewDerivation_mem_integralForm i hx _)

/-- The components below `n` of a left multiple of `θ_i^n` vanish. -/
lemma kerComponent_theta_pow_mul {n a : ℕ} (ha : a < n) (y : NegativeHalf D) :
    kerComponent D i a (theta i ^ n * y) = 0 := by
  obtain ⟨N, -, hy⟩ := exists_sum_kerComponent (i := i) y
  rw [← hy, mul_sum, map_sum]
  refine sum_eq_zero fun b _ => ?_
  rw [← mul_assoc, theta_pow_eq, smul_mul_assoc, dividedPower_mul, smul_smul, smul_mul_assoc,
    map_smul, kerComponent_dividedPower_mul (skewDerivation_kerComponent b y),
    if_neg (by omega), smul_zero]

/-- An element is a left multiple of `θ_i^n` when its components below `n` vanish. -/
lemma exists_theta_pow_mul_eq {n : ℕ} {x : NegativeHalf D}
    (h : ∀ a < n, kerComponent D i a x = 0) : ∃ y, x = theta i ^ n * y := by
  obtain ⟨N, -, hx⟩ := exists_sum_kerComponent (i := i) x
  refine ⟨∑ a ∈ range N, if n ≤ a then
    (qFactorial (qVar ^ D.d i) a)⁻¹ • (theta i ^ (a - n) * kerComponent D i a x) else 0, ?_⟩
  conv_lhs => rw [← hx]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with hna
  · rw [mul_smul_comm, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hna, dividedPower,
      smul_mul_assoc]
  · rw [h a (by omega), mul_zero, mul_zero]

/-! ### The grading of the integral form -/

variable (D) in
/-- The part `U_ℤ ∩ f_ν` of the integral form. -/
def integralPart (ν : I →₀ ℕ) : Submodule (LaurentPolynomial ℤ) (NegativeHalf D) :=
  (integralWeightSpace D ν).map (integralForm D).val.toLinearMap

lemma mem_integralPart {ν : I →₀ ℕ} {x : NegativeHalf D} :
    x ∈ integralPart D ν ↔ x ∈ integralForm D ∧ x ∈ weightSpace ν :=
  ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩

/-- The integral form is the sum of its homogeneous parts. -/
lemma mem_iSup_integralPart {x : NegativeHalf D} (hx : x ∈ integralForm D) :
    x ∈ ⨆ ν, integralPart D ν := by
  have hx' : x ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedWord D)) := by
    rw [span_dividedWord]
    exact hx
  refine Submodule.span_le.2 ?_ hx'
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_iSup_of_mem _
    (mem_integralPart.2 ⟨dividedWord_mem w, dividedWord_mem_weightSpace w⟩)

end Canon.NegativeHalf

end
