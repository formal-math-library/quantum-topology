import Canon.NumberTheory.PAdicHodge.Overconvergent.Ring
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace OverconvergentRingSanity

open Polynomial Filter WittVector

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type*} [CommRing F] [CharP F p] [PerfectRing F p]

variable (p) in
/-- The Witt vector with Teichmüller coordinates `x_k = a^{e(k)}`, i.e. Witt coordinates
`(a^{e(k)})^{p^k}`. -/
def expVec (e : ℕ → ℕ) (a : F) : WittVector p F :=
  WittVector.mk p fun k => (a ^ e k) ^ p ^ k

/-- The Teichmüller coordinates of `expVec e a` are `a^{e(k)}`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem teichmullerCoeff_expVec (e : ℕ → ℕ) (a : F) (k : ℕ) :
    teichmullerCoeff p (expVec p e a) k = a ^ e k :=
  show (iterateFrobeniusEquiv F p k).symm (iterateFrobeniusEquiv F p k (a ^ e k)) = a ^ e k from
    RingEquiv.symm_apply_apply _ _

/-- The Teichmüller coordinates of `[a]` are `(a, 0, 0, …)`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem teichmullerCoeff_teichmuller (a : F) (k : ℕ) :
    teichmullerCoeff p (teichmuller p a) k = if k = 0 then a else 0 := by
  rcases k with _ | k
  · rw [if_pos rfl, teichmullerCoeff, teichmuller_coeff_zero, RingEquiv.symm_apply_eq,
      iterateFrobeniusEquiv_zero_apply]
  · rw [if_neg k.succ_ne_zero, teichmullerCoeff, teichmuller_coeff_pos p a _ k.succ_pos, map_zero]

/-- The Teichmüller coordinates of `p[a]` are `(0, a, 0, …)`, although its Witt coordinates are
`(0, a^p, 0, …)`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem teichmullerCoeff_teichmuller_mul_p (a : F) (k : ℕ) :
    teichmullerCoeff p (teichmuller p a * (p : WittVector p F)) k = if k = 1 then a else 0 := by
  rw [teichmullerCoeff, ← verschiebung_frobenius]
  rcases k with _ | k
  · rw [verschiebung_coeff_zero, map_zero, if_neg zero_ne_one]
  · rw [show k + 1 = Nat.succ k from rfl, verschiebung_coeff_succ, coeff_frobenius_charP]
    rcases k with _ | k
    · rw [teichmuller_coeff_zero, if_pos rfl, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def,
        pow_one]
    · rw [teichmuller_coeff_pos p a _ k.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero, map_zero,
        if_neg (by omega)]

variable (v : AddValuation F (WithTop ℝ))

/-- `w_k([a]) = v(a)` for every `k`: the infimum runs over `x_0, …, x_k`, not only `x_k`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem truncatedVal_teichmuller (a : F) (k : ℕ) : truncatedVal v k (teichmuller p a) = v a := by
  induction k with
  | zero => rw [truncatedVal, Finset.range_one, Finset.inf_singleton,
      teichmullerCoeff_teichmuller, if_pos rfl]
  | succ k ih =>
    rw [truncatedVal, Finset.range_add_one, Finset.inf_insert, teichmullerCoeff_teichmuller,
      if_neg k.succ_ne_zero, AddValuation.map_zero, top_inf_eq]
    exact ih

/-- `w_1(p[a]) = v(a)`: the index `k` itself is included in `w_k`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem truncatedVal_one_teichmuller_mul_p (a : F) :
    truncatedVal v 1 (teichmuller p a * (p : WittVector p F)) = v a := by
  rw [truncatedVal, Finset.range_add_one, Finset.inf_insert, Finset.range_one, Finset.inf_singleton,
    teichmullerCoeff_teichmuller_mul_p, teichmullerCoeff_teichmuller_mul_p, if_pos rfl,
    if_neg zero_ne_one, AddValuation.map_zero, inf_top_eq]

/-- `v^{(0,r]}(p[a]) = v(a) + 1/r`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem overconvergentVal_teichmuller_mul_p (r c : ℝ) (a : F) (ha : v a = c) :
    overconvergentVal v r (teichmuller p a * (p : WittVector p F)) = ((c + 1 / r : ℝ) : EReal) := by
  refine le_antisymm ((iInf_le _ 1).trans_eq ?_) (le_iInf fun k => ?_)
  · rw [teichmullerCoeff_teichmuller_mul_p, if_pos rfl, ha, Nat.cast_one, ← WithTop.coe_add]
    rfl
  · rw [teichmullerCoeff_teichmuller_mul_p]
    split_ifs with hk
    · subst hk
      rw [ha, Nat.cast_one, ← WithTop.coe_add]
      exact le_rfl
    · rw [AddValuation.map_zero, top_add]
      exact le_top

/-- Teichmüller lifts are overconvergent of every radius.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem teichmuller_mem_overconvergent (r : ℝ) (a : F) :
    teichmuller p a ∈ overconvergent v r := by
  rw [mem_overconvergent]
  intro M
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [teichmullerCoeff_teichmuller, if_neg (by omega), AddValuation.map_zero, top_add]
  exact le_top

/-- For `v(a) = -1`, `x = Σ pᵏ[aᵏ]` lies in `Ã^{(0,1/2]}`: `v(x_k) + 2k = k → ∞`.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem expVec_mem_overconvergent_half (a : F) (ha : v a = ((-1 : ℝ) : WithTop ℝ)) :
    expVec p id a ∈ overconvergent v (1 / 2) := by
  rw [mem_overconvergent]
  intro M
  filter_upwards [eventually_ge_atTop ⌈M⌉₊] with k hk
  rw [teichmullerCoeff_expVec, AddValuation.map_pow, ha, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_le_coe, nsmul_eq_mul]
  have := Nat.ceil_le.mp hk
  have h2 : ((id k : ℕ) : ℝ) * -1 + (k : ℝ) / (1 / 2) = k := by simp only [id]; ring
  linarith

/-- For `v(a) = -1`, `x = Σ pᵏ[aᵏ]` is not in `Ã^{(0,1]}`: `v(x_k) + k = 0` stays bounded.
Catalogue: nt-def-ring-of-overconvergent-elements. -/
theorem expVec_not_mem_overconvergent_one (a : F) (ha : v a = ((-1 : ℝ) : WithTop ℝ)) :
    expVec p id a ∉ overconvergent v 1 := by
  rw [mem_overconvergent]
  intro h
  obtain ⟨k, hk⟩ := (h 1).exists
  rw [teichmullerCoeff_expVec, AddValuation.map_pow, ha, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_le_coe, nsmul_eq_mul] at hk
  simp only [id, div_one] at hk
  linarith

/-- Every `Ã^{(0,r]}` with `r > 0` lies in `Ã†`.
Catalogue: nt-def-ring-of-overconvergent-elements-unbounded-radius. -/
theorem overconvergent_subset_overconvergentDagger (r : ℝ) (hr : 0 < r) :
    overconvergent v r ⊆ overconvergentDagger (p := p) v :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨r, hr, hx⟩

/-- For `v(a) = -1`, `x = Σ pᵏ[aᵏ]` lies in `Ã†` (though not in `Ã^{(0,1]}`).
Catalogue: nt-def-ring-of-overconvergent-elements-unbounded-radius. -/
theorem expVec_mem_overconvergentDagger (a : F) (ha : v a = ((-1 : ℝ) : WithTop ℝ)) :
    expVec p id a ∈ overconvergentDagger v :=
  Set.mem_iUnion₂.mpr ⟨1 / 2, by norm_num, expVec_mem_overconvergent_half v a ha⟩

/-- For `v(a) = -1`, `x = Σ pᵏ[a^{k²}]` is not in `Ã†`: `-k² + k/r → -∞` for every `r > 0`.
Catalogue: nt-def-ring-of-overconvergent-elements-unbounded-radius. -/
theorem expVec_sq_not_mem_overconvergentDagger (a : F) (ha : v a = ((-1 : ℝ) : WithTop ℝ)) :
    expVec p (fun k => k ^ 2) a ∉ overconvergentDagger v := by
  simp only [overconvergentDagger, Set.mem_iUnion, not_exists]
  intro r hr h
  rw [mem_overconvergent] at h
  obtain ⟨k, hk, hk'⟩ := ((h 0).and (eventually_ge_atTop (⌈1 / r⌉₊ + 1))).exists
  rw [teichmullerCoeff_expVec, AddValuation.map_pow, ha, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    WithTop.coe_le_coe, nsmul_eq_mul] at hk
  push_cast at hk
  have h1 : 1 / r < (k : ℝ) := by
    have h3 := Nat.le_ceil (1 / r)
    have h4 : ((⌈1 / r⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'
    push_cast at h4
    linarith
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) h1
  have h5 : (k : ℝ) / r < k * k := by
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left h1 hk0
  nlinarith

section CanonicalLift

variable {O A : Type*} [CommRing O] [CommRing A] [HenselianLocalRing A] [Algebra O A]

/-- `π̃_K` is a root of `P_K`.
Catalogue: nt-con-the-canonical-lift-k-ak-of-a-uniformizer-k. -/
theorem isRoot_canonicalLift (P : O[X]) (hP : P.Monic) (πK : IsLocalRing.ResidueField A)
    (h₀ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).IsRoot πK)
    (h₁ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).derivative.eval πK ≠ 0) :
    (P.map (algebraMap O A)).IsRoot (HenselianLocalRing.canonicalLift P hP πK h₀ h₁) := by
  unfold HenselianLocalRing.canonicalLift
  generalize_proofs
  rename_i h
  exact (Classical.choose_spec h).1

/-- `π̃_K ≡ π_K` modulo the maximal ideal: it reduces to `π_K` in the residue field.
Catalogue: nt-con-the-canonical-lift-k-ak-of-a-uniformizer-k. -/
theorem residue_canonicalLift (P : O[X]) (hP : P.Monic) (πK : IsLocalRing.ResidueField A)
    (h₀ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).IsRoot πK)
    (h₁ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).derivative.eval πK ≠ 0) :
    IsLocalRing.residue A (HenselianLocalRing.canonicalLift P hP πK h₀ h₁) = πK := by
  unfold HenselianLocalRing.canonicalLift
  generalize_proofs
  rename_i h
  have h2 := (IsLocalRing.residue_eq_zero_iff _).mpr (Classical.choose_spec h).2
  rw [map_sub, sub_eq_zero, Function.surjInv_eq (IsLocalRing.residue_surjective (R := A))] at h2
  exact h2

/-- The source's case (1): for `P_K = X - c`, the canonical lift of the reduction of `c` is `c`
(for `c = πε`, `π̃_{K_0} = πε`), not another lift of it.
Catalogue: nt-con-the-canonical-lift-k-ak-of-a-uniformizer-k. -/
theorem canonicalLift_X_sub_C (c : A) :
    HenselianLocalRing.canonicalLift (O := A) (X - C c) (monic_X_sub_C c)
      (IsLocalRing.residue A c) (by simp) (by simp) = c := by
  have h := isRoot_canonicalLift (O := A) (X - C c) (monic_X_sub_C c) (IsLocalRing.residue A c)
    (by simp) (by simp)
  simpa [sub_eq_zero] using h

end CanonicalLift

/-- A valuation nonnegative on `B` vanishes on units. -/
theorem val_unit_eq_zero {B : Type*} [CommRing B] (w : AddValuation B (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (u : Bˣ) : w u = 0 := by
  refine le_antisymm ?_ (hw _)
  calc w u ≤ w u + w ↑u⁻¹ := le_add_of_nonneg_right (hw _)
    _ = 0 := by rw [← AddValuation.map_mul, Units.mul_inv, AddValuation.map_one]

section Radius

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [IsIntegrallyClosed A]
  [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsPrincipalIdealRing B]

end Radius

/-- `ϕⁿ(π̃_n) = πε = [ε] - 1`: `π̃_n` is `ϕ⁻ⁿ(πε)`, not `ϕⁿ(πε)`.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
theorem frobenius_iterate_piTilde (ε : F) (n : ℕ) :
    (frobeniusEquiv p F)^[n] (piTilde p ε n) = teichmuller p ε - 1 :=
  Function.LeftInverse.iterate (frobeniusEquiv p F).toEquiv.right_inv n _

/-- `π̃_0 = πε = [ε] - 1`.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
theorem piTilde_zero (ε : F) : piTilde p ε 0 = teichmuller p ε - 1 := rfl

section Tower

variable {O A : Type*} [CommRing O] [CommRing A] [HenselianLocalRing A] [Algebra O A]

/-- `ϕⁿ(π̃_{K,n}) = π̃_K`.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
theorem frobenius_iterate_canonicalLiftTower (ι : A →+* WittVector p F) (P : O[X])
    (hP : P.Monic) (πK : IsLocalRing.ResidueField A)
    (h₀ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).IsRoot πK)
    (h₁ : ((P.map (algebraMap O A)).map (IsLocalRing.residue A)).derivative.eval πK ≠ 0)
    (n : ℕ) : (frobeniusEquiv p F)^[n] (canonicalLiftTower p ι P hP πK h₀ h₁ n) =
      ι (HenselianLocalRing.canonicalLift P hP πK h₀ h₁) :=
  Function.LeftInverse.iterate (frobeniusEquiv p F).toEquiv.right_inv n _

/-- For `P_K = X - c`, `π̃_{K,n} = ϕ⁻ⁿ(c)`.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
theorem canonicalLiftTower_X_sub_C (ι : A →+* WittVector p F) (c : A) (n : ℕ) :
    canonicalLiftTower p ι (O := A) (X - C c) (monic_X_sub_C c) (IsLocalRing.residue A c)
      (by simp) (by simp) n = (frobeniusEquiv p F).symm^[n] (ι c) := by
  rw [canonicalLiftTower, canonicalLift_X_sub_C]

end Tower

/-- `K_1 = ℚ(ε^{(1)}) = ℚ` for `p = 2`: the only primitive square root of unity is `-1`.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
theorem cyclotomicLayer_two_one : IntermediateField.cyclotomicLayer 2 ℚ ℂ 1 = ⊥ := by
  refine IntermediateField.adjoin_eq_bot_iff.mpr fun ζ hζ => ?_
  rw [Set.mem_ofPred_eq, pow_one] at hζ
  rw [SetLike.mem_coe, hζ.eq_neg_one_of_two_right]
  exact neg_mem (one_mem _)

omit [Fact p.Prime] in
/-- `K_n` at `n = 0` is `K`: the only primitive first root of unity is `1`.
Catalogue: nt-con-n-n-k-n-n-k-and-kn-k-n. -/
theorem cyclotomicLayer_zero (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar] :
    IntermediateField.cyclotomicLayer p K Kbar 0 = ⊥ := by
  refine IntermediateField.adjoin_eq_bot_iff.mpr fun ζ hζ => ?_
  rw [Set.mem_ofPred_eq, pow_zero, IsPrimitiveRoot.one_right_iff] at hζ
  rw [SetLike.mem_coe, hζ]
  exact one_mem _

section RadiusNonneg

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [IsIntegrallyClosed A]
  [IsDedekindDomain B] [Module.IsTorsionFree A B] [IsPrincipalIdealRing B]

/-- Bridge: over a valuation nonnegative on `B`, `r_K` is read off any generator `g` of the
different, `1` when `v(g) = 0` and `(2 v(g))⁻¹` otherwise; so it does not depend on the generator
(two generators differ by a unit, of valuation `0`).
Catalogue: nt-def-the-radius-rk. -/
theorem overconvergenceRadius_eq_of_span (w : AddValuation B (WithTop ℝ)) (hw : ∀ x, 0 ≤ w x)
    (g : B) (hg : differentIdeal A B = Ideal.span {g}) :
    overconvergenceRadius A B w hw =
      if (w g).untopD 0 = 0 then 1 else (2 * (w g).untopD 0)⁻¹ := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (by
    rw [Ideal.span, Submodule.IsPrincipal.span_singleton_generator, hg] :
    Ideal.span {Submodule.IsPrincipal.generator (differentIdeal A B)} = Ideal.span {g})
  have h : w (Submodule.IsPrincipal.generator (differentIdeal A B)) = w g := by
    rw [← hu, AddValuation.map_mul, val_unit_eq_zero w hw u, add_zero]
  simp only [overconvergenceRadius]
  rw [h]

/-- When the different ideal is `(1)`, `r_K = 1` (not `(2 · 0)⁻¹`), the source's case (1).
The radius takes the nonnegativity of the valuation `w` as an argument.
Catalogue: nt-def-the-radius-rk. -/
theorem overconvergenceRadius_eq_top_of_nonneg (w : AddValuation B (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (hD : differentIdeal A B = ⊤) : overconvergenceRadius A B w hw = 1 := by
  rw [overconvergenceRadius_eq_of_span w hw 1 (by rw [hD, Ideal.span_singleton_one]),
    AddValuation.map_one]
  exact if_pos rfl

/-- When the different ideal is `(δ)` with `w(δ) = d ≠ 0`, `r_K = (2d)⁻¹`.
The radius takes the nonnegativity of the valuation `w` as an argument.
Catalogue: nt-def-the-radius-rk. -/
theorem overconvergenceRadius_eq_span_of_nonneg (w : AddValuation B (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (δ : B) (hD : differentIdeal A B = Ideal.span {δ}) (d : ℝ)
    (hd : w δ = d) (hd0 : d ≠ 0) : overconvergenceRadius A B w hw = (2 * d)⁻¹ := by
  rw [overconvergenceRadius_eq_of_span w hw δ hD, hd, WithTop.untopD_coe, if_neg hd0]

/-- Over a valuation nonnegative on `B`, `r_K > 0`: `v(D) ≥ 0`, so `r_K` is `1` or `(2 v(D))⁻¹`
with `v(D) > 0`.
Catalogue: nt-def-the-radius-rk. -/
theorem overconvergenceRadius_pos (w : AddValuation B (WithTop ℝ)) (hw : ∀ x, 0 ≤ w x) :
    0 < overconvergenceRadius A B w hw := by
  have hd : 0 ≤ (w (Submodule.IsPrincipal.generator (differentIdeal A B))).untopD 0 := by
    have h := hw (Submodule.IsPrincipal.generator (differentIdeal A B))
    generalize w (Submodule.IsPrincipal.generator (differentIdeal A B)) = x at h ⊢
    induction x using WithTop.recTopCoe with
    | top => simp
    | coe r => simpa using h
  simp only [overconvergenceRadius]
  split_ifs with h0
  · exact one_pos
  · exact inv_pos.2 (mul_pos two_pos (lt_of_le_of_ne hd (Ne.symm h0)))

end RadiusNonneg

/-- Test, the source's case (1): for `ℚ` over itself the different is `(1)`, and over every
valuation nonnegative on `ℚ`, `r_K = 1`.
Catalogue: nt-def-the-radius-rk. -/
theorem overconvergenceRadius_rat (w : AddValuation ℚ (WithTop ℝ)) (hw : ∀ x, 0 ≤ w x) :
    overconvergenceRadius ℚ ℚ w hw = 1 :=
  overconvergenceRadius_eq_top_of_nonneg w hw
    ((Ideal.eq_bot_or_top _).resolve_left differentIdeal_ne_bot)

/-- The bridge for `ℚ` over itself: over a valuation nonnegative on `ℚ`, `r_K` is read off any
generator `g` of the different; without the nonnegativity the `3`-adic valuation gave `1` for
`g = 1` and `1/2` for `g = 3`.
Catalogue: nt-def-the-radius-rk. -/
theorem overconvergenceRadius_rat_eq_of_span (w : AddValuation ℚ (WithTop ℝ))
    (hw : ∀ x, 0 ≤ w x) (g : ℚ) (hg : differentIdeal ℚ ℚ = Ideal.span {g}) :
    overconvergenceRadius ℚ ℚ w hw =
      if (w g).untopD 0 = 0 then 1 else (2 * (w g).untopD 0)⁻¹ :=
  overconvergenceRadius_eq_of_span w hw g hg

/-- The separating object exists: the different of `ℚ` over itself is `(3)`, and the `3`-adic
valuation gives its generator `3` the value `1`.
Catalogue: nt-def-the-radius-rk. -/
theorem exists_val_differentIdeal_rat_generator_eq_one :
    ∃ (w : AddValuation ℚ (WithTop ℝ)) (g : ℚ),
      differentIdeal ℚ ℚ = Ideal.span {g} ∧ w g = ((1 : ℝ) : WithTop ℝ) := by
  refine ⟨((Padic.addValuation (p := 3)).comap (algebraMap ℚ ℚ_[3])).map
      (Int.castAddHom ℝ).withTopMap rfl
      (WithTop.monotone_map_iff.2 fun a b hab => Int.cast_le.2 hab), 3, ?_, ?_⟩
  · rw [(Ideal.eq_bot_or_top (differentIdeal ℚ ℚ)).resolve_left differentIdeal_ne_bot, eq_comm,
      Ideal.span_singleton_eq_top]
    exact isUnit_of_invertible 3
  · show WithTop.map (Int.castAddHom ℝ) (Padic.addValuation (algebraMap ℚ ℚ_[3] 3)) = _
    rw [map_ofNat, Padic.addValuation.apply (by norm_num)]
    have h : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
    rw [h, Padic.valuation_p, WithTop.map_coe]
    simp

/-- A separating example: a valuation that gives a generator of the different of `ℚ` over itself a
nonzero value (such as the `3`-adic one at `3`) is not nonnegative on `ℚ`, so it is not an
argument of `overconvergenceRadius`; without the nonnegativity it would give the choice-dependent values
`1` (generator `1`) and `1/2` (generator `3`).
Catalogue: nt-def-the-radius-rk. -/
theorem not_nonneg_of_differentIdeal_rat_eq_span (w : AddValuation ℚ (WithTop ℝ)) (g : ℚ)
    (hg : differentIdeal ℚ ℚ = Ideal.span {g}) (hwg : w g ≠ 0) : ¬ ∀ x, 0 ≤ w x := by
  intro hw
  rw [(Ideal.eq_bot_or_top (differentIdeal ℚ ℚ)).resolve_left differentIdeal_ne_bot, eq_comm,
    Ideal.span_singleton_eq_top] at hg
  obtain ⟨u, rfl⟩ := hg
  exact hwg (val_unit_eq_zero w hw u)

end

end OverconvergentRingSanity
