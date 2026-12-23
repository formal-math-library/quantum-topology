/-
The identities between braid automorphisms at a transcendental parameter.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.BraidSimpleRoot
import Canon.Lemmas.QuantumGroup.SemilinearExt

/-!
# Exact values of the braid automorphisms at a transcendental parameter

A ring homomorphism `σ` from `ℚ(q)` to a field `k` sends `q` to a parameter `p` of `k` which is
transcendental over `ℚ`, and `U_q(𝔤)` over `ℚ(q)` maps `σ`-semilinearly to `U_p(𝔤)` over `k`,
generators to generators (`Uq.exists_ringHom_of_map_X`).  The map commutes with the braid
automorphisms, so the identities `T_b E_l = E_m` and `T_b F_l = F_m` hold over `k`
(`Uq.braidWord_E_F_eq_of_map_X`).
-/

namespace QuantumGroup

namespace Uq

open Finsupp

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {p : kˣ}
  {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = p)

include hσ

/-- The image of `q` under a homomorphism out of `ℚ(q)` is not a root of unity. -/
theorem pow_ne_one_of_map_X (n : ℕ) (hn : n ≠ 0) : p ^ n ≠ 1 := by
  intro h
  refine IntegrableModule.mk0_X_pow_ne_one n hn (Units.ext (σ.injective ?_))
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hσ, Units.val_one, map_one,
    ← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- The image of a power of `q` as a unit. -/
theorem units_map_pow_of_map_X (d : ℕ) :
    Units.map (σ : RatFunc ℚ →* k)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) = p ^ d := by
  ext
  simp [hσ]

/-- The image of an integral power of `q`. -/
theorem map_val_zpow_of_map_X (m : ℤ) :
    σ ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((p ^ m : kˣ) : k) := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, hσ]

/-- The quantum group over `ℚ(q)` maps semilinearly to the quantum group at the image of `q`,
generators to generators. -/
theorem exists_ringHom_of_map_X :
    ∃ φ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) →+* Uq k p (RootDatum.rootLattice C),
      (∀ c x, φ (c • x) = σ c • φ x) ∧
      (∀ i, φ (E _ _ _ i) = E k p _ i) ∧ (∀ i, φ (F _ _ _ i) = F k p _ i) ∧
      (∀ μ, φ (K _ _ _ μ) = K k p _ μ) := by
  set q₀ : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero with hq₀
  letI : Algebra (RatFunc ℚ) (Uq k p (RootDatum.rootLattice C)) :=
    RingHom.toAlgebra' ((algebraMap k (Uq k p (RootDatum.rootLattice C))).comp σ)
      fun c x => Algebra.commutes (σ c) x
  have hsmul : ∀ (c : RatFunc ℚ) (x : Uq k p (RootDatum.rootLattice C)), c • x = σ c • x :=
    fun c x => (Algebra.smul_def (σ c) x).symm
  have hser : ∀ (i : I) (N : ℕ) (x y : Uq k p (RootDatum.rootLattice C)),
      qSerre (RatFunc ℚ) (q₀ ^ C.d i) N x y = qSerre k (p ^ C.d i) N x y := by
    intro i N x y
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsmul, map_mul, map_pow, map_neg, map_one, map_qBinomial,
      units_map_pow_of_map_X hσ]
  refine ⟨(lift (k := RatFunc ℚ) (q := q₀) (R := RootDatum.rootLattice C)
      (E k p (RootDatum.rootLattice C)) (F k p (RootDatum.rootLattice C))
      (K k p (RootDatum.rootLattice C)) K_zero (fun μ ν => K_mul_K μ ν)
      (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_) (fun i j h => E_mul_F_comm h)
      (fun i j h => ?_) (fun i j h => ?_)).toRingHom, fun c x => ?_,
    fun i => lift_E _ _ _ _ _ _ _ _ _ _ _ i,
    fun i => lift_F _ _ _ _ _ _ _ _ _ _ _ i, fun μ => lift_K _ _ _ _ _ _ _ _ _ _ _ μ⟩
  · rw [hsmul, map_val_zpow_of_map_X hσ]
    exact K_mul_E μ i
  · rw [hsmul, map_val_zpow_of_map_X hσ]
    exact K_mul_F μ i
  · rw [hsmul, map_inv₀, map_sub, Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast, ← zpow_neg, map_val_zpow_of_map_X hσ, map_val_zpow_of_map_X hσ,
      zpow_natCast, zpow_neg, zpow_natCast]
    exact E_mul_F_sub i
  · rw [hser]
    exact qSerre_E h
  · rw [hser]
    exact qSerre_F h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, hsmul]

/-- A semilinear map that sends generators to generators sends the divided powers to the divided
powers. -/
theorem map_dividedPower_of_map_X
    {φ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) →+* Uq k p (RootDatum.rootLattice C)}
    (hsmul : ∀ c x, φ (c • x) = σ c • φ x) (d n : ℕ)
    (x : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) :
    φ (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) x n) =
      dividedPowerB (p ^ d) (φ x) n := by
  rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, hsmul, map_pow, map_inv₀,
    map_qFactorial, units_map_pow_of_map_X hσ]

variable [Fintype I] [DecidableEq I]

/-- A semilinear map that sends generators to generators commutes with the braid automorphism
of a word. -/
theorem map_braidWord_of_map_X (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ n ≠ 1)
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1)
    {φ : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) →+* Uq k p (RootDatum.rootLattice C)}
    (hsmul : ∀ c x, φ (c • x) = σ c • φ x) (hE : ∀ i, φ (E _ _ _ i) = E k p _ i)
    (hF : ∀ i, φ (F _ _ _ i) = F k p _ i) (hK : ∀ μ, φ (K _ _ _ μ) = K k p _ μ) (w : List I)
    (x : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C)) :
    φ (braidWord (RatFunc ℚ) _ hC hq w x) = braidWord k p hC hp w (φ x) := by
  have hstep : ∀ i x, φ (braid (RatFunc ℚ) _ hC hq i x) = braid k p hC hp i (φ x) := by
    intro i x
    refine RingHom.congr_fun (ringHom_ext_of_semilinear σ
      (f := φ.comp (braid (RatFunc ℚ) _ hC hq i : _ →+* _))
      (g := ((braid k p hC hp i : _ →+* _)).comp φ)
      (fun c y => ?_) (fun c y => ?_) (fun j => ?_) (fun j => ?_) fun μ => ?_) x
    · change φ (braid (RatFunc ℚ) _ hC hq i (c • y)) = σ c • φ (braid (RatFunc ℚ) _ hC hq i y)
      rw [map_smul, hsmul]
    · change braid k p hC hp i (φ (c • y)) = σ c • braid k p hC hp i (φ y)
      rw [hsmul, map_smul]
    · change φ (braid (RatFunc ℚ) _ hC hq i (E _ _ _ j)) = braid k p hC hp i (φ (E _ _ _ j))
      rw [hE, braid_E, braid_E]
      by_cases hji : j = i
      · subst hji
        simp [braidE, hF, hK]
      · rw [braidE_eq_sum hq hji, braidE_eq_sum hp hji, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hsmul, map_mul, map_dividedPower_of_map_X hσ hsmul, hE, map_pow, map_neg,
          map_one]
        rw [← zpow_natCast _ (C.d i), ← zpow_mul, map_val_zpow_of_map_X hσ, zpow_mul]
        simp only [zpow_natCast]
    · change φ (braid (RatFunc ℚ) _ hC hq i (F _ _ _ j)) = braid k p hC hp i (φ (F _ _ _ j))
      rw [hF, braid_F, braid_F]
      by_cases hji : j = i
      · subst hji
        simp [braidF, hE, hK]
      · rw [braidF_eq_sum hq hji, braidF_eq_sum hp hji, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [hsmul, map_mul, map_dividedPower_of_map_X hσ hsmul, hF, map_pow, map_neg,
          map_one]
        rw [← zpow_natCast _ (C.d i), ← zpow_mul, map_val_zpow_of_map_X hσ, zpow_mul]
        simp only [zpow_natCast]
    · change φ (braid (RatFunc ℚ) _ hC hq i (K _ _ _ μ)) = braid k p hC hp i (φ (K _ _ _ μ))
      rw [hK, braid_K, hK, braid_K]
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [braidWord_cons, braidWord_cons, hstep, ih]

/-- If `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, then `T_b E_l = E_m` and
`T_b F_l = F_m` at every parameter that is the image of `q` under a homomorphism out of
`ℚ(q)`. -/
theorem braidWord_E_F_eq_of_map_X (hC : C.IsFiniteType) (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1)
    {b : List I} {l m : I} (hb : C.IsReducedWord (b ++ [l]))
    (h : C.wordProd b (single l 1) = single m 1) :
    braidWord k p hC hp b (E k p (RootDatum.rootLattice C) l) =
        E k p (RootDatum.rootLattice C) m ∧
      braidWord k p hC hp b (F k p (RootDatum.rootLattice C) l) =
        F k p (RootDatum.rootLattice C) m := by
  have hq := IntegrableModule.mk0_X_pow_ne_one
  obtain ⟨φ, hsmul, hE, hF, hK⟩ := exists_ringHom_of_map_X (C := C) hσ
  rw [← hE l, ← hF l, ← map_braidWord_of_map_X hσ hC hq hp hsmul hE hF hK,
    ← map_braidWord_of_map_X hσ hC hq hp hsmul hE hF hK, braidWord_E_eq_of_wordProd hC hq hb h,
    braidWord_F_eq_of_wordProd hC hq hb h]
  exact ⟨hE m, hF m⟩

end Uq

end QuantumGroup
