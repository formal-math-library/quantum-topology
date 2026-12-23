import Canon.NumberTheory.LocalField.LubinTate.Perfectoid
import Canon.AlgebraicGeometry.Perfectoid.LubinTateTower

noncomputable section

open scoped NNReal

namespace LubinTatePerfectoidSanity

section Additive

variable {B : Type*} [CommRing B]

/-- `(cX)(f) = c f` for a substitutable `f`. -/
lemma smul_X_subst (c : B) {σ : Type} {f : MvPowerSeries σ B} (hf : PowerSeries.HasSubst f) :
    (c • PowerSeries.X : PowerSeries B).subst f = c • f := by
  rw [PowerSeries.subst_smul hf, PowerSeries.subst_X hf]

/-- `cX` has no constant term. -/
lemma constantCoeff_smul_X (c : B) : (c • PowerSeries.X : PowerSeries B).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_X, smul_zero]

/-- `cX` is an endomorphism of `𝔾_a`. -/
lemma smul_X_map_add (c : B) : (c • PowerSeries.X : PowerSeries B).subst
    (FormalGroup.𝔾ₐ (R := B)).toPowerSeries = (FormalGroup.𝔾ₐ (R := B)).toPowerSeries.subst
      fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) := by
  have hs : MvPowerSeries.HasSubst
      fun i : Fin 2 ↦ c • (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X c i
  have hf : (fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) = fun i ↦ c • MvPowerSeries.X i :=
    funext fun i ↦ smul_X_subst c (PowerSeries.HasSubst.X i)
  rw [hf, smul_X_subst c (PowerSeries.HasSubst.of_constantCoeff_zero
      FormalGroup.𝔾ₐ.zero_constantCoeff), FormalGroup.𝔾ₐ_toPowerSeries,
    MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
    _root_.smul_add]

variable (A : Type*) [CommRing A] [Algebra A B]

/-- The additive formal `A`-module `𝔾_a(X, Y) = X + Y`, `[a](X) = aX`, over `B`. -/
noncomputable def sanityAdditive : FormalAModule A B where
  law := { toFormalGroup := FormalGroup.𝔾ₐ }
  smul a := algebraMap A B a • PowerSeries.X
  constantCoeff_smul a := constantCoeff_smul_X _
  smul_map_add a := smul_X_map_add _
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![algebraMap A B a • (PowerSeries.X : PowerSeries B),
        algebraMap A B b • PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
        fin_cases i
        exacts [PowerSeries.HasSubst.smul_X' _, PowerSeries.HasSubst.smul_X' _]
    show _ = (FormalGroup.𝔾ₐ (R := B)).toPowerSeries.subst _
    rw [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs, map_add, add_smul]
    rfl
  smul_mul a b := by
    rw [smul_X_subst _ (PowerSeries.HasSubst.smul_X' _), map_mul, mul_smul]
  smul_one := by rw [map_one, one_smul]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

lemma sanityAdditive_smul (a : A) : (sanityAdditive A (B := B)).smul a =
    PowerSeries.C (algebraMap A B a) * PowerSeries.X :=
  PowerSeries.smul_eq_C_mul _ _

end Additive

section MultiplicativeInt

/-- `1 + X`, a unit of `ℤ⟦X⟧`. -/
noncomputable def onePlusX : (PowerSeries ℤ)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k
  val_inv := by
    ext n
    rw [mul_comm, mul_add, mul_one, map_add]
    rcases n with _ | n
    · simp only [Int.reduceNeg, PowerSeries.coeff_mk, pow_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_X, mul_zero, add_zero, PowerSeries.coeff_one, ↓reduceIte]
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ]
      ring
  inv_val := by
    ext n
    rw [mul_add, mul_one, map_add]
    rcases n with _ | n
    · simp only [Int.reduceNeg, PowerSeries.coeff_mk, pow_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_X, mul_zero, add_zero, PowerSeries.coeff_one, ↓reduceIte]
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ]
      ring

lemma coe_onePlusX : (onePlusX : PowerSeries ℤ) = 1 + PowerSeries.X := rfl

lemma constantCoeff_onePlusX_zpow (a : ℤ) :
    PowerSeries.constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom onePlusX = 1 :=
    Units.ext (by simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, coe_onePlusX,
      MonoidHom.coe_coe, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
      add_zero, Units.val_one])
  rw [show PowerSeries.constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
    ((Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom (onePlusX ^ a) : ℤˣ) : ℤ) from rfl,
    map_zpow, h, one_zpow, Units.val_one]

/-- `((1 + X)^a - 1)(g) = (1 + g)^a - 1`, computed in the units. -/
lemma subst_onePlusX_zpow {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1).subst g =
      (((Units.map (PowerSeries.substAlgHom hg).toMonoidHom onePlusX) ^ a :
        (MvPowerSeries τ ℤ)ˣ) : MvPowerSeries τ ℤ) - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, ← map_zpow]
  rfl

lemma coe_map_onePlusX {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g) :
    ((Units.map (PowerSeries.substAlgHom hg).toMonoidHom onePlusX : (MvPowerSeries τ ℤ)ˣ) :
      MvPowerSeries τ ℤ) = 1 + g := by
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

lemma constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.constantCoeff (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) = 0 := by
  rw [map_sub, constantCoeff_onePlusX_zpow, map_one, sub_self]

lemma hasSubst_onePlusX_zpow (a : ℤ) :
    PowerSeries.HasSubst (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

/-- `𝔾̂_m(f, g) = f + g + f g`. -/
lemma subst_𝔾ₘ_int {τ : Type} (f : Fin 2 → MvPowerSeries τ ℤ) (hf : MvPowerSeries.HasSubst f) :
    (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst f = f 0 + f 1 + f 0 * f 1 := by
  rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hf, MvPowerSeries.subst_add hf,
    MvPowerSeries.subst_mul hf, MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]

lemma coeff_one_mul_onePlusX (P : PowerSeries ℤ) :
    PowerSeries.coeff 1 (P * (1 + PowerSeries.X)) = PowerSeries.coeff 1 P +
      PowerSeries.constantCoeff P := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = a := by
  induction a using Int.induction_on with
  | zero => simp only [zpow_ofNat, pow_zero, Units.val_one, PowerSeries.coeff_one, one_ne_zero,
      ↓reduceIte]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, coe_onePlusX, coeff_one_mul_onePlusX, ih,
      constantCoeff_onePlusX_zpow]
  | pred n ih =>
    have h := coeff_one_mul_onePlusX ((onePlusX ^ (-(n : ℤ) - 1) : (PowerSeries ℤ)ˣ) :
      PowerSeries ℤ)
    rw [← coe_onePlusX, ← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih,
      constantCoeff_onePlusX_zpow] at h
    linarith

/-- The formal `ℤ`-module `𝔾̂_m(X, Y) = X + Y + XY` over `ℤ`, `[a](X) = (1 + X)^a - 1`
(a polynomial for `a ≥ 0`, `[-1](X) = ∑_{n ≥ 1} (-X)^n`). -/
noncomputable def multiplicativeInt : FormalAModule ℤ ℤ where
  law := { toFormalGroup := FormalGroup.𝔾ₘ }
  smul a := ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hF : PowerSeries.HasSubst (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero (FormalGroup.𝔾ₘ (R := ℤ)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    show _ = (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_𝔾ₘ_int _ hs, subst_onePlusX_zpow hF, subst_onePlusX_zpow (.X 0),
      subst_onePlusX_zpow (.X 1)]
    have hV : Units.map (PowerSeries.substAlgHom hF).toMonoidHom onePlusX =
        Units.map (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := ℤ) (0 : Fin 2))).toMonoidHom
          onePlusX *
        Units.map (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := ℤ) (1 : Fin 2))).toMonoidHom
          onePlusX := by
      ext1
      rw [Units.val_mul, coe_map_onePlusX, coe_map_onePlusX, coe_map_onePlusX,
        FormalGroup.𝔾ₘ_toPowerSeries]
      ring
    rw [hV, mul_zpow, Units.val_mul]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst
        ![((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1,
          ((onePlusX ^ b : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_𝔾ₘ_int _ hs, zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    rw [subst_onePlusX_zpow (hasSubst_onePlusX_zpow b)]
    have hW : Units.map (PowerSeries.substAlgHom (hasSubst_onePlusX_zpow b)).toMonoidHom
        onePlusX = onePlusX ^ b := by
      ext1
      rw [coe_map_onePlusX, add_sub_cancel]
    rw [hW, ← zpow_mul, mul_comm]
  smul_one := by rw [zpow_one, coe_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      Algebra.algebraMap_self_apply]

/-- `[n](X) = (1 + X)^n - 1` is a polynomial for `n ∈ ℕ`. -/
lemma multiplicativeInt_smul_natCast (n : ℕ) : multiplicativeInt.smul (n : ℤ) =
    (((1 + Polynomial.X) ^ n - 1 : Polynomial ℤ) : PowerSeries ℤ) := by
  show ((onePlusX ^ (n : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1 = _
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_onePlusX]
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X]
end MultiplicativeInt

end LubinTatePerfectoidSanity

namespace FormalAModule

open LubinTatePerfectoidSanity

section Logarithm

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (K : Type*) [Field K] [Algebra A K]

/-- Characterisation (normalisation): for every formal `A`-module and every `ϖ`, `log_G(X) ≡ X`
modulo degree `2`, i.e. `ℓ₀ = 0` and `ℓ₁ = 1`. Catches a logarithm without the normalisation of a
strict isomorphism `G_E ≅ 𝔾_{a,E}` (`ℓ₀ ≠ 0`, or `ℓ₁ = ϖ` as for `[ϖ]_G` itself). -/
theorem logarithm_coeff_zero_one (ϖ : A) :
    PowerSeries.coeff 0 (M.logarithm K ϖ) = 0 ∧ PowerSeries.coeff 1 (M.logarithm K ϖ) = 1 := by
  rw [logarithm, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact ⟨logarithmCoeff.eq_1 M K ϖ, logarithmCoeff.eq_2 M K ϖ⟩

/-- `𝔾̂_m` over `ℤ` (`[ϖ](X) = (1 + X)^ϖ - 1`, Lubin–Tate for `ℚ₂` at `ϖ = 2`) has
logarithm `log(1 + X) = X - X²/2 + X³/3 - ⋯` over `ℚ`: `ℓ₂ = -1/2`, computed from `ϖ = 2` and from
`ϖ = 3` alike. Catches a sign flip `ϖⁿ - ϖ` in the denominator (which gives `ℓ₂ = +1/2`) and a logarithm
that ignores `[ϖ]_G` (built from `[1]_G = X`, so `log_G = X`). -/
theorem logarithm_multiplicative_coeff_two :
    PowerSeries.coeff 2 (multiplicativeInt.logarithm ℚ 2) = -1 / 2 ∧
      PowerSeries.coeff 2 (multiplicativeInt.logarithm ℚ 3) = -1 / 2 := by
  have key (m : ℕ) : PowerSeries.coeff 2 (multiplicativeInt.logarithm ℚ (m : ℤ)) =
      (m.choose 2 : ℚ) / (m - m ^ 2) := by
    have h : logarithmCoeff multiplicativeInt ℚ (m : ℤ) 2 =
        (∑ k : Fin 2, logarithmCoeff multiplicativeInt ℚ (m : ℤ) k *
          algebraMap ℤ ℚ (PowerSeries.coeff 2 (multiplicativeInt.smul (m : ℤ) ^ (k : ℕ)))) /
          (algebraMap ℤ ℚ (m : ℤ) - algebraMap ℤ ℚ (m : ℤ) ^ 2) :=
      logarithmCoeff.eq_3 _ _ _ 0
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_one, logarithmCoeff.eq_1,
      logarithmCoeff.eq_2, multiplicativeInt_smul_natCast, Polynomial.coeff_coe,
      Polynomial.coeff_sub, Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one] at h
    rw [logarithm, PowerSeries.coeff_mk, h]
    simp only [algebraMap_int_eq, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_X, pow_zero, PowerSeries.coeff_one, OfNat.ofNat_ne_zero,
      ↓reduceIte, eq_intCast, Int.cast_zero, mul_zero, sub_zero, map_natCast, one_mul, zero_add]
  refine ⟨?_, ?_⟩
  · have h := key 2
    push_cast at h
    rw [h]
    norm_num
  · have h := key 3
    push_cast at h
    rw [h, show Nat.choose 3 2 = 3 from by decide]
    norm_num

/-- Degenerate case (`𝔾ₐ`, `[a](X) = aX`): the additive formal `A`-module is already `𝔾ₐ`, so its
logarithm is `X`, for every `ϖ` (no condition on `ϖ`). Catches a logarithm defined by the
source's coordinate formula `∑ X^{qⁿ}/πⁿ` instead of from `[ϖ]_G`, and a recursion that does not
solve `ℓ([ϖ]_G(X)) = ϖ ℓ(X)`. -/
theorem logarithm_additive (ϖ : A) :
    (sanityAdditive A (B := A)).logarithm K ϖ = PowerSeries.X := by
  ext n
  rw [logarithm, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  match n with
  | 0 => rw [logarithmCoeff.eq_1, if_neg zero_ne_one]
  | 1 => rw [logarithmCoeff.eq_2, if_pos rfl]
  | n + 2 =>
    rw [logarithmCoeff.eq_3, if_neg (show n + 2 ≠ 1 by omega), Finset.sum_eq_zero, zero_div]
    intro k _
    rw [sanityAdditive_smul, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow,
      if_neg (by have := k.isLt; omega), map_zero, mul_zero]

variable (L : Type*) [Field L] [Valued L ℝ≥0] [Algebra K L]

/-- Degenerate case (`𝔾ₐ`): on points the logarithm of the additive formal module is the identity,
`log_G(x) = x`. Catches an index shift pairing `ℓ_{n+1}` with `xⁿ`. -/
theorem logMap_additive (ϖ : A) (x : (sanityAdditive A (B := A)).law.toFormalGroup.Points L) :
    (sanityAdditive A (B := A)).logMap K L ϖ x = (x.val : L) := by
  rw [logMap, logarithm_additive, tsum_eq_single 1]
  · rw [PowerSeries.coeff_X, if_pos rfl, map_one, one_mul, pow_one]
  · intro n hn
    rw [PowerSeries.coeff_X, if_neg hn, map_zero, zero_mul]

/-- Degenerate case: `log_G(0) = 0` for every formal module, the origin of the disc going to `0`.
Catches an index shift pairing `ℓ_{n+1}` with `xⁿ`, which gives the value `ℓ₁ = 1`. -/
theorem logMap_zero (ϖ : A) : M.logMap K L ϖ 0 = 0 := by
  have h (n : ℕ) : algebraMap K L (PowerSeries.coeff n (M.logarithm K ϖ)) *
      ((0 : M.law.toFormalGroup.Points L).val : L) ^ n = 0 := by
    rcases n with _ | n
    · rw [(logarithm_coeff_zero_one M K ϖ).1, map_zero, zero_mul]
    · rw [show ((0 : M.law.toFormalGroup.Points L).val : L) = 0 from rfl,
        zero_pow n.succ_ne_zero, mul_zero]
  simp only [logMap, h, tsum_zero]

end Logarithm

section UniversalCover

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (L : Type*) [Field L] [Valued L ℝ≥0]
  [Algebra A (Valued.integer L)]

/-- `[a](x) = a x` for the additive formal module. -/
lemma additive_evalSMul (a : A) (x : Valued.integer L) :
    (sanityAdditive A (B := A)).evalSMul L a x = algebraMap A (Valued.integer L) a * x := by
  have h : (sanityAdditive A (B := A)).smul a =
      ((Polynomial.C a * Polynomial.X : Polynomial A) : PowerSeries A) := by
    rw [sanityAdditive_smul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rfl
  rw [evalSMul, h, ← Polynomial.polynomial_map_coe, PowerSeries.eval₂_coe, Polynomial.eval₂_map,
    RingHom.id_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]

/-- A point of `G(L) = 𝓂[L]` is topologically nilpotent in `𝒪[L]`. -/
lemma isTopologicallyNilpotent_of_mem_maximalIdeal {y : Valued.integer L}
    (hy : y ∈ Valued.maximalIdeal L) : IsTopologicallyNilpotent y := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hy
  have hp := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hy
  show Filter.Tendsto (fun n ↦ y ^ n) Filter.atTop (nhds 0)
  rw [tendsto_subtype_rng, ZeroMemClass.coe_zero,
    (Valued.hasBasis_nhds_zero L ℝ≥0).tendsto_right_iff]
  intro γ _
  have hγ : 0 < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 :=
    pos_iff_ne_zero.2 ((map_ne_zero _).2 γ.ne_zero)
  filter_upwards [hp.eventually (gt_mem_nhds hγ)] with n hn
  rw [Valuation.restrict_lt_iff_lt_embedding, SubmonoidClass.coe_pow, map_pow]
  exact hn

/-- Characterisation (the `L`-points `G̃(L)`, at `R = 𝒪[L]`): a sequence of points of
`G(L) = 𝓂[L]` lies in `G̃(𝒪[L])` iff `[ϖ]_G(x_{n+1}) = xₙ` for `evalSMul`, the `L`-points
version; and every point of `G̃(𝒪[L])` has its terms in `𝓂[L]`, so comes from such a sequence.
Catches the limit along the wrong direction and a topological condition that admits units
of `𝒪[L]`. -/
theorem mem_universalCover_integer_iff (ϖ : A) (x : ℕ → M.law.toFormalGroup.Points L) :
    ((fun n ↦ (x n).val) ∈ M.universalCover (Valued.integer L) ϖ ↔
      ∀ n, M.evalSMul L ϖ (x (n + 1)).val = (x n).val) ∧
    ∀ y ∈ M.universalCover (Valued.integer L) ϖ, ∀ n, y n ∈ Valued.maximalIdeal L := by
  refine ⟨⟨fun h ↦ h.2, fun h ↦ ⟨fun n ↦ isTopologicallyNilpotent_of_mem_maximalIdeal L (x n).mem,
    h⟩⟩, fun y hy n ↦ ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  obtain ⟨k, hk⟩ := (hy.1 n).exists_pow_mem_of_mem_nhds
    (((Valued.isOpen_ball L 1).preimage continuous_subtype_val).mem_nhds
      (show Valued.v.restrict ((0 : Valued.integer L) : L) < 1 by
        rw [Valuation.restrict_lt_one_iff, ZeroMemClass.coe_zero, map_zero]
        exact zero_lt_one))
  have hk : Valued.v ((y n : L) ^ k) < 1 := (Valuation.restrict_lt_one_iff _).1 hk
  refine lt_of_le_of_ne (y n).2 fun h ↦ ?_
  rw [map_pow, h, one_pow] at hk
  exact lt_irrefl _ hk

/-- Characterisation (`π` is invertible on `G̃`): dropping the first term of a point of `G̃(R)`
gives a point of `G̃(R)`, `(xₙ) ↦ (x_{n+1}) = π⁻¹ x`, for every topological `A`-algebra `R`.
Catches `G̃` replaced by the Tate module `T_π G` (`x₀ = 0` is not inherited by the shift,
`x₁` need not vanish). -/
theorem universalCover_shift (R : Type*) [CommRing R] [UniformSpace R] [Algebra A R] (ϖ : A)
    {x : ℕ → R} (hx : x ∈ M.universalCover R ϖ) : (fun n ↦ x (n + 1)) ∈ M.universalCover R ϖ :=
  ⟨fun n ↦ hx.1 (n + 1), fun n ↦ hx.2 (n + 1)⟩

/-- Characterisation: `T_π G ⊆ G̃(L)`, the torsion sequences are the points of `G̃(𝒪[L])` with
`x₀ = 0`. Catches the limit taken along the wrong direction, `x_{n+1} = [ϖ](xₙ)`. -/
theorem piTateModule_subset_universalCover (ϖ : A) {t : ℕ → M.law.toFormalGroup.Points L}
    (ht : t ∈ M.piTateModule L ϖ) :
    (fun n ↦ (t n).val) ∈ M.universalCover (Valued.integer L) ϖ :=
  ⟨fun n ↦ isTopologicallyNilpotent_of_mem_maximalIdeal L (t n).mem, ht.2⟩

/-- Characterisation (`log_{G̃}(x) = πⁿ log_G(xₙ)` for all `n`, whence `= lim πⁿ log_G(xₙ)`), in
the easiest instance `𝔾ₐ`. Catches the logarithm read off the wrong coordinate (`x₁` for
`x₀`) and the limit along the wrong direction. -/
theorem universalCoverLog_additive (K : Type*) [Field K] [Algebra A K] [Algebra K L] (ϖ : A)
    (x : (sanityAdditive A (B := A)).universalCover (Valued.integer L) ϖ) (n : ℕ) :
    (sanityAdditive A (B := A)).universalCoverLog K L ϖ x =
      (algebraMap A (Valued.integer L) ϖ : L) ^ n * ((x.1 n : Valued.integer L) : L) := by
  rw [universalCoverLog, logMap_additive]
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih =>
    have h := additive_evalSMul L ϖ (x.1 (n + 1))
    rw [evalSMul, x.2.2 n] at h
    rw [ih, pow_succ, mul_assoc, h]
    push_cast
    rfl

end UniversalCover

section PerfectoidTower

variable {A : Type*} [CommRing A]

/-- Agreement: for a Lubin–Tate module `M` and `R` complete, Hausdorff and linearly topologised,
`G̃(R)` is the Lubin–Tate tower `LubinTateModule.perfectoidTower` (Scholze–Weinstein §15.1), the
same object restricted to Lubin–Tate modules and such `R`; `universalCover` is the wider form. -/
theorem universalCover_eq_perfectoidTower {ϖ : A} (M : LubinTateModule A ϖ) (R : Type*)
    [CommRing R] [UniformSpace R] [Algebra A R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsLinearTopology R R] [CompleteSpace R] [T2Space R] :
    M.toFormalAModule.universalCover R ϖ = M.perfectoidTower R :=
  rfl

end PerfectoidTower

section Completion

variable {A : Type*} [CommRing A] (M : FormalAModule A A) (K : Type*) [Field K] (L : Type*)
  [Field L] [Valued L ℝ≥0] [Algebra A (Valued.integer L)] [Algebra K L]

/-- Characterisation: every finite level `Eₙ = E(G[πⁿ])` lies in `E_∞`. Catches `E_∞` built from
one finite level (the closure of `E₁`). -/
theorem adjoinPiPowerTorsion_le_lubinTateCompletion (ϖ : A) (n : ℕ) :
    (M.adjoinPiPowerTorsion L K ϖ n).toSubfield ≤ M.lubinTateCompletion K L ϖ := fun _ hz ↦
  Subfield.le_topologicalClosure _ (IntermediateField.adjoin.mono K _ _
    (Set.image_mono (Set.subset_iUnion (fun m ↦ M.piPowerTorsion L ϖ m) n)) hz)

/-- Characterisation: `E_∞` is closed in `L` (complete when `L` is). Catches the uncompleted union
`⋃ₙ Eₙ`, which is not closed (e.g. `ℚ_p(μ_{p^∞})` in `ℂ_p`). -/
theorem isClosed_lubinTateCompletion (ϖ : A) :
    IsClosed (M.lubinTateCompletion K L ϖ : Set L) :=
  Subfield.isClosed_topologicalClosure _

/-- Characterisation: a generator `t` of `T_π G` is a point of `G̃` with coordinates in `E_∞`, the
`O_{E_∞}`-point of `G̃` giving `Spf O_{E_∞} → G̃`. Catches a generator not required to lie in
`T_π G`. -/
theorem IsTateGenerator.mem_universalCover {ϖ : A} {t : ℕ → M.law.toFormalGroup.Points L}
    (ht : M.IsTateGenerator L ϖ t) :
    (fun n ↦ (t n).val) ∈ M.universalCover (Valued.integer L) ϖ ∧
      ∀ n, ((t n).val : L) ∈ M.lubinTateCompletion K L ϖ :=
  ⟨piTateModule_subset_universalCover M L ϖ ht.1, fun n ↦ Subfield.le_topologicalClosure _
    (IntermediateField.subset_adjoin K _ ⟨t n, Set.mem_iUnion.2 ⟨n, ht.1.1 n⟩, rfl⟩)⟩

/-- Non-instance: the zero sequence, which lies in `T_π G` and in `π T_π G`, is not a generator.
Catches a generator condition without `t₁ ≠ 0`. -/
theorem not_isTateGenerator_zero (ϖ : A) : ¬ M.IsTateGenerator L ϖ (fun _ ↦ 0) :=
  fun h ↦ h.2 rfl

end Completion

end FormalAModule
