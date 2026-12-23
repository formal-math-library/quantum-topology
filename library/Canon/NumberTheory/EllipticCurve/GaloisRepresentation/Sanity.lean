import Canon.NumberTheory.EllipticCurve.GaloisRepresentation

open Polynomial Complex MeasureTheory
open scoped TensorProduct

noncomputable section

namespace WeierstrassCurve

/-- The discriminant of `E_{A,B}` is `16(AB(A + B))²`.
Catalogue: nt-con-the-curve-e-a-b. -/
theorem freyCurveAB_Δ {R : Type*} [CommRing R] (A B : R) :
    (freyCurveAB A B).Δ = 16 * (A * B * (A + B)) ^ 2 := by
  simp only [freyCurveAB, freyCurve, Δ, b₂, b₄, b₆, b₈]
  ring

/-- The points `(0, 0)`, `(A, 0)` and `(-B, 0)` lie on `E_{A,B}` (the roots of `x(x - A)(x + B)`).
Catalogue: nt-con-the-curve-e-a-b. -/
theorem freyCurveAB_equation_two_torsion {R : Type*} [CommRing R] (A B : R) :
    (freyCurveAB A B).toAffine.Equation 0 0 ∧ (freyCurveAB A B).toAffine.Equation A 0 ∧
      (freyCurveAB A B).toAffine.Equation (-B) 0 := by
  simp only [Affine.equation_iff, freyCurveAB, freyCurve]
  refine ⟨by ring, by ring, by ring⟩

/-- Over `ℚ`, `E_{A,B}` is an elliptic curve when `A`, `B`, `A + B` are non-zero, and `E_{1,-1}`
(`C = 0`) is not.
Catalogue: nt-con-the-curve-e-a-b. -/
theorem freyCurveAB_isElliptic_iff_example {A B : ℚ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) :
    (freyCurveAB A B).IsElliptic ∧ ¬ (freyCurveAB (1 : ℚ) (-1)).IsElliptic := by
  rw [isElliptic_iff, isElliptic_iff, freyCurveAB_Δ, freyCurveAB_Δ, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero]
  exact ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hA hB) hC)),
    by norm_num⟩

/-- The crunode `y² = x³ + x²` over `ℝ`. -/
def crunode : WeierstrassCurve ℝ := ⟨0, 1, 0, 0, 0⟩

/-- The acnode `y² = x³ - x²` over `ℝ`. -/
def acnode : WeierstrassCurve ℝ := ⟨0, -1, 0, 0, 0⟩

open Classical in
/-- If `c₄ = 0` the tangent polynomial is constant, has no roots, and `δ` is trivial.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem tangentSlopeCharacter_eq_one_of_c₄_eq_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed L] (W : WeierstrassCurve K) (h : W.c₄ = 0) :
    W.tangentSlopeCharacter L = 1 := by
  have : Fact ((W.tangentSlopePolynomial.map (algebraMap K L)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hP : W.tangentSlopePolynomial = C (-(54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    simp only [tangentSlopePolynomial, h, map_zero, zero_mul, mul_zero, add_zero, map_sub,
      map_mul, zero_sub, neg_sub]
  have hno : ∀ y : L, y ∉ W.tangentSlopePolynomial.rootSet L := by
    rw [hP, rootSet_C]
    exact fun y hy => hy
  refine MonoidHom.ext fun σ => ?_
  simp only [tangentSlopeCharacter, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.one_apply]
  rw [show Gal.galActionHom W.tangentSlopePolynomial L (Gal.restrict W.tangentSlopePolynomial L σ)
    = 1 from Equiv.ext fun x => (hno x x.2).elim, map_one]

/-- Test (split node): for the crunode `y² = x³ + x²` over `ℝ` the slopes `±1` are real, so
`δ : Gal(ℂ/ℝ) → {±1}` is trivial.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem tangentSlopeCharacter_crunode : crunode.tangentSlopeCharacter ℂ = 1 := by
  have : Fact ((crunode.tangentSlopePolynomial.map (algebraMap ℝ ℂ)).Splits) :=
    ⟨IsAlgClosed.splits _⟩
  have hc : crunode.c₄ = 16 := by norm_num [crunode, c₄, b₂, b₄]
  have hN : 54 * crunode.b₆ - 3 * crunode.b₂ * crunode.b₄ + crunode.a₂ * crunode.c₄ = 16 := by
    rw [hc]; norm_num [crunode, b₆, b₂, b₄]
  have hroot (x : ℂ) : aeval x crunode.tangentSlopePolynomial = 16 * (x ^ 2 - 1) := by
    rw [tangentSlopePolynomial, hN, hc, show crunode.a₁ = 0 from rfl]
    simp only [zero_mul, map_zero, add_zero, aeval_sub, map_mul, aeval_C, coe_algebraMap,
      ofReal_ofNat, map_pow, aeval_X]
    ring
  refine MonoidHom.ext fun σ => ?_
  simp only [tangentSlopeCharacter, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.one_apply]
  have hfix : Gal.galActionHom crunode.tangentSlopePolynomial ℂ
      (Gal.restrict crunode.tangentSlopePolynomial ℂ σ) = 1 := by
    refine Equiv.ext fun x => Subtype.ext ?_
    rw [Gal.galActionHom_restrict, Equiv.Perm.one_apply]
    have h0 := (mem_rootSet'.1 x.2).2
    rw [hroot] at h0
    have h1 : ((x : ℂ) - 1) * ((x : ℂ) + 1) = 0 := by linear_combination h0 / 16
    rcases mul_eq_zero.1 h1 with h | h
    · rw [sub_eq_zero.1 h, map_one]
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, map_one]
  rw [hfix, map_one]

/-- Test (non-split node): for the acnode `y² = x³ - x²` over `ℝ` the slopes `±i` are swapped by
complex conjugation, so `δ(conj) = -1`.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem tangentSlopeCharacter_acnode_conj : acnode.tangentSlopeCharacter ℂ conjAe = -1 := by
  have : Fact ((acnode.tangentSlopePolynomial.map (algebraMap ℝ ℂ)).Splits) :=
    ⟨IsAlgClosed.splits _⟩
  have hc : acnode.c₄ = 16 := by norm_num [acnode, c₄, b₂, b₄]
  have hN : 54 * acnode.b₆ - 3 * acnode.b₂ * acnode.b₄ + acnode.a₂ * acnode.c₄ = -16 := by
    rw [hc]; norm_num [acnode, b₆, b₂, b₄]
  have hroot (x : ℂ) : aeval x acnode.tangentSlopePolynomial = 16 * (x ^ 2 + 1) := by
    rw [tangentSlopePolynomial, hN, hc, show acnode.a₁ = 0 from rfl]
    simp only [zero_mul, map_zero, add_zero, map_neg, sub_neg_eq_add, map_add, map_mul, aeval_C,
      coe_algebraMap, ofReal_ofNat, map_pow, aeval_X]
    ring
  have hne : acnode.tangentSlopePolynomial.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 fun h0 => by
      have := hroot 0
      rw [h0, map_zero] at this
      norm_num at this
  have hI : I ∈ acnode.tangentSlopePolynomial.rootSet ℂ :=
    mem_rootSet'.2 ⟨hne, by rw [hroot]; simp only [I_sq, neg_add_cancel, mul_zero]⟩
  have hnI : -I ∈ acnode.tangentSlopePolynomial.rootSet ℂ :=
    mem_rootSet'.2 ⟨hne, by
      rw [hroot]; simp only [even_two, Even.neg_pow, I_sq, neg_add_cancel, mul_zero]⟩
  simp only [tangentSlopeCharacter, MonoidHom.coe_comp, Function.comp_apply]
  refine Equiv.Perm.IsSwap.sign_eq ⟨⟨I, hI⟩, ⟨-I, hnI⟩, fun h => ?_, ?_⟩
  · have := congrArg (fun z : acnode.tangentSlopePolynomial.rootSet ℂ => (z : ℂ).im) h
    norm_num at this
  · refine Equiv.ext fun x => Subtype.ext ?_
    rw [Gal.galActionHom_restrict, conjAe_coe]
    obtain ⟨x, hx⟩ := x
    have h0 := (mem_rootSet'.1 hx).2
    rw [hroot] at h0
    have h1 : (x - I) * (x + I) = 0 := by linear_combination h0 / 16 - I_sq
    rcases mul_eq_zero.1 h1 with h | h
    · obtain rfl := sub_eq_zero.1 h
      rw [Equiv.swap_apply_left]
      simp only [conj_I]
    · obtain rfl := eq_neg_of_add_eq_zero_left h
      rw [Equiv.swap_apply_right]
      simp only [map_neg, conj_I, neg_neg]

/-- Agreement with Mathlib: over the fraction field `K` of a DVR `R`, the tangent-slope polynomial
of a minimal model `W` is the image of the polynomial `c₄T² + a₁c₄T - (54b₆ - 3b₂b₄ + a₂c₄)` of
`W.integralModel R` whose splitting mod `𝔪` is `HasSplitMultiplicativeReduction`.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem tangentSlopePolynomial_eq_map_integralModel (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsMinimal R W] :
    W.tangentSlopePolynomial = (C (W.integralModel R).c₄ * X ^ 2 +
      C ((W.integralModel R).a₁ * (W.integralModel R).c₄) * X -
      C (54 * (W.integralModel R).b₆ - 3 * (W.integralModel R).b₂ * (W.integralModel R).b₄ +
        (W.integralModel R).a₂ * (W.integralModel R).c₄)).map (algebraMap R K) := by
  simp only [tangentSlopePolynomial, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_sub, map_add, map_mul, map_ofNat,
    integralModel_c₄_eq, integralModel_a₁_eq, integralModel_a₂_eq, integralModel_b₂_eq,
    integralModel_b₄_eq, integralModel_b₆_eq, Polynomial.map_ofNat]

/-- For `E/ℚ` with `c₄ = 0` (e.g. `y² = x³ + 1`), `δ` is trivial at every `p`: the minimal model
over `ℚ_p` still has `c₄ = 0`, so its tangent polynomial has no roots.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem multiplicativeReductionCharacter_eq_one_of_c₄_eq_zero (E : WeierstrassCurve ℚ) (p : ℕ)
    [Fact p.Prime] (h : E.c₄ = 0) : E.multiplicativeReductionCharacter p = 1 := by
  apply tangentSlopeCharacter_eq_one_of_c₄_eq_zero
  rw [minimal, variableChange_c₄, baseChange, map_c₄, h, map_zero, mul_zero]

set_option maxRecDepth 2000 in
/-- Covariance of the tangent-slope polynomial: under `x = u²x' + r`, `y = u³y' + u²sx' + t` a
slope `T` becomes `T' = (T - s)/u`, and `P_{C • W}(T') = u⁻⁶ P_W(uT' + s)`.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem tangentSlopePolynomial_variableChange {K : Type*} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) :
    (C • W).tangentSlopePolynomial =
      Polynomial.C ((C.u : K)⁻¹ ^ 6) *
        W.tangentSlopePolynomial.comp (Polynomial.C (C.u : K) * X + Polynomial.C C.s) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  apply Polynomial.map_injective (algebraMap K (AlgebraicClosure K))
    (algebraMap K (AlgebraicClosure K)).injective
  apply Polynomial.funext
  intro x
  simp only [tangentSlopePolynomial, c₄, b₂, b₄, b₆, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_comp, eval_mul, eval_sub, eval_add, eval_pow, eval_C,
    eval_X, eval_comp, map_mul, map_sub, map_add, map_pow, map_ofNat, map_inv₀,
    Units.val_inv_eq_inv_val, Polynomial.map_ofNat, eval_ofNat]
  have hu' : algebraMap K (AlgebraicClosure K) (C.u : K) ≠ 0 := (_root_.map_ne_zero _).2 hu
  generalize algebraMap K (AlgebraicClosure K) (C.u : K) = u at hu' ⊢
  generalize algebraMap K (AlgebraicClosure K) C.r = r
  generalize algebraMap K (AlgebraicClosure K) C.s = s
  generalize algebraMap K (AlgebraicClosure K) C.t = t
  generalize algebraMap K (AlgebraicClosure K) W.a₁ = a₁
  generalize algebraMap K (AlgebraicClosure K) W.a₂ = a₂
  generalize algebraMap K (AlgebraicClosure K) W.a₃ = a₃
  generalize algebraMap K (AlgebraicClosure K) W.a₄ = a₄
  generalize algebraMap K (AlgebraicClosure K) W.a₆ = a₆
  field_simp
  ring

open Classical in
/-- Model independence: the tangent-slope character is unchanged by a change of variables
(`T ↦ (T - s)/u` is a `K`-rational bijection between the two root sets, so the two permutations
are conjugate). Hence `δ` is the tangent-slope character of any model of `E` over `ℚ_p`.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem tangentSlopeCharacter_variableChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] (W : WeierstrassCurve K) (C : VariableChange K) :
    (C • W).tangentSlopeCharacter L = W.tangentSlopeCharacter L := by
  set P := W.tangentSlopePolynomial with hPdef
  set P' := (C • W).tangentSlopePolynomial with hP'def
  have : Fact ((P.map (algebraMap K L)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : Fact ((P'.map (algebraMap K L)).Splits) := ⟨IsAlgClosed.splits _⟩
  set u := algebraMap K L (C.u : K) with hu
  set s := algebraMap K L C.s with hs
  have hu0 : u ≠ 0 := (_root_.map_ne_zero _).2 C.u.ne_zero
  have hval (y : L) : aeval y P' = (u⁻¹) ^ 6 * aeval (u * y + s) P := by
    rw [hP'def, tangentSlopePolynomial_variableChange, ← hPdef, aeval_mul, aeval_comp, aeval_C]
    simp only [map_pow, map_inv₀, map_add, map_mul, aeval_C, aeval_X, ← hu, ← hs]
  have hne : P ≠ 0 ↔ P' ≠ 0 := by
    refine ⟨fun h h' => h ?_, fun h h' => h ?_⟩
    · have h2 := tangentSlopePolynomial_variableChange (C • W) C⁻¹
      rw [inv_smul_smul, ← hPdef, ← hP'def, h', zero_comp, mul_zero] at h2
      exact h2
    · rw [hP'def, tangentSlopePolynomial_variableChange, ← hPdef, h', zero_comp, mul_zero]
  have hmem (y : L) : y ∈ P'.rootSet L ↔ u * y + s ∈ P.rootSet L := by
    rw [mem_rootSet, mem_rootSet, hval, hne]
    simp only [mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      inv_eq_zero, hu0, false_or]
  let e : P.rootSet L ≃ P'.rootSet L :=
    { toFun := fun z => ⟨(z - s) / u, (hmem _).2 (by
        rw [mul_div_cancel₀ _ hu0, sub_add_cancel]; exact z.2)⟩
      invFun := fun y => ⟨u * y + s, (hmem y).1 y.2⟩
      left_inv := fun z => Subtype.ext (by simp only; field_simp; ring)
      right_inv := fun y => Subtype.ext (by simp only; field_simp; ring) }
  refine MonoidHom.ext fun σ => ?_
  simp only [tangentSlopeCharacter, MonoidHom.coe_comp, Function.comp_apply]
  have hσ (c : K) : σ (algebraMap K L c) = algebraMap K L c := σ.commutes c
  have key : Gal.galActionHom P' L (Gal.restrict P' L σ) =
      e.permCongr (Gal.galActionHom P L (Gal.restrict P L σ)) := by
    refine Equiv.ext fun y => Subtype.ext ?_
    rw [Equiv.permCongr_apply, Gal.galActionHom_restrict]
    change _ = ((↑(Gal.galActionHom P L (Gal.restrict P L σ) (e.symm y)) : L) - s) / u
    rw [Gal.galActionHom_restrict]
    change σ (y : L) = (σ (u * y + s) - s) / u
    rw [map_add, map_mul, hu, hs, hσ, hσ, ← hu, ← hs]
    field_simp
    ring
  rw [key, Equiv.Perm.sign_permCongr]

/-- `5` is not a square in `𝔽₇` (squares: `0, 1, 2, 4`), i.e. `t² ≠ -9`. -/
theorem sq_ne_neg_nine_zmod_seven : ∀ t : ZMod 7, t ^ 2 ≠ -9 := by
  decide

/-- `-9` (equivalently `-1`) is not a square in `ℚ_7`: a square root would lie in `ℤ_7` and
reduce to a square root of `5` in `𝔽₇`. -/
theorem sq_ne_neg_nine_padic_seven [Fact (Nat.Prime 7)] (b : ℚ_[7]) : b ^ 2 ≠ -9 := by
  intro hb
  have hle : ‖b‖ ≤ 1 := by
    have h1 : ‖b‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hb, show (-9 : ℚ_[7]) = ((-9 : ℤ) : ℚ_[7]) by push_cast; ring]
      exact Padic.norm_int_le_one _
    nlinarith [norm_nonneg b]
  set b' : ℤ_[7] := ⟨b, hle⟩
  have hb' : b' ^ 2 = -9 := PadicInt.ext (by push_cast [b']; exact hb)
  have h7 := congrArg PadicInt.toZMod hb'
  rw [map_pow, map_neg, map_ofNat] at h7
  exact sq_ne_neg_nine_zmod_seven _ h7

/-- `y² = x³ + x + 2` over `ℚ` (`c₄ = -48`, `Δ = -2⁸·7`): multiplicative reduction at `7` with
tangent slopes `±3i`, non-split since `-1` is not a square in `ℚ_7`. -/
def nonsplitAtSeven : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 2⟩

section NonSplitAtSeven

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

open Classical in
/-- Test (non-split multiplicative reduction over `ℚ_p`): for `y² = x³ + x + 2` at `p = 7`, `δ`
is non-trivial. By model independence `δ` is the tangent-slope character of the curve itself over
`ℚ_7`, whose tangent polynomial `-48T² - 432` has roots `±√-9`; as `X² + 9` is irreducible over
`ℚ_7` some `σ ∈ G_{ℚ_7}` swaps them, and `δ(σ) = -1`.
Catalogue: nt-def-quadratic-character-distinguishing-split-and-non-split-multi. -/
theorem multiplicativeReductionCharacter_nonsplitAtSeven_ne_one :
    nonsplitAtSeven.multiplicativeReductionCharacter 7 ≠ 1 := by
  unfold multiplicativeReductionCharacter minimal
  rw [tangentSlopeCharacter_variableChange]
  set W := nonsplitAtSeven.baseChange ℚ_[7]
  set P := W.tangentSlopePolynomial with hPdef
  have : Fact ((P.map (algebraMap ℚ_[7] (PadicAlgCl 7))).Splits) := ⟨IsAlgClosed.splits _⟩
  have hP : P = C (-48) * X ^ 2 - C 432 := by
    simp only [hPdef, W, tangentSlopePolynomial, baseChange, map_c₄, map_a₁, map_a₂, map_b₂,
      map_b₄, map_b₆]
    simp only [nonsplitAtSeven, c₄, b₂, b₄, b₆]
    norm_num
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-9 : PadicAlgCl 7) two_pos
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have hrr : -r ≠ r := fun h => hr0 (by linear_combination -h / 2)
  have hirr : Irreducible (X ^ 2 - C (-9 : ℚ_[7])) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two sq_ne_neg_nine_padic_seven
  have hmin : ∀ s : PadicAlgCl 7, s ^ 2 = -9 → minpoly ℚ_[7] s = X ^ 2 - C (-9) := by
    intro s hs
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ ?_).symm
    · simp only [map_sub, map_pow, aeval_X, map_neg, map_ofNat, hs, sub_self]
    · exact monic_X_pow_sub_C _ two_ne_zero
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl 7)).mp
    ((hmin (-r) (by rw [neg_sq, hr])).trans (hmin r hr).symm)
  change σ r = -r at hσ
  have hroot : ∀ s : PadicAlgCl 7, s ∈ P.rootSet (PadicAlgCl 7) ↔ s ^ 2 = -9 := by
    intro s
    rw [mem_rootSet, hP]
    constructor
    · rintro ⟨-, h⟩
      simp only [map_sub, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
      linear_combination h / (-48)
    · intro h
      refine ⟨fun h0 => ?_, ?_⟩
      · have := congrArg (Polynomial.coeff · 2) h0
        simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at this
        norm_num at this
      · simp only [map_sub, map_mul, map_pow, aeval_X, map_neg, map_ofNat]
        linear_combination (-48) * h
  intro h1
  have key := DFunLike.congr_fun h1 σ
  simp only [tangentSlopeCharacter, MonoidHom.comp_apply, MonoidHom.one_apply] at key
  set a : P.rootSet (PadicAlgCl 7) := ⟨r, (hroot r).2 hr⟩
  set b : P.rootSet (PadicAlgCl 7) := ⟨-r, (hroot (-r)).2 (by rw [neg_sq, hr])⟩
  have hab : a ≠ b := fun h => hrr (congrArg Subtype.val h).symm
  have hswap : Gal.galActionHom P (PadicAlgCl 7) (Gal.restrict P (PadicAlgCl 7) σ)
      = Equiv.swap a b := by
    ext ⟨x, hx⟩
    rw [Gal.galActionHom_restrict]
    have hx2 := (hroot x).1 hx
    have : x = r ∨ x = -r := by
      have : (x - r) * (x + r) = 0 := by linear_combination hx2 - hr
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    rcases this with rfl | rfl
    · rw [show (⟨x, hx⟩ : P.rootSet (PadicAlgCl 7)) = a from rfl, Equiv.swap_apply_left]
      exact hσ
    · rw [show (⟨-r, hx⟩ : P.rootSet (PadicAlgCl 7)) = b from rfl, Equiv.swap_apply_right]
      change σ (-r) = r
      rw [map_neg, hσ, neg_neg]
  have key2 : Equiv.Perm.sign (Equiv.swap a b) = 1 := by
    convert key using 2
    exact hswap.symm
  rw [Equiv.Perm.sign_swap hab] at key2
  exact absurd key2 (by decide)

end NonSplitAtSeven

open Classical in
/-- `ρ_{E,ℓ}(σ)` acts on `a ⊗ x ∈ ℚ_ℓ ⊗ T_ℓE` as `a ⊗ σ(x)`: the `ℚ_ℓ`-linear extension of the
Galois action on the Tate module.
Catalogue: nt-con-adic-tate-module-representation-of-an-elliptic-curve. -/
theorem adicRepresentation_tmul {F : Type*} [Field F] (E : WeierstrassCurve F) (ℓ : ℕ)
    [Fact ℓ.Prime] (σ : Gal(AlgebraicClosure F/F)) (a : ℚ_[ℓ])
    (x : AddCommGroup.tateModule (E.toAffine.baseChange (AlgebraicClosure F)).Point (ℓ : ℤ)) :
    E.adicRepresentation ℓ σ (a ⊗ₜ x) = a ⊗ₜ E.tateModuleRep ℓ σ x :=
  LinearMap.baseChange_tmul _ _ _

open Classical in
/-- An automorphism `σ` fixing every point of `E(F̄)` acts trivially on `V_ℓE`.
Catalogue: nt-con-adic-tate-module-representation-of-an-elliptic-curve. -/
theorem adicRepresentation_eq_one_of_fixes {F : Type*} [Field F] (E : WeierstrassCurve F)
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : Gal(AlgebraicClosure F/F))
    (h : ∀ P : (E.toAffine.baseChange (AlgebraicClosure F)).Point,
      Affine.Point.map σ.toAlgHom P = P) :
    E.adicRepresentation ℓ σ = 1 := by
  have h1 : E.tateModuleRep ℓ σ = 1 :=
    LinearMap.ext fun x => Subtype.ext <| funext fun n => h (x.1 n)
  change (E.tateModuleRep ℓ σ).baseChange ℚ_[ℓ] = 1
  rw [h1, LinearMap.baseChange_one]

open Classical in
/-- `ρ_{E,ℓ}(σ)` is the identity on `V_ℓE` iff `σ` acts trivially on `T_ℓE`: `T_ℓE` has no
`ℓ`-torsion (`ℓx = 0` forces `xₙ = ℓx_{n+1} = 0`), so no `ℤ_ℓ`-torsion, and `T_ℓE → ℚ_ℓ ⊗ T_ℓE` is
injective; base change to `ℚ_ℓ` loses no information about the action.
Catalogue: nt-con-adic-tate-module-representation-of-an-elliptic-curve. -/
theorem adicRepresentation_eq_one_iff {F : Type*} [Field F] (E : WeierstrassCurve F) (ℓ : ℕ)
    [Fact ℓ.Prime] (σ : Gal(AlgebraicClosure F/F)) :
    E.adicRepresentation ℓ σ = 1 ↔ E.tateModuleRep ℓ σ = 1 := by
  set T := AddCommGroup.tateModule (E.toAffine.baseChange (AlgebraicClosure F)).Point (ℓ : ℤ)
  have hℓ (x : T) (hx : (ℓ : ℤ_[ℓ]) • x = 0) : x = 0 := by
    rw [Nat.cast_smul_eq_nsmul] at hx
    refine Subtype.ext (funext fun n => ?_)
    have h1 := congrArg (fun y : T => y.1 (n + 1)) hx
    simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, AddSubgroup.coe_zero, Pi.zero_apply] at h1
    rw [← x.2.2 n, natCast_zsmul, h1]
    rfl
  have hpow (k : ℕ) (x : T) (hx : (ℓ : ℤ_[ℓ]) ^ k • x = 0) : x = 0 := by
    induction k generalizing x with
    | zero => rwa [pow_zero, one_smul] at hx
    | succ k ih => exact hℓ x (ih _ (by rwa [← mul_smul, ← pow_succ]))
  have htf (s : ℤ_[ℓ]) (hs : s ≠ 0) (x : T) (hx : s • x = 0) : x = 0 := by
    rw [PadicInt.unitCoeff_spec hs, mul_smul, ← Units.smul_def] at hx
    have h := congrArg ((PadicInt.unitCoeff hs)⁻¹ • ·) hx
    rw [inv_smul_smul, Units.smul_def, smul_zero] at h
    exact hpow _ x h
  have hinj : Function.Injective (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] T 1) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨⟨s, hs⟩, hsx⟩ :=
      (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[ℓ])
        (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] T 1)).1 hx
    exact htf s (nonZeroDivisors.ne_zero hs) x hsx
  change (E.tateModuleRep ℓ σ).baseChange ℚ_[ℓ] = 1 ↔ _
  refine ⟨fun h => LinearMap.ext fun x => hinj ?_, fun h => by rw [h, LinearMap.baseChange_one]⟩
  have := LinearMap.congr_fun h (1 ⊗ₜ x)
  rw [LinearMap.baseChange_tmul] at this
  exact this

/-- The cuspidal model `y² = x³` (`Δ = 0`) has period `0` (the convention for singular models).
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem complexPeriodOfModel_cusp :
    (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve ℂ).complexPeriodOfModel = 0 := by
  simp only [complexPeriodOfModel, Δ, b₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, neg_zero, b₈, sub_self, b₄, b₆, ↓reduceIte]

/-- `∫_{E(ℂ)} ω ∧ ω̄` lies on the negative imaginary axis: `-2i` times an area.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem complexPeriodOfModel_re_im (W : WeierstrassCurve ℂ) :
    W.complexPeriodOfModel.re = 0 ∧ W.complexPeriodOfModel.im ≤ 0 := by
  unfold complexPeriodOfModel
  split_ifs
  · simp only [zero_re, zero_im, Std.le_refl, and_self]
  · have h : 0 ≤ ∫ z : ℂ, ‖4 * z ^ 3 + W.b₂ * z ^ 2 + 2 * W.b₄ * z + W.b₆‖⁻¹ :=
      integral_nonneg fun z => inv_nonneg.2 (norm_nonneg _)
    constructor
    · simp only [neg_mul, neg_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one,
        sub_self, ofReal_re, zero_mul, mul_im, add_zero, ofReal_im, neg_zero]
    · simp only [neg_mul, neg_im, mul_im, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one,
        sub_self, ofReal_im, add_zero, ofReal_re, zero_add, Left.neg_nonpos_iff, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left]
      linarith

/-- A singular `E/ℚ` (`Δ = 0`) has `Ω_E = 0`: the minimal model is singular too.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem complexPeriod_of_Δ_eq_zero (W : WeierstrassCurve ℚ) (h : W.Δ = 0) :
    W.complexPeriod = 0 := by
  unfold complexPeriod
  split_ifs with hM
  · have hΔ : (hM.some.model.baseChange ℂ).Δ = 0 := by
      rw [baseChange, map_Δ, GlobalMinimalModel.model, variableChange_Δ, h, mul_zero, map_zero]
    simp only [complexPeriodOfModel, hΔ, ↓reduceIte]
  · rfl

/-- Near the nearest root `a` of `4(w - a)(w - b)(w - c)` (`a ≠ b`, `a ≠ c`), `|g(w)|⁻¹` is at most
a constant times `|w - a|⁻¹(1 + |w - a|²)⁻¹`.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem inv_norm_cubic_le_of_nearest {a b c w : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hb : ‖w - a‖ ≤ ‖w - b‖) (hc : ‖w - a‖ ≤ ‖w - c‖) :
    (4 * ‖w - a‖ * ‖w - b‖ * ‖w - c‖)⁻¹ ≤
      (1 + 4 / (‖a - b‖ * ‖a - c‖)) / 4 * (‖w - a‖⁻¹ * (1 + ‖w - a‖ ^ 2)⁻¹) := by
  set da := ‖w - a‖
  set db := ‖w - b‖
  set dc := ‖w - c‖
  have hp : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hq : 0 < ‖a - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hac)
  have hpb : ‖a - b‖ ≤ 2 * db := by
    have := norm_sub_le (w - b) (w - a)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  have hqc : ‖a - c‖ ≤ 2 * dc := by
    have := norm_sub_le (w - c) (w - a)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  rcases (norm_nonneg (w - a)).eq_or_lt with h0 | h0
  · rw [show da = 0 from h0.symm]
    simp only [mul_zero, zero_mul, inv_zero, le_refl]
  have hdb : 0 < db := h0.trans_le hb
  have hdc : 0 < dc := h0.trans_le hc
  have key : 1 + da ^ 2 ≤ (1 + 4 / (‖a - b‖ * ‖a - c‖)) * (db * dc) := by
    have h1 : 1 ≤ 4 / (‖a - b‖ * ‖a - c‖) * (db * dc) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hp hq)]
      nlinarith [mul_le_mul hpb hqc hq.le (by positivity)]
    nlinarith [mul_le_mul hb hc h0.le hdb.le]
  rw [show (1 + 4 / (‖a - b‖ * ‖a - c‖)) / 4 * (da⁻¹ * (1 + da ^ 2)⁻¹) =
      (1 + 4 / (‖a - b‖ * ‖a - c‖)) / (4 * da * (1 + da ^ 2)) by field_simp]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 4 * da)]

/-- `‖v‖⁻¹(1 + ‖v‖²)⁻¹` is integrable on `ℂ`: in polar coordinates it is `(1 + ρ²)⁻¹ dρ dθ`.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem integrable_norm_inv_mul_inv_one_add_sq :
    Integrable (fun v : ℂ => ‖v‖⁻¹ * (1 + ‖v‖ ^ 2)⁻¹) := by
  refine (integrable_fun_norm_addHaar volume (f := fun y : ℝ => y⁻¹ * (1 + y ^ 2)⁻¹)).2 ?_
  refine (integrable_inv_one_add_sq.integrableOn).congr_fun (fun y (hy : 0 < y) => ?_)
    measurableSet_Ioi
  simp only [Complex.finrank_real_complex, smul_eq_mul]
  field_simp
  norm_num

/-- For a non-singular model the period is a non-zero imaginary number with `Im Ω < 0`: with
`g = 4(x - e₁)(x - e₂)(x - e₃)`, `eᵢ` distinct as `disc g = 16Δ ≠ 0`, `|g|⁻¹` is dominated by
translates of `‖v‖⁻¹(1 + ‖v‖²)⁻¹`, so it is integrable, and its integral is positive.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem complexPeriodOfModel_im_neg (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0) :
    W.complexPeriodOfModel.im < 0 := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    simp only [twoTorsionPolynomial, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).1
    (IsAlgClosed.splits _)
  have hne := (Cubic.discr_ne_zero_iff_roots_ne ha h3).1
    (by rw [twoTorsionPolynomial_discr]; exact mul_ne_zero (by norm_num) hΔ)
  obtain ⟨hxy, hxz, hyz⟩ := hne
  have hcoef := Cubic.eq_sum_three_roots ha h3
  simp only [twoTorsionPolynomial, Cubic.map, RingHom.id_apply, Cubic.mk.injEq] at hcoef
  obtain ⟨-, hb, hc, hd⟩ := hcoef
  have hg (w : ℂ) : 4 * w ^ 3 + W.b₂ * w ^ 2 + 2 * W.b₄ * w + W.b₆ =
      4 * ((w - x) * (w - y) * (w - z)) := by
    rw [show 2 * W.b₄ * w = (2 * W.b₄) * w by ring, hb, hc, hd]; ring
  set f : ℂ → ℝ := fun w => ‖4 * w ^ 3 + W.b₂ * w ^ 2 + 2 * W.b₄ * w + W.b₆‖⁻¹ with hf
  set h : ℂ → ℝ := fun v => ‖v‖⁻¹ * (1 + ‖v‖ ^ 2)⁻¹ with hh
  set K : ℝ := (1 + 4 / (‖x - y‖ * ‖x - z‖)) / 4 + (1 + 4 / (‖y - x‖ * ‖y - z‖)) / 4 +
    (1 + 4 / (‖z - x‖ * ‖z - y‖)) / 4 with hK
  have hh0 (v : ℂ) : 0 ≤ h v := by positivity
  have hbound (w : ℂ) : f w ≤ K * (h (w - x) + h (w - y) + h (w - z)) := by
    have hfw : f w = (4 * ‖w - x‖ * ‖w - y‖ * ‖w - z‖)⁻¹ := by
      show ‖4 * w ^ 3 + W.b₂ * w ^ 2 + 2 * W.b₄ * w + W.b₆‖⁻¹ = _
      rw [hg w, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, mul_assoc, mul_assoc, mul_assoc]
    rw [hfw]
    have k1 : 0 ≤ (1 + 4 / (‖x - y‖ * ‖x - z‖)) / 4 := by positivity
    have k2 : 0 ≤ (1 + 4 / (‖y - x‖ * ‖y - z‖)) / 4 := by positivity
    have k3 : 0 ≤ (1 + 4 / (‖z - x‖ * ‖z - y‖)) / 4 := by positivity
    have e1 := hh0 (w - x)
    have e2 := hh0 (w - y)
    have e3 := hh0 (w - z)
    have hK0 : 0 ≤ K := by positivity
    have chain {t k e : ℝ} (ht : t ≤ k * e) (he : 0 ≤ e) (hk : k ≤ K)
        (hS : e ≤ h (w - x) + h (w - y) + h (w - z)) :
        t ≤ K * (h (w - x) + h (w - y) + h (w - z)) :=
      ht.trans ((mul_le_mul_of_nonneg_right hk he).trans (mul_le_mul_of_nonneg_left hS hK0))
    rcases le_total ‖w - x‖ ‖w - y‖ with h1 | h1
    · rcases le_total ‖w - x‖ ‖w - z‖ with h2 | h2
      · exact chain (inv_norm_cubic_le_of_nearest hxy hxz h1 h2) e1 (by rw [hK]; linarith)
          (by linarith)
      · have := inv_norm_cubic_le_of_nearest (Ne.symm hxz) (Ne.symm hyz) h2 (h2.trans h1)
        rw [show 4 * ‖w - z‖ * ‖w - x‖ * ‖w - y‖ = 4 * ‖w - x‖ * ‖w - y‖ * ‖w - z‖ by ring]
          at this
        exact chain this e3 (by rw [hK]; linarith) (by linarith)
    · rcases le_total ‖w - y‖ ‖w - z‖ with h3 | h3
      · have := inv_norm_cubic_le_of_nearest (Ne.symm hxy) hyz h1 h3
        rw [show 4 * ‖w - y‖ * ‖w - x‖ * ‖w - z‖ = 4 * ‖w - x‖ * ‖w - y‖ * ‖w - z‖ by ring]
          at this
        exact chain this e2 (by rw [hK]; linarith) (by linarith)
      · have := inv_norm_cubic_le_of_nearest (Ne.symm hxz) (Ne.symm hyz) (h3.trans h1) h3
        rw [show 4 * ‖w - z‖ * ‖w - x‖ * ‖w - y‖ = 4 * ‖w - x‖ * ‖w - y‖ * ‖w - z‖ by ring]
          at this
        exact chain this e3 (by rw [hK]; linarith) (by linarith)
  have hint : Integrable f := by
    refine Integrable.mono' (((integrable_norm_inv_mul_inv_one_add_sq.comp_sub_right x).add
      (integrable_norm_inv_mul_inv_one_add_sq.comp_sub_right y)).add
      (integrable_norm_inv_mul_inv_one_add_sq.comp_sub_right z) |>.const_mul K) ?_ ?_
    · exact (by fun_prop : Measurable f).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbound w
  have hpos : 0 < ∫ w, f w := by
    rw [integral_pos_iff_support_of_nonneg (fun w => by positivity) hint]
    have hopen : IsOpen (Function.support f) := by
      have : Function.support f = {w | 4 * w ^ 3 + W.b₂ * w ^ 2 + 2 * W.b₄ * w + W.b₆ ≠ 0} := by
        ext w
        simp only [hf, Function.support_inv, Function.mem_support, ne_eq, norm_eq_zero,
          Set.mem_ofPred_eq]
      rw [this]
      exact isOpen_ne_fun (by fun_prop) continuous_const
    refine hopen.measure_pos volume ?_
    obtain ⟨w, hw⟩ := ({x, y, z} : Set ℂ).toFinite.infinite_compl.nonempty
    refine ⟨w, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    simp only [Function.mem_support, hf, hg, ne_eq, inv_eq_zero, norm_eq_zero, mul_eq_zero,
      sub_eq_zero, OfNat.ofNat_ne_zero, false_or, not_or]
    exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩
  unfold complexPeriodOfModel
  rw [if_neg hΔ]
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
  norm_num
  exact hpos

open Classical in
/-- `Im Ω_E < 0` for a non-singular `E/ℚ` with a global minimal model (there always is one over
`ℚ`): the minimal model is non-singular too.
Catalogue: nt-def-period-of-an-elliptic-curve. -/
theorem complexPeriod_im_neg (W : WeierstrassCurve ℚ) (h : W.Δ ≠ 0)
    (hM : Nonempty W.GlobalMinimalModel) : W.complexPeriod.im < 0 := by
  unfold complexPeriod
  rw [dif_pos hM]
  apply complexPeriodOfModel_im_neg
  rw [baseChange, map_Δ, GlobalMinimalModel.model, variableChange_Δ]
  exact (_root_.map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) h)

end WeierstrassCurve
