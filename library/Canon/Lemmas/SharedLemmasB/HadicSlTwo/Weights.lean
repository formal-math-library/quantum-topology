/-
The Cartan element of the h-adic quantum group of sl(2) is diagonalisable on modules of finite rank.
-/
import Canon.Lemmas.SharedLemmasB.HadicSlTwo.Triple
import Canon.Lemmas.Hadic.ModuleAction
import Canon.Lemmas.QuantumSl2.ThetaConvolution
import Canon.Lemmas.QuantumSl2.UhRibbon.Intertwine
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Basic

/-!
# The weights of a module of finite rank over `U_h(sl₂)`

Let `e`, `f`, `h` be operators on a free module `V` of finite rank over `ℚ⟦X⟧` that satisfy the
relations of the generators of `U_h(sl₂)`.  Then `h` is annihilated by a product of distinct factors
`T - m` with `m` integral.  Over an algebraic closure of the field of Laurent series this holds for
`K² = exp (X h)` in place of `h`, with the factors `T - exp (X m)`, and `K² - exp (X m)` is the
product of `X (h - m)` with an operator that is the identity modulo `X`.

## Main results

* `SharedLemmasB.HadicSlTwo.exists_aeval_eq_zero`: the polynomial.
-/

open PowerSeries TensorProduct QuantumGroup QuantumSl2 QuantumSl2.CartanSeries
  QuantumSl2.StructureMaps

noncomputable section

namespace SharedLemmasB.HadicSlTwo

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V] [Module.Free ℚ⟦X⟧ V] [Module.Finite ℚ⟦X⟧ V]

/-- A free module of finite rank over the formal power series is complete. -/
instance isAdicComplete_of_free : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) V :=
  have := Hadic.isAdicComplete_pi (X : ℚ⟦X⟧) (M := ℚ⟦X⟧) (Fin (Module.finrank ℚ⟦X⟧ V))
  Hadic.isAdicComplete_of_linearEquiv (X : ℚ⟦X⟧) (Module.finBasis ℚ⟦X⟧ V).equivFun.symm

/-- The operators on a free module of finite rank over the formal power series form a complete
algebra. -/
instance isAdicComplete_end : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) (Module.End ℚ⟦X⟧ V) :=
  Hadic.isAdicComplete_linearMap (X : ℚ⟦X⟧)

section Complete

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- The exponential of `a` is `1 + X a (1 + X g)` with `g` commuting with what commutes with `a`. -/
theorem exists_expElt_one_eq (a : B) : ∃ g : B, (∀ x, Commute x a → Commute x g) ∧
    expElt 1 a = 1 + (X : ℚ⟦X⟧) • (a * (1 + (X : ℚ⟦X⟧) • g)) := by
  refine ⟨Hadic.hsum (X : ℚ⟦X⟧) fun k => (C (1 / ((k + 2).factorial : ℚ)) : ℚ⟦X⟧) • a ^ (k + 1),
    fun x hx => ?_, ?_⟩
  · rw [Commute, SemiconjBy, Hadic.mul_hsum, Hadic.hsum_mul]
    exact Hadic.hsum_congr _ fun k => by
      rw [mul_smul_comm, smul_mul_assoc, (hx.pow_right (k + 1)).eq]
  · rw [expElt, Hadic.hsum_succ, Hadic.hsum_succ, mul_add, mul_one, mul_smul_comm, Hadic.mul_hsum]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul, one_pow,
      zero_add, Nat.factorial_one, pow_one]
    congr 4
    exact Hadic.hsum_congr _ fun k => by
      rw [mul_smul_comm, ← pow_succ']

/-- The scalar series `exp (m X)` is `1 + X r`. -/
theorem exists_rescale_exp_eq (m : ℚ) : ∃ r : ℚ⟦X⟧, rescale m (exp ℚ) = 1 + X * r := by
  have h : X ∣ rescale m (exp ℚ) - 1 := by
    rw [X_dvd_iff, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [← hr]; ring⟩

/-- The difference `exp (X a) - exp (m X)` is `X (a - m)` times an element that is one modulo
`X`. -/
theorem exists_expElt_sub_eq (a : B) (m : ℚ) : ∃ g : B, (∀ x, Commute x a → Commute x g) ∧
    expElt 1 a - algebraMap ℚ⟦X⟧ B (rescale m (exp ℚ)) =
      (X : ℚ⟦X⟧) • ((a - algebraMap ℚ⟦X⟧ B (C m)) * (1 + (X : ℚ⟦X⟧) • g)) := by
  obtain ⟨g, hg, e⟩ := exists_expElt_one_eq (a - algebraMap ℚ⟦X⟧ B (C m))
  obtain ⟨r, hr⟩ := exists_rescale_exp_eq m
  have hc : Commute (a - algebraMap ℚ⟦X⟧ B (C m)) (algebraMap ℚ⟦X⟧ B (C m)) :=
    Algebra.commute_algebraMap_right _ _
  have e1 : expElt 1 a =
      expElt 1 (a - algebraMap ℚ⟦X⟧ B (C m)) * algebraMap ℚ⟦X⟧ B (rescale m (exp ℚ)) := by
    conv_lhs => rw [← sub_add_cancel a (algebraMap ℚ⟦X⟧ B (C m)), expElt_add 1 hc,
      UhRibbon.expElt_const, one_mul]
  refine ⟨g + algebraMap ℚ⟦X⟧ B r + (X : ℚ⟦X⟧) • (g * algebraMap ℚ⟦X⟧ B r), fun x hx => ?_, ?_⟩
  · have h1 : Commute x g := hg x (hx.sub_right (Algebra.commute_algebraMap_right _ _))
    exact (h1.add_right (Algebra.commute_algebraMap_right _ _)).add_right
      ((h1.mul_right (Algebra.commute_algebraMap_right _ _)).smul_right _)
  · rw [e1, e, hr, map_add, map_one, map_mul, ← Algebra.smul_def, ← sub_one_mul,
      add_sub_cancel_left]
    simp only [mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc]
    abel

omit [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] in
/-- A value of a polynomial at `a` commutes with `a`. -/
theorem commute_aeval (a : B) (P : Polynomial ℚ⟦X⟧) : Commute (Polynomial.aeval a P) a := by
  have h := Commute.all P Polynomial.X
  simpa using h.map (Polynomial.aeval a)

/-- The product of the differences `exp (X a) - exp (m X)` is a power of `X` times the product of
the `a - m` times an element that is one modulo `X`. -/
theorem exists_aeval_expElt_eq (a : B) (S : Finset ℤ) :
    ∃ g : B, (∀ x, Commute x a → Commute x g) ∧
      Polynomial.aeval (expElt 1 a)
        (∏ m ∈ S, (Polynomial.X - Polynomial.C (rescale (m : ℚ) (exp ℚ)))) =
      (X : ℚ⟦X⟧) ^ S.card • (Polynomial.aeval a
        (∏ m ∈ S, (Polynomial.X - Polynomial.C (C (m : ℚ)))) * (1 + (X : ℚ⟦X⟧) • g)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun x _ => Commute.zero_right x, by simp⟩
  | insert m S hm ih =>
    obtain ⟨g, hg, e⟩ := ih
    obtain ⟨g', hg', e'⟩ := exists_expElt_sub_eq a (m : ℚ)
    refine ⟨g' + g + (X : ℚ⟦X⟧) • (g' * g), fun x hx => ((hg' x hx).add_right (hg x hx)).add_right
      (((hg' x hx).mul_right (hg x hx)).smul_right _), ?_⟩
    rw [Finset.prod_insert hm, Finset.prod_insert hm, map_mul, e, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, e', map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Finset.card_insert_of_notMem hm]
    set T := Polynomial.aeval a (∏ m ∈ S, (Polynomial.X - Polynomial.C (C (m : ℚ))))
    have hT : g' * T = T * g' := ((hg' T (commute_aeval a _)).eq).symm
    rw [smul_mul_smul_comm, ← pow_succ']
    congr 1
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, add_mul, one_mul, smul_mul_assoc, hT]
    simp only [mul_add, add_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, mul_assoc]
    abel

/-- An element `T` with `T (1 + X g) = 0` vanishes. -/
theorem eq_zero_of_mul_one_add {T g : B} (h : T * (1 + (X : ℚ⟦X⟧) • g) = 0) : T = 0 := by
  refine (Hadic.isHausdorff_span_iff (X : ℚ⟦X⟧)).1 inferInstance T fun n => ⟨T * (-g) ^ n, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have e : T = (X : ℚ⟦X⟧) • (T * -g) := by
      rw [mul_add, mul_one, mul_smul_comm] at h
      rw [mul_neg, smul_neg]
      exact eq_neg_of_add_eq_zero_left h
    calc T = (X : ℚ⟦X⟧) ^ n • (T * (-g) ^ n) := ih
      _ = (X : ℚ⟦X⟧) ^ n • ((X : ℚ⟦X⟧) • (T * -g) * (-g) ^ n) := by rw [← e]
      _ = (X : ℚ⟦X⟧) ^ (n + 1) • (T * (-g) ^ (n + 1)) := by
        rw [smul_mul_assoc, smul_smul, ← pow_succ, mul_assoc, ← pow_succ']

/-- The exponential of an element commutes with its eigenvectors for the commutator up to a scalar
series. -/
theorem expElt_mul_eq_smul {a x : B} {c : ℚ} (h : a * x = x * a + (C c : ℚ⟦X⟧) • x) (s : ℚ) :
    expElt s a * x = rescale (s * c) (exp ℚ) • (x * expElt s a) := by
  have h' : SemiconjBy x (a + algebraMap ℚ⟦X⟧ B (C c)) a := by
    rw [SemiconjBy, mul_add, h, ← Algebra.commutes, ← Algebra.smul_def]
  rw [← (semiconjBy_expElt h' s).eq, expElt_add s (Algebra.commute_algebraMap_right _ _),
    UhRibbon.expElt_const, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]

end Complete

/-- The operators `e`, `f`, `h` satisfy the relations of the generators of `U_h(sl₂)`. -/
structure IsTriple (e f h : Module.End ℚ⟦X⟧ V) : Prop where
  /-- `[h, e] = 2e`. -/
  h_mul_e : h * e = e * h + (C 2 : ℚ⟦X⟧) • e
  /-- `[h, f] = -2f`. -/
  h_mul_f : h * f = f * h + (C (-2) : ℚ⟦X⟧) • f
  /-- `[e, f]` is the quotient of `K - K⁻¹` by `v - v⁻¹`. -/
  e_mul_f : e * f = f * e + cartanScale • sinhQuot h

variable {e f h : Module.End ℚ⟦X⟧ V}

/-- An algebraic closure of the field of Laurent series. -/
abbrev Closure : Type := AlgebraicClosure (FractionRing ℚ⟦X⟧)

/-- The parameter `v = exp (X / 2)` in the algebraic closure. -/
def closureUnit : Closureˣ := Units.map (algebraMap ℚ⟦X⟧ Closure) vUnit

/-- The scalar `v - v⁻¹` times the commutator of `e` and `f` is `K - K⁻¹`. -/
theorem vDiff_smul_commutator (t : IsTriple e f h) :
    vDiff • (e * f - f * e) = expElt (1 / 2) h - expElt (-1 / 2) h := by
  rw [t.e_mul_f, add_sub_cancel_left, smul_smul, UhRibbon.vDiff_mul_cartanScale,
    UhRibbon.X_smul_sinhQuot]

/-- The integral powers of `v = exp (X / 2)`. -/
theorem vUnit_zpow (m : ℤ) : ((vUnit ^ m : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = rescale ((m : ℚ) / 2) (exp ℚ) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change _ * rescale (1 / 2 : ℚ) (exp ℚ) = _
    rw [exp_mul_exp_eq_exp_add]
    push_cast
    ring_nf
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change _ * rescale (-1 / 2 : ℚ) (exp ℚ) = _
    rw [exp_mul_exp_eq_exp_add]
    push_cast
    ring_nf

/-- The integral powers of the parameter in the algebraic closure. -/
theorem closureUnit_zpow (m : ℤ) : ((closureUnit ^ m : Closureˣ) : Closure) =
    algebraMap ℚ⟦X⟧ Closure (rescale ((m : ℚ) / 2) (exp ℚ)) := by
  rw [closureUnit, ← map_zpow, Units.coe_map, MonoidHom.coe_coe, vUnit_zpow]

/-- Power series embed in the algebraic closure. -/
theorem algebraMap_closure_injective : Function.Injective (algebraMap ℚ⟦X⟧ Closure) := by
  rw [IsScalarTower.algebraMap_eq ℚ⟦X⟧ (FractionRing ℚ⟦X⟧) Closure]
  exact (algebraMap (FractionRing ℚ⟦X⟧) Closure).injective.comp
    (IsFractionRing.injective ℚ⟦X⟧ (FractionRing ℚ⟦X⟧))

/-- The difference `v - v⁻¹` in the algebraic closure. -/
theorem closureUnit_sub_inv : (closureUnit : Closure) - ((closureUnit⁻¹ : Closureˣ) : Closure) =
    algebraMap ℚ⟦X⟧ Closure vDiff := by
  rw [vDiff_eq_sub, map_sub]
  rfl

/-- The triple over the algebraic closure. -/
theorem isQuantumSl2Triple (t : IsTriple e f h) : IsQuantumSl2Triple closureUnit
    (Module.End.baseChangeHom ℚ⟦X⟧ Closure V e) (Module.End.baseChangeHom ℚ⟦X⟧ Closure V f)
    (Module.End.baseChangeHom ℚ⟦X⟧ Closure V (expElt (1 / 2) h))
    (Module.End.baseChangeHom ℚ⟦X⟧ Closure V (expElt (-1 / 2) h)) where
  K_mul_K' := by
    rw [← map_mul, expElt_mul_expElt]
    norm_num [expElt_zero]
  K'_mul_K := by
    rw [← map_mul, expElt_mul_expElt]
    norm_num [expElt_zero]
  K_mul_E := by
    rw [← map_mul, expElt_mul_eq_smul t.h_mul_e, map_smul, map_mul, algebra_compatible_smul Closure]
    rw [← zpow_natCast closureUnit, closureUnit_zpow]
    norm_num
  K_mul_F := by
    rw [← map_mul, expElt_mul_eq_smul t.h_mul_f, map_smul, map_mul, algebra_compatible_smul Closure]
    rw [← zpow_natCast closureUnit, ← zpow_neg, closureUnit_zpow]
    norm_num
  E_mul_F := by
    have hne : algebraMap ℚ⟦X⟧ Closure vDiff ≠ 0 :=
      (map_ne_zero_iff _ algebraMap_closure_injective).2 UhRibbon.vDiff_ne_zero
    have key := congrArg (Module.End.baseChangeHom ℚ⟦X⟧ Closure V) (vDiff_smul_commutator t)
    rw [map_smul, algebra_compatible_smul Closure] at key
    rw [closureUnit_sub_inv, eq_inv_smul_iff₀ hne]
    refine Eq.trans (congrArg _ ?_) (key.trans (LinearMap.baseChange_sub _ _))
    exact ((LinearMap.baseChange_sub _ _).trans
      (congrArg₂ _ (LinearMap.baseChange_mul _ _) (LinearMap.baseChange_mul _ _))).symm

/-- The parameter is not a root of unity. -/
theorem closureUnit_pow_ne_one (n : ℕ) (hn : n ≠ 0) : closureUnit ^ n ≠ 1 := fun hu => by
  have h1 := congrArg (fun u : Closureˣ => (u : Closure)) hu
  simp only [← zpow_natCast, closureUnit_zpow, Units.val_one] at h1
  rw [← map_one (algebraMap ℚ⟦X⟧ Closure)] at h1
  have h2 := congrArg (coeff 1) (algebraMap_closure_injective h1)
  rw [coeff_rescale, coeff_exp, coeff_one] at h2
  simp [hn] at h2

/-- **The Cartan element of a module of finite rank is diagonalisable with integral weights**: it is
annihilated by a product of distinct factors `T - m`. -/
theorem exists_aeval_eq_zero (t : IsTriple e f h) : ∃ S : Finset ℤ,
    Polynomial.aeval h (∏ m ∈ S, (Polynomial.X - Polynomial.C (C (m : ℚ) : ℚ⟦X⟧))) = 0 := by
  have hfaith : FaithfulSMul ℚ⟦X⟧ Closure :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 algebraMap_closure_injective
  have h2 : (2 : Closure) ≠ 0 := fun h0 => by
    have h1 : algebraMap ℚ⟦X⟧ Closure (C 2) = 0 := by rw [map_ofNat, map_ofNat, h0]
    rw [← map_zero (algebraMap ℚ⟦X⟧ Closure)] at h1
    simpa using congrArg constantCoeff (algebraMap_closure_injective h1)
  obtain ⟨S, hS⟩ := exists_aeval_sq_eq_zero h2 closureUnit_pow_ne_one (isQuantumSl2Triple t)
  refine ⟨S, ?_⟩
  obtain ⟨g, -, hg⟩ := exists_aeval_expElt_eq h S
  have e1 : Polynomial.aeval (expElt 1 h)
      (∏ m ∈ S, (Polynomial.X - Polynomial.C (rescale (m : ℚ) (exp ℚ)))) = 0 := by
    have hinj : Function.Injective (Module.End.baseChangeHom ℚ⟦X⟧ Closure V) :=
      LinearMap.baseChangeHom_injective ℚ⟦X⟧ V Closure
    have hK : Module.End.baseChangeHom ℚ⟦X⟧ Closure V (expElt (1 / 2) h) *
        Module.End.baseChangeHom ℚ⟦X⟧ Closure V (expElt (1 / 2) h) =
          Module.End.baseChangeHom ℚ⟦X⟧ Closure V (expElt 1 h) := by
      rw [← map_mul, expElt_mul_expElt]
      norm_num
    have hP :
        ∏ m ∈ S, (Polynomial.X - Polynomial.C ((closureUnit ^ (2 * m) : Closureˣ) : Closure)) =
          (∏ m ∈ S, (Polynomial.X - Polynomial.C (rescale (m : ℚ) (exp ℚ)))).map
            (algebraMap ℚ⟦X⟧ Closure) := by
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, closureUnit_zpow]
      push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero]
    rw [hK, hP, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply] at hS
    exact hinj (hS.trans (map_zero _).symm)
  rw [e1, eq_comm, smul_eq_zero] at hg
  exact eq_zero_of_mul_one_add (hg.resolve_left (pow_ne_zero _ X_ne_zero))

end SharedLemmasB.HadicSlTwo

end
