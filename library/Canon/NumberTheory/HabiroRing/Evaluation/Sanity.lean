import Canon.NumberTheory.HabiroRing.Evaluation
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

noncomputable section

open Polynomial HabiroRing

namespace HabiroRing.Sanity

/-- `ev̂_α(q) = α`: every component of the image of `q` is the residue of `α`. -/
theorem formalEval_q {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    (formalEval α (toCyclotomicCompletion ℤ X)).1 n = Ideal.Quotient.mk _ α := by
  show Ideal.Quotient.mk _ (aeval α (X : ℤ[X])) = _
  rw [aeval_X]

/-- Degenerate case: at `α = 0` every `(0)_n = 1`, so `R̂_0` is the zero ring. -/
theorem evalCompletion_zero_subsingleton (R : Type*) [CommRing R] :
    Subsingleton (EvalCompletion (0 : R)) := by
  have h : ∀ n, evalIdeal (0 : R) n = ⊤ := fun n => by
    rw [evalIdeal, Ideal.span_singleton_eq_top]
    simp [qPochhammer, map_prod]
  refine ⟨fun f g => Subtype.ext (funext fun n => ?_)⟩
  have : Subsingleton (R ⧸ evalIdeal (0 : R) n) := Ideal.Quotient.subsingleton_iff.2 (h n)
  exact Subsingleton.elim _ _

/-- At `α = -1` in `ℤ`, `(-1)_2 = 0`, so `ℤ̂_{-1}` maps onto `ℤ` and `3` is not a unit there
(it would be in a `2`-adic completion). -/
theorem not_isUnit_three_evalCompletion_neg_one : ¬ IsUnit (3 : EvalCompletion (-1 : ℤ)) := by
  intro h
  have h2 : evalIdeal (-1 : ℤ) 2 = ⊥ := by
    rw [evalIdeal, Ideal.span_singleton_eq_bot]
    norm_num [qPochhammer, Finset.prod_range_succ]
  have hu := h.map
    (((RingEquiv.quotientBot ℤ).toRingHom.comp (Ideal.quotEquivOfEq h2).toRingHom).comp
      ((Pi.evalRingHom _ 2).comp (evalCompletionSubring (-1 : ℤ)).subtype))
  rw [map_ofNat, Int.isUnit_iff] at hu
  omega

/-- Test (1) of the source: `Ẑ[0]^0 = 0`. -/
theorem complexEvalCompletion_zero_subsingleton : Subsingleton (ComplexEvalCompletion 0) :=
  evalCompletion_zero_subsingleton (Algebra.adjoin ℤ {(0 : ℂ)})

/-- The coefficient ring is `ℤ[α]`, not `ℂ`: at `α = -1`, `3` is not a unit of `Ẑ[-1]^{-1}`. -/
theorem not_isUnit_three_complexEvalCompletion_neg_one :
    ¬ IsUnit (3 : ComplexEvalCompletion (-1)) := by
  intro h
  set a : Algebra.adjoin ℤ {(-1 : ℂ)} := ⟨-1, Algebra.self_mem_adjoin_singleton ℤ _⟩ with ha
  have ha2 : a ^ 2 = 1 := Subtype.ext (by simp [ha])
  have h2 : evalIdeal a 2 = ⊥ := by
    rw [evalIdeal, Ideal.span_singleton_eq_bot]
    simp [qPochhammer, Finset.prod_range_succ, ha2]
  have hu := h.map
    (((RingEquiv.quotientBot _).toRingHom.comp (Ideal.quotEquivOfEq h2).toRingHom).comp
      ((Pi.evalRingHom _ 2).comp (evalCompletionSubring a).subtype))
  rw [map_ofNat] at hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have hbot : Algebra.adjoin ℤ {(-1 : ℂ)} ≤ ⊥ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (neg_mem (one_mem _)))
  obtain ⟨k, hk⟩ := Algebra.mem_bot.1 (hbot y.2)
  have h3 : (3 : ℂ) * k = 1 := by
    have h33 : ((3 : Algebra.adjoin ℤ {(-1 : ℂ)}) : ℂ) = 3 :=
      map_ofNat (Algebra.adjoin ℤ {(-1 : ℂ)}).val 3
    have := congrArg Subtype.val hy
    rw [MulMemClass.coe_mul, h33, ← hk] at this
    simpa [eq_intCast] using this
  have h4 : (3 * k : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- Test (3) of the source: at a root of unity `ζ`, level `ord ζ` of `ev̂_ζ(x)` is the residue
of `ev_ζ(x)` (Basic's `evalRootOfUnity`). -/
theorem formalEvalComplex_rootOfUnity (ζ : CommGroup.torsion ℂˣ) (x : HabiroRing) :
    (formalEvalComplex ((ζ : ℂˣ) : ℂ) x).1 (orderOf (ζ : ℂˣ)) =
      Ideal.Quotient.mk _ (evalRootOfUnity ζ x) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 (orderOf (ζ : ℂˣ)))
  rw [formalEvalComplex, formalEval, evalRootOfUnity]
  erw [RingHom.codRestrict_apply]
  rw [RingHom.pi_apply, RingHom.comp_apply, RingHom.comp_apply, Pi.evalRingHom_apply,
    Subring.coe_subtype, RingHom.comp_apply, ← hp, Ideal.Quotient.lift_mk]
  rw [RingHom.comp_apply, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype, ← hp,
    Ideal.Quotient.lift_mk]

/-- Truncating `p` below degree `n + 1` changes `p(x)` by an element of `(x)^n` (used to discharge
the compatibility hypothesis of `AdicCompletion.evalₐ_liftRingHom`). -/
private theorem aeval_trunc_sub_mem {S : Type*} [CommRing S] (x : S) (n : ℕ) (p : ℤ[X]) :
    aeval x (PowerSeries.trunc (n + 1) (p : PowerSeries ℤ)) - aeval x p ∈
      Ideal.span {x} ^ n := by
  obtain ⟨r, hr⟩ : X ^ (n + 1) ∣ p - PowerSeries.trunc (n + 1) (p : PowerSeries ℤ) :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => by
      simp only [coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  rw [← neg_sub, ← map_sub, hr, map_mul, map_pow, aeval_X, Ideal.span_singleton_pow]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow x n.le_succ)))

/-- `h ↦ x`: the variable of `ℤ[[h]]` evaluates to `x` (level 2 of the completion). -/
theorem evalAdic_X {S : Type*} [CommRing S] (x : S) :
    AdicCompletion.evalₐ (Ideal.span {x}) 2 (evalAdic x PowerSeries.X) = Ideal.Quotient.mk _ x := by
  rw [evalAdic, AdicCompletion.evalₐ_liftRingHom]
  · show Ideal.Quotient.mk _ (aeval x (PowerSeries.trunc (2 + 1) PowerSeries.X)) = _
    rw [PowerSeries.trunc_X, aeval_X]
  · intro m n hle
    refine RingHom.ext fun φ => ?_
    simp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq, ← PowerSeries.trunc_trunc_of_le φ (Nat.succ_le_succ hle), ← neg_sub]
    exact neg_mem (aeval_trunc_sub_mem x m _)

/-- Degenerate case: if `x` is a unit, the `x`-adic completion is the zero ring (as for
`evalOhtsuki ζ` when `ord ζ` is not a prime power, where `ζ - 1` is a unit). -/
theorem evalAdic_target_subsingleton {S : Type*} [CommRing S] (x : S) (hx : IsUnit x) :
    Subsingleton (AdicCompletion (Ideal.span {x}) S) := by
  rw [Ideal.span_singleton_eq_top.mpr hx]
  refine ⟨fun a b => AdicCompletion.ext fun n => ?_⟩
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b.val n)
  rw [← hu, ← hv, Submodule.Quotient.eq]
  simp only [Ideal.top_pow, smul_eq_mul, Ideal.top_mul, Submodule.mem_top]

/-- `ev_ζ(q) = ζ`, with `q = 1 + h`: the shift `h = q - 1` is respected. -/
theorem evalOhtsuki_q (ζ : CommGroup.torsion ℂˣ) :
    AdicCompletion.evalₐ _ 2 (evalOhtsuki ζ (1 + PowerSeries.X)) =
      Ideal.Quotient.mk _ (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
        Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) := by
  rw [map_add, map_one, map_add, map_one, evalOhtsuki, evalAdic_X, ← map_one (Ideal.Quotient.mk _),
    ← map_add, add_sub_cancel]

/-- `d/dq (q) = 1`. -/
theorem derivative_q : derivative (toCyclotomicCompletion ℤ X) = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  show Ideal.Quotient.mk _ (Polynomial.hasseDeriv 1 (X : ℤ[X])) = Ideal.Quotient.mk _ 1
  rw [hasseDeriv_one', derivative_X]

/-- Reading `(1/k!)(d/dq)^k f` at level `n` from a representative at level `n (n + 1)^(k + 1)`. -/
private theorem hasseDeriv_apply_of_mk (k n : ℕ) (f : HabiroRing) (p : ℤ[X])
    (hp : f.1 (n * (n + 1) ^ (k + 1)) = Ideal.Quotient.mk _ p) :
    (hasseDeriv k f).1 n = Ideal.Quotient.mk _ (Polynomial.hasseDeriv k p) := by
  simp only [HabiroRing.hasseDeriv, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hp]
  rfl

/-- `(1/2!)(d/dq)² (q²) = 1`, not `2`: the higher derivations carry the factor `1/k!`. -/
theorem hasseDeriv_two_q_sq : hasseDeriv 2 (toCyclotomicCompletion ℤ (X ^ 2)) = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  rw [hasseDeriv_apply_of_mk 2 n (toCyclotomicCompletion ℤ (X ^ 2)) ((X : ℤ[X]) ^ 2) rfl,
    ← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
  simp

/-- Degenerate case `k = 0`: `(1/0!)(d/dq)^0` is the identity. -/
theorem hasseDeriv_zero_apply (f : HabiroRing) : hasseDeriv 0 f = f := by
  refine Subtype.ext (funext fun n => ?_)
  have hle : n ≤ n * (n + 1) ^ (0 + 1) := by
    simp only [zero_add, pow_one]; exact Nat.le_mul_of_pos_right n (by omega)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (n * (n + 1) ^ (0 + 1)))
  have hf : f.1 n = Ideal.Quotient.mk _ p := by rw [← f.2 n _ hle, ← hp]; rfl
  rw [hasseDeriv_apply_of_mk 0 n f p hp.symm, hasseDeriv_zero', hf]

/-- If `a - b` is a unit, `(q - a)` and `(q - b)` are coprime and the ring is zero. -/
theorem twoPointCompletion_subsingleton {A : Type*} [CommRing A] (a b : A) (h : IsUnit (a - b)) :
    Subsingleton (TwoPointCompletion a b) := by
  have hc : IsCoprime (X - C a) (X - C b) := by
    refine ⟨-C (↑h.unit⁻¹ : A), C (↑h.unit⁻¹ : A), ?_⟩
    have hw : (↑h.unit⁻¹ : A) * (a - b) = 1 := h.val_inv_mul
    calc -C (↑h.unit⁻¹ : A) * (X - C a) + C (↑h.unit⁻¹ : A) * (X - C b)
        = C ((↑h.unit⁻¹ : A) * (a - b)) := by simp only [C_mul, C_sub]; ring
      _ = 1 := by rw [hw, C_1]
  have htop : ∀ ij, twoPointIdeal a b ij = ⊤ := by
    rintro ⟨i, j⟩
    obtain ⟨u, v, huv⟩ := hc.pow (m := i) (n := j)
    rw [twoPointIdeal, Ideal.eq_top_iff_one, ← huv]
    exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ u (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ v (Ideal.mem_span_singleton_self _)))
  refine ⟨fun f g => Subtype.ext (funext fun ij => ?_)⟩
  have : Subsingleton (A[X] ⧸ twoPointIdeal a b ij) := Ideal.Quotient.subsingleton_iff.2 (htop ij)
  exact Subsingleton.elim _ _

/-- For `a = b = 0` over `ℤ` the ring is not zero (its `(1, 1)` component is `ℤ[q]/(q) ≅ ℤ`). -/
theorem twoPointCompletion_zero_zero_nontrivial : (1 : TwoPointCompletion (0 : ℤ) 0) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : TwoPointCompletion (0 : ℤ) 0 => f.1 (1, 1)) h
  simp only [OneMemClass.coe_one, ZeroMemClass.coe_zero, Pi.one_apply, Pi.zero_apply] at h1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem] at h1
  simp only [twoPointIdeal, map_zero, sub_zero, pow_one, sup_idem] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
  simpa using congrArg (eval 0) hc

/-- `q - a` vanishes in every component `(1, j)`: it is topologically nilpotent in `R_{a,b}`. -/
theorem toTwoPointCompletion_X_sub_C {A : Type*} [CommRing A] (a b : A) (j : ℕ) :
    (toTwoPointCompletion a b (X - C a)).1 (1, j) = 0 := by
  show Ideal.Quotient.mk _ (X - C a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_left (Ideal.subset_span (by simp))

/-- The two Taylor expansions send their variables to `q - a` and `q - b`, so inside `R_{a,b}`
they are related by the re-expansion `(q - a) = (q - b) + (b - a)`. -/
theorem twoPointExpansion_X {A : Type*} [CommRing A] (a b : A) :
    twoPointExpansionFst a b PowerSeries.X = toTwoPointCompletion a b (X - C a) ∧
      twoPointExpansionSnd a b PowerSeries.X = toTwoPointCompletion a b (X - C b) ∧
        twoPointExpansionFst a b PowerSeries.X =
          twoPointExpansionSnd a b PowerSeries.X + toTwoPointCompletion a b (C (b - a)) := by
  have hX (y : A[X]) (i : ℕ) :
      aeval y (PowerSeries.trunc i (PowerSeries.X : PowerSeries A)) - y ∈ Ideal.span {y ^ i} := by
    rcases i with _ | _ | i
    · rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
    · have h0 : PowerSeries.trunc 1 (PowerSeries.X : PowerSeries A) = 0 := by
        ext d
        simp only [PowerSeries.coeff_trunc, PowerSeries.coeff_X, coeff_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [h0, map_zero, zero_sub, pow_one]
      exact neg_mem (Ideal.mem_span_singleton_self _)
    · rw [PowerSeries.trunc_X, aeval_X, sub_self]; exact zero_mem _
  have h1 : twoPointExpansionFst a b PowerSeries.X = toTwoPointCompletion a b (X - C a) :=
    Subtype.ext <| funext fun ij => by
      show Ideal.Quotient.mk _ (aeval (X - C a) (PowerSeries.trunc ij.1 PowerSeries.X)) =
        Ideal.Quotient.mk _ (X - C a)
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_sup_left (hX _ _)
  have h2 : twoPointExpansionSnd a b PowerSeries.X = toTwoPointCompletion a b (X - C b) :=
    Subtype.ext <| funext fun ij => by
      show Ideal.Quotient.mk _ (aeval (X - C b) (PowerSeries.trunc ij.2 PowerSeries.X)) =
        Ideal.Quotient.mk _ (X - C b)
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_sup_right (hX _ _)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, ← map_add, C_sub]
  congr 1
  ring

/-- The Taylor expansion at `a` sends its variable to `q - a`, not to `a - q`: over `ℤ` at
`a = b = 0` the variable goes to `q`; the opposite sign convention would send it to `-q`, which
differs from `q` at level `(2, 2)`, i.e. in `ℤ[q]/(q²)` (over `ℤ/2` the two conventions agree).
Catalogue: qt-con-the-ring-r-containing-two-taylor-expansions. -/
theorem twoPointExpansionFst_X_zero :
    twoPointExpansionFst (0 : ℤ) 0 PowerSeries.X = toTwoPointCompletion 0 0 X := by
  rw [(twoPointExpansion_X (0 : ℤ) 0).1, map_zero, sub_zero]

/-- Divisibility in `Ẑ[q]` between images of polynomials descends to `ℤ[q]` once the divisor
divides some `(q)_N`. -/
private theorem dvd_of_toCyclotomicCompletion_dvd {a b : ℤ[X]} {N : ℕ} (ha : a ∣ qPochhammer ℤ N)
    (h : toCyclotomicCompletion ℤ a ∣ toCyclotomicCompletion ℤ b) : a ∣ b := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (g.1 N)
  have h1 := congrArg (fun f : HabiroRing => f.1 N) hg
  change Ideal.Quotient.mk _ b = Ideal.Quotient.mk _ a * g.1 N at h1
  rw [← hc, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  have h2 := dvd_add (ha.trans h1) (dvd_mul_right a c)
  rwa [sub_add_cancel] at h2

/-- Degenerate case: `ord_n 0 = ∞`. -/
theorem ord_zero (n : ℕ) : ord n 0 = ⊤ := emultiplicity_zero _

/-- `ord_1 (1 - q) = 1`: `Φ_1 = q - 1` divides `1 - q` exactly once. -/
theorem ord_one_one_sub_q : ord 1 (toCyclotomicCompletion ℤ (1 - X)) = 1 := by
  rw [ord, cyclotomic_one]
  show emultiplicity _ _ = ((1 : ℕ) : ℕ∞)
  rw [emultiplicity_eq_coe]
  refine ⟨by rw [pow_one]; exact map_dvd _ ⟨-1, by ring⟩, fun h => ?_⟩
  rw [← map_pow] at h
  obtain ⟨c, hc⟩ := dvd_of_toCyclotomicCompletion_dvd (N := 2)
    ⟨1 + X, by simp only [qPochhammer, Finset.prod_range_succ, Finset.prod_range_zero]; ring⟩ h
  have hne : (X - 1 : ℤ[X]) ≠ 0 := fun h0 => by simpa using congrArg (eval 0) h0
  have h3 : (X - 1 : ℤ[X]) * ((X - 1) * c) = (X - 1) * (-1) := by linear_combination -hc
  simpa using congrArg (eval 1) (mul_left_cancel₀ hne h3)

/-- `ord_2 (1 + q) = 1`: `Φ_2 = q + 1` divides `1 + q` exactly once. -/
theorem ord_two_one_add_q : ord 2 (toCyclotomicCompletion ℤ (1 + X)) = 1 := by
  rw [ord, cyclotomic_two]
  show emultiplicity _ _ = ((1 : ℕ) : ℕ∞)
  rw [emultiplicity_eq_coe]
  refine ⟨by rw [pow_one]; exact map_dvd _ ⟨1, by ring⟩, fun h => ?_⟩
  rw [← map_pow] at h
  obtain ⟨c, hc⟩ := dvd_of_toCyclotomicCompletion_dvd (N := 4)
    ⟨(1 - X) ^ 3 * (1 - X ^ 3) * (1 + X ^ 2), by
      simp only [qPochhammer, Finset.prod_range_succ, Finset.prod_range_zero]; ring⟩ h
  have hne : (X + 1 : ℤ[X]) ≠ 0 := fun h0 => by simpa using congrArg (eval 0) h0
  have h3 : (X + 1 : ℤ[X]) * ((X + 1) * c) = (X + 1) * 1 := by linear_combination -hc
  simpa using congrArg (eval (-1)) (mul_left_cancel₀ hne h3)

section FormalEvaluation

variable {R : Type*} [CommRing R]

/-- Level by level, `ev̂_α` is the map `ℤ[q]/((q)_n) → R/((α)_n)` induced by `ev_α`: on an element
whose residue modulo `(q)_n` is that of the polynomial `p`, level `n` of the value is the residue
of `p(α)`. -/
theorem formalEval_apply_of_mk (α : R) (n : ℕ) (f : HabiroRing) (p : ℤ[X])
    (h : f.1 n = Ideal.Quotient.mk _ p) :
    (formalEval α f).1 n = Ideal.Quotient.mk _ (aeval α p) := by
  rw [formalEval]
  erw [RingHom.codRestrict_apply]
  rw [RingHom.pi_apply, RingHom.comp_apply, RingHom.comp_apply, Pi.evalRingHom_apply,
    Subring.coe_subtype, h, Ideal.Quotient.lift_mk]
  rfl

/-- On polynomials, `ev̂_α` is `ev_α` followed by the residues modulo the `(α)_n`. -/
theorem formalEval_toCyclotomicCompletion (α : R) (p : ℤ[X]) (n : ℕ) :
    (formalEval α (toCyclotomicCompletion ℤ p)).1 n = Ideal.Quotient.mk _ (aeval α p) :=
  formalEval_apply_of_mk α n _ p rfl

/-- Level `1` of `R̂_α` is `R/(1 - α)`: the value of a polynomial vanishes there exactly when
`1 - α` divides `p(α)`. -/
theorem formalEval_apply_one_eq_zero_iff (α : R) (p : ℤ[X]) :
    (formalEval α (toCyclotomicCompletion ℤ p)).1 1 = 0 ↔ 1 - α ∣ aeval α p := by
  rw [formalEval_toCyclotomicCompletion, Ideal.Quotient.eq_zero_iff_mem, evalIdeal,
    Ideal.mem_span_singleton]
  simp [qPochhammer]

/-- Level `2` of `R̂_α` is `R/((1 - α)(1 - α²))`. -/
theorem formalEval_apply_two_eq_zero_iff (α : R) (p : ℤ[X]) :
    (formalEval α (toCyclotomicCompletion ℤ p)).1 2 = 0 ↔
      (1 - α) * (1 - α ^ 2) ∣ aeval α p := by
  rw [formalEval_toCyclotomicCompletion, Ideal.Quotient.eq_zero_iff_mem, evalIdeal,
    Ideal.mem_span_singleton]
  simp [qPochhammer, Finset.prod_range_succ]

/-- `ev̂_α` carries `(q)_n` into `(α)_n`: level `n` of the value of `(q)_n` vanishes. -/
theorem formalEval_qPochhammer_apply (α : R) (n : ℕ) :
    (formalEval α (toCyclotomicCompletion ℤ (qPochhammer ℤ n))).1 n = 0 := by
  rw [formalEval_toCyclotomicCompletion, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem aeval_one_qPochhammer (k : ℕ) :
    aeval (1 : ℤ) (qPochhammer ℤ k) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [qPochhammer]
  · rw [if_neg (Nat.succ_ne_zero k), qPochhammer, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos k)) (by simp)

private theorem aeval_neg_one_qPochhammer (k : ℕ) :
    aeval (-1 : ℤ) (qPochhammer ℤ k) = if k = 0 then 1 else if k = 1 then 2 else 0 := by
  rcases k with _ | _ | k
  · simp [qPochhammer]
  · norm_num [qPochhammer]
  · rw [if_neg (by omega), if_neg (by omega), qPochhammer, map_prod]
    exact Finset.prod_eq_zero (i := 1) (Finset.mem_range.2 (by omega)) (by norm_num)

/-- At `α = 1` in `ℤ` one has `(1)_n = 0` for `n ≥ 1`, so `ℤ̂_1 = ℤ` and `ev̂_1` is the
evaluation at `q = 1`: two polynomials have the same formal value at `1` exactly when their
values at `1` agree. -/
theorem formalEval_one_toCyclotomicCompletion_eq_iff (p r : ℤ[X]) :
    formalEval (1 : ℤ) (toCyclotomicCompletion ℤ p) =
      formalEval (1 : ℤ) (toCyclotomicCompletion ℤ r) ↔ p.eval 1 = r.eval 1 := by
  constructor
  · intro h
    have h1 := congrArg (fun f : EvalCompletion (1 : ℤ) => f.1 1) h
    simp only [formalEval_toCyclotomicCompletion] at h1
    rw [Ideal.Quotient.eq, evalIdeal, aeval_one_qPochhammer, if_neg one_ne_zero,
      Ideal.mem_span_singleton, zero_dvd_iff, sub_eq_zero] at h1
    simpa [coe_aeval_eq_eval] using h1
  · intro h
    refine Subtype.ext (funext fun n => ?_)
    rw [formalEval_toCyclotomicCompletion, formalEval_toCyclotomicCompletion, coe_aeval_eq_eval,
      h]

/-- Kontsevich's series `F = ∑ₙ (q)ₙ`, an element of the Habiro ring that is not a polynomial:
its residue modulo `(q)_n` is that of the partial sum `∑_{k<n} (q)_k`. -/
def kontsevich : HabiroRing :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n})
    (∑ k ∈ Finset.range n, qPochhammer ℤ k), fun m n h => by
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_Ico_eq_sub _ h]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Ideal.mem_span_singleton]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.range_subset_range.2 (Finset.mem_Ico.1 hk).1)⟩

/-- The formal value of Kontsevich's series at any `α`: level `n` is the residue of the partial
sum `∑_{k<n} (α)_k`. -/
theorem formalEval_kontsevich_apply (α : R) (n : ℕ) :
    (formalEval α kontsevich).1 n =
      Ideal.Quotient.mk _ (∑ k ∈ Finset.range n, aeval α (qPochhammer ℤ k)) := by
  rw [formalEval_apply_of_mk α n kontsevich _ rfl, map_sum]

/-- Beyond polynomials, at a root of unity: `F(1) = 1` for Kontsevich's series `F = ∑ₙ (q)ₙ`,
every term after the first vanishing at `q = 1`. -/
theorem formalEval_one_kontsevich : formalEval (1 : ℤ) kontsevich = 1 := by
  refine Subtype.ext (funext fun n => ?_)
  rw [formalEval_kontsevich_apply]
  show _ = Ideal.Quotient.mk (evalIdeal (1 : ℤ) n) 1
  rw [Ideal.Quotient.eq, evalIdeal, Ideal.mem_span_singleton]
  simp only [aeval_one_qPochhammer]
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero (fun k _ => if_neg (Nat.succ_ne_zero k))]
    simp

/-- `F(-1) = 3` for Kontsevich's series: `(−1)_0 + (−1)_1 = 1 + 2` and `(−1)_k = 0` for `k ≥ 2`;
and `3 ≠ 1` in `ℤ̂_{-1}` (whose level `2` is `ℤ`), so the target is not a zero ring. -/
theorem formalEval_neg_one_kontsevich :
    formalEval (-1 : ℤ) kontsevich = 3 ∧ formalEval (-1 : ℤ) kontsevich ≠ 1 := by
  have h3 : formalEval (-1 : ℤ) kontsevich = 3 := by
    refine Subtype.ext (funext fun n => ?_)
    rw [formalEval_kontsevich_apply]
    show _ = Ideal.Quotient.mk (evalIdeal (-1 : ℤ) n) 3
    rw [Ideal.Quotient.eq, evalIdeal, Ideal.mem_span_singleton]
    simp only [aeval_neg_one_qPochhammer]
    rcases n with _ | _ | n
    · simp
    · norm_num
    · rw [Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero (fun k _ => by rw [if_neg (by omega), if_neg (by omega)])]
      norm_num
  refine ⟨h3, fun h1 => ?_⟩
  have h := congrArg (fun f : EvalCompletion (-1 : ℤ) => f.1 2) (h3.symm.trans h1)
  have h' : Ideal.Quotient.mk (evalIdeal (-1 : ℤ) 2) 3 = Ideal.Quotient.mk _ 1 := h
  rw [Ideal.Quotient.eq, evalIdeal, aeval_neg_one_qPochhammer, Ideal.mem_span_singleton] at h'
  norm_num at h'

/-- The inverse limit is taken over all levels: at `α = 2` the element `3 = -(2)_2` dies at level
`2`, where `ℤ/((2)_2) = ℤ/3`, but not in `ℤ̂_2`, since `(2)_3 = -21` does not divide `3`. -/
theorem formalEval_two_three :
    (formalEval (2 : ℤ) (toCyclotomicCompletion ℤ (C 3))).1 2 = 0 ∧
      formalEval (2 : ℤ) (toCyclotomicCompletion ℤ (C 3)) ≠ 0 := by
  have hq2 : aeval (2 : ℤ) (qPochhammer ℤ 2) = 3 := by
    norm_num [qPochhammer, Finset.prod_range_succ]
  have hq3 : aeval (2 : ℤ) (qPochhammer ℤ 3) = -21 := by
    norm_num [qPochhammer, Finset.prod_range_succ]
  refine ⟨?_, fun h => ?_⟩
  · rw [formalEval_toCyclotomicCompletion, Ideal.Quotient.eq_zero_iff_mem, evalIdeal, hq2,
      Ideal.mem_span_singleton]
    simp
  · have h3 := congrArg (fun f : EvalCompletion (2 : ℤ) => f.1 3) h
    have h3' : (formalEval (2 : ℤ) (toCyclotomicCompletion ℤ (C 3))).1 3 = 0 := h3
    rw [formalEval_toCyclotomicCompletion, Ideal.Quotient.eq_zero_iff_mem, evalIdeal, hq3,
      Ideal.mem_span_singleton] at h3'
    rw [aeval_C] at h3'
    have h3'' : (-21 : ℤ) ∣ 3 := h3'
    exact absurd h3'' (by decide)

end FormalEvaluation

section DividedDerivations

/-- Every element is represented by one polynomial at a given level and at all lower ones. -/
private theorem exists_rep (f : HabiroRing) (N : ℕ) :
    ∃ p : ℤ[X], ∀ m ≤ N, f.1 m = Ideal.Quotient.mk _ p := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 N)
  exact ⟨p, fun m hm => by rw [← f.2 m N hm, ← hp]; rfl⟩

/-- On polynomials the divided derivation is the divided derivative `(1/k!) d^k/dq^k` of `ℤ[q]`. -/
theorem hasseDeriv_toCyclotomicCompletion (k : ℕ) (p : ℤ[X]) :
    hasseDeriv k (toCyclotomicCompletion ℤ p) =
      toCyclotomicCompletion ℤ (Polynomial.hasseDeriv k p) :=
  Subtype.ext (funext fun n => hasseDeriv_apply_of_mk k n (toCyclotomicCompletion ℤ p) p rfl)

/-- Continuity: the residue of `(1/k!)(d/dq)^k f` modulo `(q)_n` only depends on the residue of
`f` modulo `(q)_N` for `N = n (n + 1)^(k + 1)`. -/
theorem hasseDeriv_apply_congr (k n : ℕ) (f g : HabiroRing)
    (h : f.1 (n * (n + 1) ^ (k + 1)) = g.1 (n * (n + 1) ^ (k + 1))) :
    (hasseDeriv k f).1 n = (hasseDeriv k g).1 n := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (f.1 (n * (n + 1) ^ (k + 1)))
  rw [hasseDeriv_apply_of_mk k n f p hp.symm, hasseDeriv_apply_of_mk k n g p (h ▸ hp.symm)]

/-- `(1/k!)(d/dq)^k qⁿ = (n choose k) q^(n - k)`. -/
theorem hasseDeriv_q_pow (k n : ℕ) :
    hasseDeriv k (toCyclotomicCompletion ℤ (X ^ n)) =
      n.choose k • toCyclotomicCompletion ℤ (X ^ (n - k)) := by
  rw [hasseDeriv_toCyclotomicCompletion, ← monomial_one_right_eq_X_pow, hasseDeriv_monomial,
    ← map_nsmul, ← monomial_one_right_eq_X_pow]
  congr 1
  rw [mul_one, smul_monomial, nsmul_eq_mul, mul_one]

/-- The higher Leibniz rule. -/
theorem hasseDeriv_mul (k : ℕ) (f g : HabiroRing) :
    hasseDeriv k (f * g) =
      ∑ ij ∈ Finset.antidiagonal k, hasseDeriv ij.1 f * hasseDeriv ij.2 g := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨p, hp⟩ := exists_rep f (n * (n + 1) ^ (k + 1))
  obtain ⟨r, hr⟩ := exists_rep g (n * (n + 1) ^ (k + 1))
  have hle : ∀ i ≤ k, n * (n + 1) ^ (i + 1) ≤ n * (n + 1) ^ (k + 1) := fun i hi =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hfg : (f * g).1 (n * (n + 1) ^ (k + 1)) = Ideal.Quotient.mk _ (p * r) := by
    rw [map_mul, ← hp _ le_rfl, ← hr _ le_rfl]
    rfl
  rw [hasseDeriv_apply_of_mk k n (f * g) (p * r) hfg, Polynomial.hasseDeriv_mul, map_sum]
  have hsum : (∑ ij ∈ Finset.antidiagonal k, hasseDeriv ij.1 f * hasseDeriv ij.2 g).1 n =
      ∑ ij ∈ Finset.antidiagonal k, (hasseDeriv ij.1 f * hasseDeriv ij.2 g).1 n := by
    rw [← Subring.coe_subtype, map_sum, Finset.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h12 : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
  have h1 : ij.1 ≤ k := by omega
  have h2 : ij.2 ≤ k := by omega
  rw [map_mul]
  change _ = (hasseDeriv ij.1 f).1 n * (hasseDeriv ij.2 g).1 n
  rw [hasseDeriv_apply_of_mk ij.1 n f p (hp _ (hle _ h1)),
    hasseDeriv_apply_of_mk ij.2 n g r (hr _ (hle _ h2))]

/-- The composition rule
`(1/k!)(d/dq)^k ∘ (1/l!)(d/dq)^l = (k + l choose k) (1/(k + l)!)(d/dq)^(k + l)`. -/
theorem hasseDeriv_hasseDeriv (k l : ℕ) (f : HabiroRing) :
    hasseDeriv k (hasseDeriv l f) = (k + l).choose k • hasseDeriv (k + l) f := by
  refine Subtype.ext (funext fun n => ?_)
  set M := n * (n + 1) ^ (k + 1) with hM
  obtain ⟨p, hp⟩ := exists_rep f (max (M * (M + 1) ^ (l + 1)) (n * (n + 1) ^ (k + l + 1)))
  have h1 : (hasseDeriv l f).1 M = Ideal.Quotient.mk _ (Polynomial.hasseDeriv l p) :=
    hasseDeriv_apply_of_mk l M f p (hp _ (le_max_left _ _))
  have h2 : (hasseDeriv (k + l) f).1 n = Ideal.Quotient.mk _ (Polynomial.hasseDeriv (k + l) p) :=
    hasseDeriv_apply_of_mk (k + l) n f p (hp _ (le_max_right _ _))
  rw [hasseDeriv_apply_of_mk k n (hasseDeriv l f) _ h1]
  change _ = (k + l).choose k • (hasseDeriv (k + l) f).1 n
  rw [h2, ← map_nsmul]
  congr 1
  have := DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R := ℤ) k l) p
  simpa using this

/-- The first divided derivation is the derivation `d/dq`. -/
theorem hasseDeriv_one_apply (f : HabiroRing) : hasseDeriv 1 f = derivative f := rfl

/-- On polynomials `d/dq` is the formal derivative of `ℤ[q]`. -/
theorem derivative_toCyclotomicCompletion (p : ℤ[X]) :
    derivative (toCyclotomicCompletion ℤ p) =
      toCyclotomicCompletion ℤ (Polynomial.derivative p) := by
  rw [← hasseDeriv_one_apply, hasseDeriv_toCyclotomicCompletion, hasseDeriv_one']

/-- The defining property: `k!` times the `k`-th divided derivation is `(d/dq)^k`. -/
theorem factorial_smul_hasseDeriv (k : ℕ) (f : HabiroRing) :
    k.factorial • hasseDeriv k f = (⇑derivative)^[k] f := by
  induction k with
  | zero => rw [Nat.factorial_zero, one_smul, hasseDeriv_zero_apply, Function.iterate_zero, id]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, map_nsmul, ← hasseDeriv_one_apply,
      hasseDeriv_hasseDeriv, smul_smul, add_comm 1 k, Nat.choose_one_right,
      Nat.factorial_succ, mul_comm]

/-- `(q)_n` is `±` a monic polynomial, so `ℤ[q]/((q)_n)` has no `ℤ`-torsion. -/
private theorem qPochhammer_dvd_of_dvd_nsmul (n m : ℕ) (hm : m ≠ 0) (p : ℤ[X])
    (h : qPochhammer ℤ n ∣ m • p) : qPochhammer ℤ n ∣ p := by
  have hQ : (∏ i ∈ Finset.range n, ((X : ℤ[X]) ^ (i + 1) - 1)).Monic :=
    monic_prod_of_monic _ _ fun i _ => by
      have := monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero i)
      rwa [C_1] at this
  have hassoc : qPochhammer ℤ n =
      (-1) ^ n * ∏ i ∈ Finset.range n, ((X : ℤ[X]) ^ (i + 1) - 1) := by
    have hc : ((-1 : ℤ[X])) ^ n = ∏ _i ∈ Finset.range n, (-1 : ℤ[X]) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [qPochhammer, hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hu : IsUnit ((-1 : ℤ[X]) ^ n) := (isUnit_one.neg).pow n
  rw [hassoc, hu.mul_left_dvd] at h ⊢
  rw [← modByMonic_eq_zero_iff_dvd hQ] at h ⊢
  rw [← Nat.cast_smul_eq_nsmul ℤ, smul_modByMonic] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm)

/-- The Habiro ring has no `ℤ`-torsion: division by a nonzero integer is unambiguous. -/
theorem eq_of_nsmul_eq_nsmul (m : ℕ) (hm : m ≠ 0) (x y : HabiroRing) (h : m • x = m • y) :
    x = y := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.1 n)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y.1 n)
  have h1 : m • x.1 n = m • y.1 n := congrArg (fun z : HabiroRing => z.1 n) h
  rw [← hp, ← hr, ← map_nsmul, ← map_nsmul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    ← smul_sub] at h1
  rw [← hp, ← hr, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact qPochhammer_dvd_of_dvd_nsmul n m hm _ h1

/-- Division by `k!` makes sense: the `k`-th divided derivation of `f` is the only element whose
`k!`-fold multiple is `(d/dq)^k f`. -/
theorem eq_hasseDeriv_of_factorial_smul (k : ℕ) (f g : HabiroRing)
    (h : k.factorial • g = (⇑derivative)^[k] f) : g = hasseDeriv k f :=
  eq_of_nsmul_eq_nsmul k.factorial (Nat.factorial_ne_zero k) _ _
    (h.trans (factorial_smul_hasseDeriv k f).symm)

/-- Beyond polynomials: Kontsevich's series `F = ∑ₙ (q)ₙ` lies in the Habiro ring, and the
residue of `dF/dq` modulo `(q)_1 = 1 - q` is `-1`, that is `F'(1) = -1`: only the term `(q)_1`
contributes, the later ones vanishing to second order at `q = 1`. -/
theorem derivative_kontsevich_apply_one :
    ∃ F : HabiroRing,
      (∀ n, F.1 n = (toCyclotomicCompletion ℤ (∑ k ∈ Finset.range n, qPochhammer ℤ k)).1 n) ∧
      (derivative F).1 1 = -1 := by
  refine ⟨⟨fun n => Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n})
    (∑ k ∈ Finset.range n, qPochhammer ℤ k), fun m n h => ?_⟩, fun n => rfl, ?_⟩
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← Finset.sum_Ico_eq_sub _ h]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Ideal.mem_span_singleton]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.range_subset_range.2 (Finset.mem_Ico.1 hk).1)
  · rw [← hasseDeriv_one_apply]
    refine (hasseDeriv_apply_of_mk 1 1 _ _ rfl).trans ?_
    rw [hasseDeriv_one', ← map_one (Ideal.Quotient.mk _), ← map_neg, Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    have hS : ∑ k ∈ Finset.range (1 * (1 + 1) ^ (1 + 1)), qPochhammer ℤ k =
        4 - 3 * X - 2 * X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 - X ^ 6 := by
      simp only [show 1 * (1 + 1) ^ (1 + 1) = 4 from rfl, qPochhammer, Finset.sum_range_succ,
        Finset.prod_range_succ, Finset.sum_range_zero, Finset.prod_range_zero]
      ring
    have h1 : qPochhammer ℤ 1 = 1 - X := by
      simp only [qPochhammer, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_add,
        pow_one]
    rw [hS, h1]
    refine ⟨6 * X ^ 4 + X ^ 3 - 3 * X ^ 2 - 6 * X - 2, ?_⟩
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat]
    norm_num
    ring

/-- `(q)_n` divides every product of `n` consecutive factors `(1 - q^(m+1)) ⋯ (1 - q^(m+n))`. -/
private theorem qPochhammer_dvd_prod_shift (n : ℕ) :
    ∀ m : ℕ, qPochhammer ℤ n ∣ ∏ i ∈ Finset.range n, (1 - X ^ (m + i + 1) : ℤ[X]) := by
  induction n with
  | zero => intro m; simp [qPochhammer]
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      refine dvd_of_eq ?_
      simp only [qPochhammer, zero_add]
    | succ m ihm =>
      have hstep : ∏ i ∈ Finset.range (n + 1), (1 - X ^ (m + 1 + i + 1) : ℤ[X]) =
          ∏ i ∈ Finset.range (n + 1), (1 - X ^ (m + i + 1) : ℤ[X]) +
            (∏ i ∈ Finset.range n, (1 - X ^ (m + 1 + i + 1) : ℤ[X])) *
              (X ^ (m + 1) * (1 - X ^ (n + 1))) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun i => (1 - X ^ (m + i + 1) : ℤ[X]))]
        have e : ∀ i, (1 - X ^ (m + (i + 1) + 1) : ℤ[X]) = 1 - X ^ (m + 1 + i + 1) := fun i => by
          rw [show m + (i + 1) + 1 = m + 1 + i + 1 by omega]
        simp only [e]
        rw [show m + 1 + n + 1 = (m + 1) + (n + 1) by omega, pow_add]
        ring
      rw [hstep]
      refine dvd_add ihm ?_
      have hq : qPochhammer ℤ (n + 1) = qPochhammer ℤ n * (1 - X ^ (n + 1)) := by
        simp only [qPochhammer, Finset.prod_range_succ]
      rw [hq]
      exact mul_dvd_mul (ih (m + 1)) (Dvd.intro_left _ rfl)

/-- The derivative of `(q)_{2n}` lies in `(q)_n ℤ[q]`. -/
private theorem qPochhammer_dvd_derivative (n : ℕ) :
    qPochhammer ℤ n ∣ Polynomial.derivative (qPochhammer ℤ (2 * n)) := by
  have hsplit : qPochhammer ℤ (2 * n) =
      qPochhammer ℤ n * ∏ i ∈ Finset.range n, (1 - X ^ (n + i + 1) : ℤ[X]) := by
    simp only [qPochhammer, two_mul, Finset.prod_range_add]
  rw [hsplit, derivative_mul]
  exact dvd_add (Dvd.dvd.mul_left (qPochhammer_dvd_prod_shift n n) _) (dvd_mul_right _ _)

/-- The source's reason for the continuity of `d/dq`: the derivative of `(q)_{2n}` is `(q)_n`
times a polynomial. -/
theorem derivative_qPochhammer_two_mul (n : ℕ) :
    ∃ c : ℤ[X], derivative (toCyclotomicCompletion ℤ (qPochhammer ℤ (2 * n))) =
      toCyclotomicCompletion ℤ (qPochhammer ℤ n * c) := by
  obtain ⟨c, hc⟩ := qPochhammer_dvd_derivative n
  exact ⟨c, by rw [derivative_toCyclotomicCompletion, hc]⟩

/-- Continuity with the source's bound: the residue of `df/dq` modulo `(q)_n` only depends on the
residue of `f` modulo `(q)_{2n}`. -/
theorem derivative_apply_congr (n : ℕ) (f g : HabiroRing) (h : f.1 (2 * n) = g.1 (2 * n)) :
    (derivative f).1 n = (derivative g).1 n := by
  obtain ⟨p, hp⟩ := exists_rep f (max (n * (n + 1) ^ (1 + 1)) (2 * n))
  obtain ⟨r, hr⟩ := exists_rep g (max (n * (n + 1) ^ (1 + 1)) (2 * n))
  rw [← hasseDeriv_one_apply, ← hasseDeriv_one_apply,
    hasseDeriv_apply_of_mk 1 n f p (hp _ (le_max_left _ _)),
    hasseDeriv_apply_of_mk 1 n g r (hr _ (le_max_left _ _)), hasseDeriv_one', hasseDeriv_one',
    Ideal.Quotient.eq, Ideal.mem_span_singleton, ← derivative_sub]
  rw [hp _ (le_max_right _ _), hr _ (le_max_right _ _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at h
  obtain ⟨s, hs⟩ := h
  rw [hs, derivative_mul]
  refine dvd_add (Dvd.dvd.mul_right (qPochhammer_dvd_derivative n) _) (Dvd.dvd.mul_right ?_ _)
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.2 (by omega))

end DividedDerivations

end HabiroRing.Sanity
