import Canon.NumberTheory.FunctionField.ImaginaryQuadratic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

open Polynomial
open scoped Classical

namespace FunctionField.ImaginaryQuadraticSanity

/-- The polynomial `Y² - t` over `F_3(t)`. -/
abbrev sqrtTPoly : (RatFunc (ZMod 3))[X] := X ^ 2 - C RatFunc.X

/-- `Y² - t` is monic. -/
theorem sqrtTPoly_monic : sqrtTPoly.Monic := monic_X_pow_sub_C _ two_ne_zero

/-- `Y² - t` has degree `2`. -/
theorem sqrtTPoly_natDegree : sqrtTPoly.natDegree = 2 := natDegree_X_pow_sub_C

/-- `Y² - t` is irreducible over `F_3(t)`: `t` has odd degree, so it is not a square. -/
theorem sqrtTPoly_irreducible : Irreducible sqrtTPoly := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [sqrtTPoly_natDegree]; decide) ?_
  intro x hx
  have hx' : x * x = RatFunc.X := by
    simp only [sqrtTPoly, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    rw [← hx, sq]
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hx'
    exact RatFunc.X_ne_zero hx'.symm
  have h := RatFunc.intDegree_mul h0 h0
  rw [hx', RatFunc.intDegree_X] at h
  omega

instance : Fact (Irreducible sqrtTPoly) := ⟨sqrtTPoly_irreducible⟩

/-- The field `F_3(t)(√t)`. -/
abbrev SqrtT : Type := AdjoinRoot sqrtTPoly

/-- `Y² - t ≠ 0`. -/
theorem sqrtTPoly_ne_zero : sqrtTPoly ≠ 0 := sqrtTPoly_irreducible.ne_zero

/-- The power basis `1, √t` of `F_3(t)(√t)`. -/
abbrev pb : PowerBasis (RatFunc (ZMod 3)) SqrtT := AdjoinRoot.powerBasis sqrtTPoly_ne_zero

/-- The power basis has two elements. -/
theorem pb_dim : pb.dim = 2 := (AdjoinRoot.powerBasis_dim _).trans sqrtTPoly_natDegree

/-- `[F_3(t)(√t) : F_3(t)] = 2`. -/
theorem finrank_sqrtT : Module.finrank (RatFunc (ZMod 3)) SqrtT = 2 := by
  rw [pb.finrank, pb_dim]

/-- The basis `1, √t` indexed by `Fin 2`. -/
def basisSqrtT : Module.Basis (Fin 2) (RatFunc (ZMod 3)) SqrtT := pb.basis.reindex (finCongr pb_dim)

/-- The first basis vector is `1`. -/
theorem basisSqrtT_zero : basisSqrtT 0 = 1 := by
  simp only [basisSqrtT, pb, Fin.isValue, Module.Basis.coe_reindex, PowerBasis.coe_basis,
    AdjoinRoot.powerBasis_gen, finCongr_symm, Function.comp_apply, finCongr_apply, Fin.val_cast,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero]

/-- The second basis vector is `√t`. -/
theorem basisSqrtT_one : basisSqrtT 1 = AdjoinRoot.root sqrtTPoly := by
  simp only [basisSqrtT, pb, Fin.isValue, Module.Basis.coe_reindex, PowerBasis.coe_basis,
    AdjoinRoot.powerBasis_gen, finCongr_symm, Function.comp_apply, finCongr_apply, Fin.val_cast,
    Fin.coe_ofNat_eq_mod, Nat.mod_succ, pow_one]

/-- `(√t)² = t`. -/
theorem root_sq :
    AdjoinRoot.root sqrtTPoly ^ 2 = algebraMap (RatFunc (ZMod 3)) SqrtT RatFunc.X := by
  have h : AdjoinRoot.mk sqrtTPoly (X ^ 2 - C RatFunc.X) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact h

/-- `Tr(1) = 2`. -/
theorem trace_one_sqrtT : Algebra.trace (RatFunc (ZMod 3)) SqrtT 1 = 2 := by
  rw [← map_one (algebraMap (RatFunc (ZMod 3)) SqrtT), Algebra.trace_algebraMap, finrank_sqrtT,
    two_nsmul, one_add_one_eq_two]

/-- `Tr(√t) = 0`. -/
theorem trace_root : Algebra.trace (RatFunc (ZMod 3)) SqrtT (AdjoinRoot.root sqrtTPoly) = 0 := by
  have h := pb.trace_gen_eq_nextCoeff_minpoly
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root sqrtTPoly_ne_zero,
    sqrtTPoly_monic.leadingCoeff, inv_one, map_one, mul_one] at h
  rw [h, nextCoeff_of_natDegree_pos (by rw [sqrtTPoly_natDegree]; norm_num), sqrtTPoly_natDegree]
  simp only [sqrtTPoly, Nat.add_one_sub_one, coeff_sub, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
    coeff_C_succ, sub_self, neg_zero]

/-- `Tr(√t · √t) = 2t`. -/
theorem trace_root_mul_root :
    Algebra.trace (RatFunc (ZMod 3)) SqrtT (AdjoinRoot.root sqrtTPoly * AdjoinRoot.root sqrtTPoly) =
      2 * RatFunc.X := by
  rw [← sq, root_sq, Algebra.trace_algebraMap, finrank_sqrtT, two_nsmul, two_mul]

/-- `4 = 1` in `F_3(t)`. -/
theorem four_eq_one : (4 : RatFunc (ZMod 3)) = 1 := by
  have h : (4 : ZMod 3) = 1 := by decide
  have := congrArg (algebraMap (ZMod 3) (RatFunc (ZMod 3))) h
  rwa [map_ofNat, map_one] at this

/-- `disc(1, √t) = 4t = t`. -/
theorem discr_basisSqrtT : Algebra.discr (RatFunc (ZMod 3)) ⇑basisSqrtT = RatFunc.X := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basisSqrtT_zero, basisSqrtT_one,
    one_mul, mul_one]
  rw [trace_one_sqrtT, trace_root, trace_root_mul_root]
  linear_combination RatFunc.X * four_eq_one

/-- `1` and `√t` are integral over `F_3[t]`. -/
theorem isIntegralElem_basisSqrtT : ∀ i, ((algebraMap (RatFunc (ZMod 3)) SqrtT).comp
    (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)))).IsIntegralElem (basisSqrtT i) := by
  rw [Fin.forall_fin_two]
  refine ⟨⟨X - C 1, monic_X_sub_C 1, by
      rw [basisSqrtT_zero]
      simp only [AdjoinRoot.algebraMap_eq, map_one, eval₂_sub, eval₂_X, eval₂_one, sub_self]⟩,
    ⟨X ^ 2 - C X, monic_X_pow_sub_C _ two_ne_zero, ?_⟩⟩
  simp only [AdjoinRoot.algebraMap_eq, Fin.isValue, basisSqrtT_one, eval₂_sub, eval₂_X_pow, root_sq,
    eval₂_C, RingHom.coe_comp, Function.comp_apply, RatFunc.algebraMap_X, sub_self]

/-- If `p = c² t` in `F_3(t)` for a polynomial `p`, then `t ∣ p`. -/
theorem X_dvd_of_eq_sq_mul_X (p : (ZMod 3)[X]) (c : RatFunc (ZMod 3))
    (h : algebraMap _ (RatFunc (ZMod 3)) p = c ^ 2 * RatFunc.X) : X ∣ p := by
  have hd : algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) c.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr c.denom_ne_zero
  have key : p * c.denom ^ 2 = c.num ^ 2 * X := by
    apply IsFractionRing.injective (ZMod 3)[X] (RatFunc (ZMod 3))
    rw [← RatFunc.num_div_denom c, div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ hd)] at h
    simpa [RatFunc.algebraMap_X] using h
  have hX := Polynomial.prime_X (R := ZMod 3)
  have hXd : ¬ X ∣ c.denom := fun hXd => by
    obtain ⟨e, he⟩ := hXd
    have h1 : X * (p * X * e ^ 2) = X * c.num ^ 2 := by
      rw [he] at key
      linear_combination key
    have h2 := mul_left_cancel₀ hX.ne_zero h1
    have hu : X ∣ c.num := hX.dvd_of_dvd_pow ⟨p * e ^ 2, by rw [← h2]; ring⟩
    exact Polynomial.not_isUnit_X ((RatFunc.isCoprime_num_denom c).isUnit_of_dvd' hu ⟨e, he⟩)
  rcases hX.dvd_or_dvd (⟨c.num ^ 2, by rw [key, mul_comm]⟩ : X ∣ p * c.denom ^ 2) with h1 | h1
  · exact h1
  · exact absurd (hX.dvd_of_dvd_pow h1) hXd

def sqExpand : (ZMod 3)[X] →+* RatFunc (ZMod 3) :=
  (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))).comp (expand (ZMod 3) 2).toRingHom

/-- `t ↦ s²` sends nonzero polynomials to nonzero rational functions. -/
theorem sqExpand_le :
    nonZeroDivisors (ZMod 3)[X] ≤ (nonZeroDivisors (RatFunc (ZMod 3))).comap sqExpand := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 3)[X] (RatFunc (ZMod 3)))).mpr
    (fun h => hp ((expand_eq_zero two_pos).mp h))

/-- The field map `F_3(t) → F_3(s)`, `t ↦ s²`. -/
def sigma : RatFunc (ZMod 3) →+* RatFunc (ZMod 3) := RatFunc.liftRingHom sqExpand sqExpand_le

/-- `v_∞(p(s²)) = v_∞(p)²` for polynomials `p`. -/
theorem inftyValuation_sqExpand (p : (ZMod 3)[X]) :
    RatFunc.inftyValuation (ZMod 3) (sqExpand p) =
      RatFunc.inftyValuation (ZMod 3) (algebraMap _ _ p) ^ 2 := by
  by_cases hp : p = 0
  · simp only [hp, map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · have hp' : expand (ZMod 3) 2 p ≠ 0 := fun h => hp ((expand_eq_zero two_pos).mp h)
    show RatFunc.inftyValuation _ (algebraMap _ _ (expand (ZMod 3) 2 p)) = _
    simp only [RatFunc.inftyValuation_apply]
    rw [RatFunc.inftyValuation.polynomial _ hp', RatFunc.inftyValuation.polynomial _ hp,
      natDegree_expand, ← WithZero.exp_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring

/-- `v_∞(x(s²)) = v_∞(x)²` on `F_3(t)`. -/
theorem inftyValuation_sigma (x : RatFunc (ZMod 3)) :
    RatFunc.inftyValuation (ZMod 3) (sigma x) = RatFunc.inftyValuation (ZMod 3) x ^ 2 := by
  refine RatFunc.induction_on (P := fun x => RatFunc.inftyValuation (ZMod 3) (sigma x) =
    RatFunc.inftyValuation (ZMod 3) x ^ 2) x fun p q _ => ?_
  rw [sigma, RatFunc.liftRingHom_apply_div, map_div₀, map_div₀, div_pow,
    inftyValuation_sqExpand, inftyValuation_sqExpand]

/-- `t ↦ s²`. -/
theorem sigma_X : sigma RatFunc.X = RatFunc.X ^ 2 := by
  have h : (RatFunc.X : RatFunc (ZMod 3)) =
      algebraMap _ _ (X : (ZMod 3)[X]) / algebraMap _ _ (1 : (ZMod 3)[X]) := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [h, sigma, RatFunc.liftRingHom_apply_div]
  simp only [sqExpand, AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
    Function.comp_apply, expand_X, map_pow, RatFunc.algebraMap_X, map_one, div_one]

/-- The field map `F_3(t)(√t) → F_3(s)`, `√t ↦ s`. -/
def toRatFunc : SqrtT →+* RatFunc (ZMod 3) :=
  AdjoinRoot.lift sigma RatFunc.X (by
    simp only [sqrtTPoly, eval₂_sub, eval₂_X_pow, eval₂_C, sigma_X, sub_self])

/-- A ratio of cardinalities of nested sets is at most `1` (`0` when the larger is infinite). -/
theorem ncard_div_ncard_le_one {α : Type*} {s t : Set α} (hst : s ⊆ t) :
    (s.ncard : ℝ) / t.ncard ≤ 1 := by
  rcases eq_or_ne t.ncard 0 with h | h
  · rw [h, Nat.cast_zero, div_zero]
    exact zero_le_one
  · exact div_le_one_of_le₀
      (by exact_mod_cast Set.ncard_le_ncard hst (Set.finite_of_ncard_ne_zero h)) (Nat.cast_nonneg _)

/-- In `ℤᵐ⁰`, `z ^ 2 = 1` forces `z = 1`. -/
theorem intWithZero_eq_one_of_sq_eq_one {z : WithZero (Multiplicative ℤ)} (h : z ^ 2 = 1) :
    z = 1 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow two_ne_zero).symm.trans h)
  have h2 := congrArg WithZero.log h
  rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at h2
  rw [← WithZero.exp_log hz, show WithZero.log z = 0 by omega, WithZero.exp_zero]

/-- In `ℤᵐ⁰`, squaring is injective. -/
theorem intWithZero_eq_of_sq_eq_sq {z z' : WithZero (Multiplicative ℤ)} (h : z ^ 2 = z' ^ 2) :
    z = z' := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at h
    exact h.symm
  have hz' : z' ≠ 0 := fun h' => by
    rw [h', zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at h
    exact hz h
  have h2 := congrArg WithZero.log h
  rw [WithZero.log_pow, WithZero.log_pow, nsmul_eq_mul, nsmul_eq_mul] at h2
  rw [← WithZero.exp_log hz, ← WithZero.exp_log hz',
    show WithZero.log z = WithZero.log z' by omega]

/-- `v_∞(1 + c²) = 1` on `F_3(t)` when `v_∞(c) = 1`. -/
theorem inftyValuation_one_add_sq {c : RatFunc (ZMod 3)}
    (hc : RatFunc.inftyValuation (ZMod 3) c = 1) :
    RatFunc.inftyValuation (ZMod 3) (1 + c ^ 2) = 1 := by
  have hv : ∀ p : (ZMod 3)[X], p ≠ 0 → RatFunc.inftyValuation (ZMod 3)
      (algebraMap _ _ p) = WithZero.exp (p.natDegree : ℤ) :=
    fun p hp => by rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hp]
  have hq : c.denom ≠ 0 := c.denom_ne_zero
  have hq1 : c.denom.leadingCoeff = 1 := c.monic_denom
  have hp : c.num ≠ 0 := by
    intro h
    rw [← RatFunc.num_div_denom c, h, map_zero, zero_div, map_zero] at hc
    exact zero_ne_one hc
  rw [← RatFunc.num_div_denom c] at hc ⊢
  generalize c.num = p at hp hc ⊢
  generalize c.denom = q at hq hq1 hc ⊢
  rw [map_div₀, hv p hp, hv q hq, div_eq_one_iff_eq WithZero.exp_ne_zero, WithZero.exp_inj,
    Nat.cast_inj] at hc
  have hdeg2 : (q ^ 2).degree = (p ^ 2).degree := by
    rw [degree_pow, degree_pow, degree_eq_natDegree hq, degree_eq_natDegree hp, hc]
  have hlc : (q ^ 2).leadingCoeff + (p ^ 2).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_pow, leadingCoeff_pow, hq1, one_pow]
    generalize p.leadingCoeff = a
    revert a
    decide
  have hs0 : q ^ 2 + p ^ 2 ≠ 0 := by
    rw [← leadingCoeff_ne_zero, leadingCoeff_add_of_degree_eq hdeg2 hlc]
    exact hlc
  have hsdeg : (q ^ 2 + p ^ 2).natDegree = (q ^ 2).natDegree := natDegree_eq_of_degree_eq (by
    rw [degree_add_eq_of_leadingCoeff_add_ne_zero hlc, hdeg2, max_self])
  have hqa : algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  have key : 1 + (algebraMap _ (RatFunc (ZMod 3)) p / algebraMap _ _ q) ^ 2 =
      algebraMap _ _ (q ^ 2 + p ^ 2) / algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (q ^ 2) := by
    rw [map_add, map_pow, map_pow]
    field_simp
  rw [key, map_div₀, hv _ hs0, hv _ (pow_ne_zero 2 hq), hsdeg, div_self WithZero.exp_ne_zero]

/-- The polynomial `Y² + 1` over `F_3(t)`. -/
abbrev sqrtNegOnePoly : (RatFunc (ZMod 3))[X] := X ^ 2 + 1

/-- `Y² + 1` has degree `2`. -/
theorem sqrtNegOnePoly_natDegree : sqrtNegOnePoly.natDegree = 2 := by
  rw [sqrtNegOnePoly, ← C_1, natDegree_X_pow_add_C]

/-- `Y² + 1` is irreducible over `F_3(t)`: a root `x` would have `v_∞(x) = 1`, hence
`v_∞(1 + x²) = 1`. -/
theorem sqrtNegOnePoly_irreducible : Irreducible sqrtNegOnePoly := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [sqrtNegOnePoly_natDegree]; decide) ?_
  intro x hx
  have hx' : x ^ 2 + 1 = 0 := by
    simpa only [sqrtNegOnePoly, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] using hx
  have h1 : RatFunc.inftyValuation (ZMod 3) x = 1 := intWithZero_eq_one_of_sq_eq_one (by
    rw [← map_pow, eq_neg_of_add_eq_zero_left hx', Valuation.map_neg, map_one])
  have h2 := inftyValuation_one_add_sq h1
  rw [add_comm, hx', map_zero] at h2
  exact zero_ne_one h2

instance : Fact (Irreducible sqrtNegOnePoly) := ⟨sqrtNegOnePoly_irreducible⟩

/-- The field `F_3(t)(i)`, `i² = -1`. -/
abbrev SqrtNegOne : Type := AdjoinRoot sqrtNegOnePoly

/-- Every element of `F_3(t)(i)` is `a + b i`. -/
theorem exists_eq_add_mul_root (y : SqrtNegOne) : ∃ a b : RatFunc (ZMod 3),
    y = algebraMap _ _ a + algebraMap _ _ b * AdjoinRoot.root sqrtNegOnePoly := by
  have hm : sqrtNegOnePoly.Monic := by
    rw [sqrtNegOnePoly, ← C_1]
    exact monic_X_pow_add_C _ two_ne_zero
  induction y using AdjoinRoot.induction_on with
  | ih f =>
  have hr : (f %ₘ sqrtNegOnePoly).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt f hm (fun h => by
      have := congrArg natDegree h
      rw [sqrtNegOnePoly_natDegree, natDegree_one] at this
      exact two_ne_zero this)
    rw [sqrtNegOnePoly_natDegree] at this
    omega
  refine ⟨(f %ₘ sqrtNegOnePoly).coeff 0, (f %ₘ sqrtNegOnePoly).coeff 1, ?_⟩
  conv_lhs => rw [← modByMonic_add_div f sqrtNegOnePoly, eq_X_add_C_of_natDegree_le_one hr]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, map_add, map_mul,
    AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq, add_comm]

/-- `F_3(t)(√t)` is an imaginary quadratic extension of `F_3(t)`: `∞` ramifies (`√t` has
`w(√t) = exp 1` while `w = v_∞ ^ 2` on `F_3(t)`). -/
theorem isImaginaryQuadratic_sqrtT : IsImaginaryQuadratic (ZMod 3) SqrtT where
  isQuadraticExtension := { toFree := inferInstance, finrank_eq_two' := finrank_sqrtT }
  ramified_at_infty := ⟨(RatFunc.inftyValuation (ZMod 3)).comap toRatFunc, fun x => by
      rw [Valuation.comap_apply, AdjoinRoot.algebraMap_eq, toRatFunc, AdjoinRoot.lift_of,
        inftyValuation_sigma],
    AdjoinRoot.root sqrtTPoly, by
      rw [Valuation.comap_apply, toRatFunc, AdjoinRoot.lift_root, RatFunc.inftyValuation.X]⟩

/-- `F_3(t)` is not an imaginary quadratic extension of itself: a valuation equal to `v_∞ ^ 2` on
`F_3(t)` takes only even values, never `exp 1`. -/
theorem not_isImaginaryQuadratic_ratFunc :
    ¬ IsImaginaryQuadratic (ZMod 3) (RatFunc (ZMod 3)) := by
  rintro ⟨-, w, hw, y, hy⟩
  have h : w y = RatFunc.inftyValuation (ZMod 3) y ^ 2 := hw y
  rw [hy] at h
  have h2 := congrArg WithZero.log h
  rw [WithZero.log_exp, WithZero.log_pow, nsmul_eq_mul] at h2
  push_cast at h2
  omega

/-- `F_3(t)(i)`, `i² = -1`, in which `∞` is inert, is quadratic over `F_3(t)` but not imaginary
quadratic: `w(i) = 1`; for `y = a + b i`, `w(y) = max(v(a)², v(b)²)` when `v(a) ≠ v(b)`, and
otherwise `y = a (1 + c i)` with `v(c) = 1`, where `w(1 + c i) w(1 - c i) = v(1 + c²)² = 1` with
both factors `≤ 1`, so `w(y) = v(a)²`. Every value of `w` is a square, never `exp 1`. -/
theorem not_isImaginaryQuadratic_inert : ¬ IsImaginaryQuadratic (ZMod 3) SqrtNegOne := by
  rintro ⟨-, w, hw, y, hy⟩
  set i := AdjoinRoot.root sqrtNegOnePoly
  have hi2 : i ^ 2 = -1 := by
    have h : AdjoinRoot.mk sqrtNegOnePoly (X ^ 2 + 1) = 0 := AdjoinRoot.mk_self
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hwi : w i = 1 := intWithZero_eq_one_of_sq_eq_one (by
    rw [← map_pow, hi2, Valuation.map_neg, map_one])
  obtain ⟨a, b, rfl⟩ := exists_eq_add_mul_root y
  suffices ∃ z, w (algebraMap _ _ a + algebraMap _ _ b * i) = z ^ 2 by
    obtain ⟨z, hz⟩ := this
    rw [hz] at hy
    have h2 := congrArg WithZero.log hy
    rw [WithZero.log_exp, WithZero.log_pow, nsmul_eq_mul] at h2
    omega
  have hwb : w (algebraMap _ _ b * i) = RatFunc.inftyValuation (ZMod 3) b ^ 2 := by
    rw [map_mul, hw, hwi, mul_one]
  by_cases hab : RatFunc.inftyValuation (ZMod 3) a = RatFunc.inftyValuation (ZMod 3) b
  · by_cases ha : a = 0
    · exact ⟨RatFunc.inftyValuation (ZMod 3) b, by rw [ha, map_zero, zero_add, hwb]⟩
    have hva : RatFunc.inftyValuation (ZMod 3) a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
    have hc : RatFunc.inftyValuation (ZMod 3) (b / a) = 1 := by
      rw [map_div₀, ← hab, div_self hva]
    have hle : ∀ s : RatFunc (ZMod 3), RatFunc.inftyValuation (ZMod 3) s = 1 →
        w (1 + algebraMap _ _ s * i) ≤ 1 := fun s hs =>
      (w.map_add 1 _).trans (max_le (map_one w).le (by rw [map_mul, hw, hs, hwi, one_pow, mul_one]))
    have hprod :
        w (1 + algebraMap _ _ (b / a) * i) * w (1 + algebraMap _ _ (-(b / a)) * i) = 1 := by
      rw [← map_mul, show (1 + algebraMap _ SqrtNegOne (b / a) * i) *
          (1 + algebraMap _ _ (-(b / a)) * i) = algebraMap _ _ (1 + (b / a) ^ 2) by
        rw [map_neg, map_add, map_one, map_pow]
        linear_combination (-(algebraMap _ SqrtNegOne (b / a)) ^ 2) * hi2,
        hw, inftyValuation_one_add_sq hc, one_pow]
    have h1 : w (1 + algebraMap _ _ (b / a) * i) = 1 := le_antisymm (hle _ hc) (calc
      1 = w (1 + algebraMap _ _ (b / a) * i) * w (1 + algebraMap _ _ (-(b / a)) * i) := hprod.symm
      _ ≤ w (1 + algebraMap _ _ (b / a) * i) * 1 :=
        mul_le_mul_right (hle _ (by rw [Valuation.map_neg, hc])) _
      _ = w (1 + algebraMap _ _ (b / a) * i) := mul_one _)
    refine ⟨RatFunc.inftyValuation (ZMod 3) a, ?_⟩
    rw [show algebraMap _ SqrtNegOne a + algebraMap _ _ b * i =
        algebraMap _ _ a * (1 + algebraMap _ _ (b / a) * i) by
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ha],
      map_mul, hw, h1, mul_one]
  · refine ⟨max (RatFunc.inftyValuation (ZMod 3) a) (RatFunc.inftyValuation (ZMod 3) b), ?_⟩
    have hne : w (algebraMap _ _ a) ≠ w (algebraMap _ _ b * i) := by
      rw [hw, hwb]
      exact fun h => hab (intWithZero_eq_of_sq_eq_sq h)
    rw [Valuation.map_add_of_distinct_val _ hne, hw, hwb]
    rcases le_total (RatFunc.inftyValuation (ZMod 3) a) (RatFunc.inftyValuation (ZMod 3) b)
      with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

/-- `D_K = (t)` for `K = F_3(t)(√t)`. -/
theorem discrIdeal_sqrtT : discrIdeal (ZMod 3) SqrtT = Ideal.span {X} := by
  apply le_antisymm
  · rw [discrIdeal, Ideal.span_le]
    rintro p ⟨n, b, -, hp⟩
    have hn : n = 2 := by
      have := Module.finrank_eq_card_basis b
      rw [finrank_sqrtT, Fintype.card_fin] at this
      exact this.symm
    subst hn
    have h := Algebra.discr_of_matrix_vecMul (⇑basisSqrtT) (basisSqrtT.toMatrix b)
    rw [Module.Basis.toMatrix_map_vecMul, discr_basisSqrtT] at h
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact X_dvd_of_eq_sq_mul_X p _ (hp.trans h)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨2, basisSqrtT, isIntegralElem_basisSqrtT,
      RatFunc.algebraMap_X.trans discr_basisSqrtT.symm⟩

/-- `D_K = F_3[t]` for `K = F_3(t)` over itself (basis `1`, discriminant `1`). -/
theorem discrIdeal_ratFunc : discrIdeal (ZMod 3) (RatFunc (ZMod 3)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨1, Module.Basis.singleton (Fin 1) (RatFunc (ZMod 3)), fun i =>
    ⟨X - C 1, monic_X_sub_C 1, by
      simp only [Algebra.algebraMap_self, RingHomCompTriple.comp_eq, Module.Basis.singleton_apply,
        map_one, eval₂_sub, eval₂_X, eval₂_one, sub_self]⟩, ?_⟩
  simp only [map_one, Module.Basis.coe_singleton, Algebra.discr_def, Matrix.det_unique,
    Fin.default_eq_zero, Fin.isValue, Algebra.traceMatrix_apply, Pi.one_apply,
    Algebra.traceForm_apply, Algebra.trace_self, mul_one, LinearMap.id_coe, id_eq]

/-- `deg D_K = dim_{F_3} F_3[t]/(t)` for `K = F_3(t)(√t)`. -/
theorem discrDegree_sqrtT_eq_finrank :
    discrDegree (ZMod 3) SqrtT =
      Module.finrank (ZMod 3) ((ZMod 3)[X] ⧸ Ideal.span {(X : (ZMod 3)[X])}) := by
  rw [discrDegree, discrIdeal_sqrtT]

/-- `deg D_K = 1` for `K = F_3(t)(√t)` (so `|D_K| = 3`). -/
theorem discrDegree_sqrtT : discrDegree (ZMod 3) SqrtT = 1 := by
  rw [discrDegree_sqrtT_eq_finrank, finrank_quotient_span_eq_natDegree, natDegree_X]

/-- `deg D_K = 0` for `K = F_3(t)` over itself (`D_K = F_3[t]`, `|D_K| = 1`). -/
theorem discrDegree_ratFunc : discrDegree (ZMod 3) (RatFunc (ZMod 3)) = 0 := by
  rw [discrDegree, discrIdeal_ratFunc, ← Ideal.span_singleton_one,
    finrank_quotient_span_eq_natDegree, natDegree_one]

variable (Fq : Type) [Field Fq]

/-- Proportions lie in `[0, 1]`: the lower bound. -/
theorem discrDegreeProportion_nonneg
    (P : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) → Prop) (n : ℕ) :
    0 ≤ discrDegreeProportion Fq P n := by
  unfold discrDegreeProportion
  positivity

/-- Proportions lie in `[0, 1]`: the upper bound. -/
theorem discrDegreeProportion_le_one
    (P : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) → Prop) (n : ℕ) :
    discrDegreeProportion Fq P n ≤ 1 := by
  unfold discrDegreeProportion
  exact ncard_div_ncard_le_one fun _ hL => ⟨hL.1, hL.2.1⟩

/-- The proportion of all extensions is `1` once there is one with `deg D_K ≤ n` (and `0` if
there is none or infinitely many). -/
theorem discrDegreeProportion_true (n : ℕ) :
    discrDegreeProportion Fq (fun _ => True) n =
      if Set.ncard {L : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) |
        IsImaginaryQuadratic Fq L ∧ discrDegree Fq L ≤ n} = 0 then 0 else 1 := by
  unfold discrDegreeProportion
  simp only [and_true]
  split_ifs with h
  · rw [h, Nat.cast_zero, div_zero]
  · exact div_self (Nat.cast_ne_zero.mpr h)

/-- The proportion of an impossible property is `0` (at `q = 3`, `n = 5`). -/
theorem discrDegreeProportion_false :
    discrDegreeProportion (ZMod 3) (fun _ => False) 5 = 0 := by
  unfold discrDegreeProportion
  simp only [and_false, Set.ofPred_false, Set.ncard_empty, CharP.cast_eq_zero, zero_div]

/-- The upper density is the `limsup` of the proportions. -/
theorem imaginaryQuadraticUpperDensity_eq_limsup
    (P : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) → Prop) :
    imaginaryQuadraticUpperDensity Fq P =
      Filter.limsup (discrDegreeProportion Fq P) Filter.atTop := rfl

/-- The lower density is the `liminf` of the proportions. -/
theorem imaginaryQuadraticLowerDensity_eq_liminf
    (P : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) → Prop) :
    imaginaryQuadraticLowerDensity Fq P =
      Filter.liminf (discrDegreeProportion Fq P) Filter.atTop := rfl

/-- Lower density `≤` upper density. -/
theorem imaginaryQuadraticLowerDensity_le_upperDensity
    (P : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) → Prop) :
    imaginaryQuadraticLowerDensity Fq P ≤ imaginaryQuadraticUpperDensity Fq P := by
  rw [imaginaryQuadraticLowerDensity, imaginaryQuadraticUpperDensity]
  exact Filter.liminf_le_limsup (Filter.isBoundedUnder_of ⟨1, discrDegreeProportion_le_one Fq P⟩)
    (Filter.isBoundedUnder_of ⟨0, discrDegreeProportion_nonneg Fq P⟩)

/-- The upper density is at most `1`. -/
theorem imaginaryQuadraticUpperDensity_le_one
    (P : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq)) → Prop) :
    imaginaryQuadraticUpperDensity Fq P ≤ 1 := by
  rw [imaginaryQuadraticUpperDensity]
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le _ (discrDegreeProportion_nonneg Fq P))
    (Filter.Eventually.of_forall (discrDegreeProportion_le_one Fq P))

/-- An impossible property has upper density `0` (at `q = 3`). -/
theorem imaginaryQuadraticUpperDensity_false :
    imaginaryQuadraticUpperDensity (ZMod 3) (fun _ => False) = 0 := by
  have h : discrDegreeProportion (ZMod 3) (fun _ => False) = fun _ => 0 := funext fun n => by
    unfold discrDegreeProportion
    simp only [and_false, Set.ofPred_false, Set.ncard_empty, CharP.cast_eq_zero, zero_div]
  rw [imaginaryQuadraticUpperDensity, h, Filter.limsup_const]

/-- An impossible property has lower density `0` (at `q = 3`). -/
theorem imaginaryQuadraticLowerDensity_false :
    imaginaryQuadraticLowerDensity (ZMod 3) (fun _ => False) = 0 := by
  have h : discrDegreeProportion (ZMod 3) (fun _ => False) = fun _ => 0 := funext fun n => by
    unfold discrDegreeProportion
    simp only [and_false, Set.ofPred_false, Set.ncard_empty, CharP.cast_eq_zero, zero_div]
  rw [imaginaryQuadraticLowerDensity, h, Filter.liminf_const]

end FunctionField.ImaginaryQuadraticSanity
