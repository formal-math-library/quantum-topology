import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section

namespace PuncturedLineModel

open LaurentPolynomial Polynomial

section Line

variable (k : Type*) [Field k]

/-- The Laurent expansion `t⁻¹` of the coordinate `u` of `𝔸¹ = ℙ¹ ∖ ∞` at `∞`. -/
abbrev tInv : LaurentSeries k := HahnSeries.single (-1 : ℤ) (1 : k)

/-- The Laurent expansion at `∞` of a polynomial `p(u)` is `p(t⁻¹)`. -/
theorem coeff_aeval_tInv (p : Polynomial k) (i : ℤ) :
    (Polynomial.aeval (tInv k) p).coeff i = if 0 < i then 0 else p.coeff (-i).toNat := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs
    · rw [add_zero]
    · rfl
  | monomial n a =>
    rw [Polynomial.aeval_monomial, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
      HahnSeries.single_pow, one_pow, HahnSeries.single_mul_single, HahnSeries.coeff_single,
      Polynomial.coeff_monomial, mul_one, zero_add, nsmul_eq_mul, mul_neg, mul_one]
    split_ifs <;> first | rfl | omega

/-- Every Laurent series is `p(t⁻¹) + q(t)` with `p` a polynomial and `q` a power series. -/
theorem exists_aeval_tInv_add (f : LaurentSeries k) : ∃ (p : Polynomial k) (q : PowerSeries k),
    f = Polynomial.aeval (tInv k) p + LaurentSeries.ofPowerSeriesAlgHom k k q := by
  obtain ⟨N, hN⟩ : ∃ N, N = (-f.order).toNat := ⟨_, rfl⟩
  let p : Polynomial k := ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (f.coeff (-(n : ℤ)))
  have hp : ∀ m, p.coeff m = if m < N + 1 then f.coeff (-(m : ℤ)) else 0 := by
    intro m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hg : ∀ i < 0, (f - Polynomial.aeval (tInv k) p).coeff i = 0 := by
    intro i hi
    rw [HahnSeries.coeff_sub, coeff_aeval_tInv, if_neg (by omega), hp]
    split_ifs with h
    · rw [Int.toNat_of_nonneg (by omega), neg_neg, sub_self]
    · rw [sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  refine ⟨p, PowerSeries.mk fun m => (f - Polynomial.aeval (tInv k) p).coeff m, ?_⟩
  have e : LaurentSeries.ofPowerSeriesAlgHom k k
      (PowerSeries.mk fun m => (f - Polynomial.aeval (tInv k) p).coeff m) =
        f - Polynomial.aeval (tInv k) p := by
    refine HahnSeries.ext (funext fun i => ?_)
    change ((PowerSeries.mk fun m => (f - Polynomial.aeval (tInv k) p).coeff m :
      PowerSeries k) : LaurentSeries k).coeff i = _
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · rw [hg i h]
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega
  rw [e, add_sub_cancel]

/-- The Laurent expansion at `0` of `k[T^±]`, `T ↦ t`. -/
abbrev expansionAtZero : LaurentPolynomial k →ₐ[k] LaurentSeries k :=
  LaurentPolynomial.toLaurentSeriesAlgHom k

/-- The Laurent expansion at `∞` of `k[T^±]`, `T ↦ t⁻¹`. -/
def expansionAtInfty : LaurentPolynomial k →ₐ[k] LaurentSeries k :=
  (expansionAtZero k).comp (invert : LaurentPolynomial k ≃ₐ[k] _).toAlgHom

/-- The Laurent expansion at `0` preserves coefficients. -/
theorem coeff_expansionAtZero (f : LaurentPolynomial k) (n : ℤ) :
    (expansionAtZero k f).coeff n = f.coeff n := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T m a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, expansionAtZero,
      LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def]
    erw [HahnSeries.algebraMap_apply']
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    change (a • (HahnSeries.single m (1 : k) : HahnSeries ℤ k)).coeff n = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | simp only [smul_eq_mul, mul_one, mul_zero]

/-- The Laurent expansion at `∞` reverses coefficients. -/
theorem coeff_expansionAtInfty (f : LaurentPolynomial k) (n : ℤ) :
    (expansionAtInfty k f).coeff n = f.coeff (-n) := by
  rw [expansionAtInfty, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coeff_expansionAtZero,
    invert_apply]

/-- The expansion at `0` of `k[T^±]` on `T` is `t`. -/
theorem expansionAtZero_T (n : ℤ) : expansionAtZero k (T n) = HahnSeries.single n 1 :=
  (AddMonoidAlgebra.lift_single _ _ _).trans (by rw [Algebra.smul_def, map_one, one_mul]; rfl)

/-- The expansion at `0` of a polynomial `p(T)` is the power series `p(t)`. -/
theorem expansionAtZero_toLaurent (p : k[X]) :
    expansionAtZero k (toLaurentAlg p) =
      LaurentSeries.ofPowerSeriesAlgHom k k
        (Polynomial.coeToPowerSeries.algHom (R := k) k p) := by
  have e : (expansionAtZero k).comp toLaurentAlg = (LaurentSeries.ofPowerSeriesAlgHom k k).comp
      (Polynomial.coeToPowerSeries.algHom (R := k) k) := by
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toLaurentAlg_apply, toLaurent_X,
      expansionAtZero_T, Polynomial.coeToPowerSeries.algHom_apply, Polynomial.coe_X,
      PowerSeries.map_X]
    exact (HahnSeries.ofPowerSeries_X).symm
  exact DFunLike.congr_fun e p

/-- The expansion at `0` of a polynomial `p(T⁻¹)` is `p(t⁻¹)`. -/
theorem expansionAtZero_invert_toLaurent (p : k[X]) :
    expansionAtZero k (invert (toLaurentAlg p)) = Polynomial.aeval (tInv k) p := by
  have e : (expansionAtZero k).comp ((invert : LaurentPolynomial k ≃ₐ[k] _).toAlgHom.comp
      toLaurentAlg) = Polynomial.aeval (tInv k) := by
    refine Polynomial.algHom_ext ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toLaurentAlg_apply, toLaurent_X,
      AlgEquiv.toAlgHom_apply, invert_T, expansionAtZero_T, Polynomial.aeval_X]
  exact DFunLike.congr_fun e p

/-- The Laurent expansions at `0` and `∞` of `k[T^±]`. -/
def twoPointExpansion : LaurentPolynomial k →ₐ[k] (Fin 2 → LaurentSeries k) :=
  AlgHom.pi ![expansionAtZero k, expansionAtInfty k]

/-- The first component of `twoPointExpansion` is the expansion at `0`. -/
theorem twoPointExpansion_zero (f : LaurentPolynomial k) :
    twoPointExpansion k f 0 = expansionAtZero k f := rfl

/-- The second component of `twoPointExpansion` is the expansion at `∞`. -/
theorem twoPointExpansion_one (f : LaurentPolynomial k) :
    twoPointExpansion k f 1 = expansionAtInfty k f := rfl

/-- `k[T^±] + k[[t]]² = k((t))²`, i.e. `H¹(ℙ¹, O) = 0`. -/
theorem span_twoPointExpansion_eq_top :
    Submodule.span k (Set.range (twoPointExpansion k) ∪
      Set.range (AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k k) (Fin 2))) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨p₀, q₀, h₀⟩ := exists_aeval_tInv_add k (f 0)
  obtain ⟨p₁, q₁, h₁⟩ := exists_aeval_tInv_add k (f 1)
  let c := Polynomial.coeToPowerSeries.algHom (R := k) k
  have e : f = twoPointExpansion k (invert (toLaurentAlg p₀) + toLaurentAlg p₁) +
      AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k k) (Fin 2)
        ![q₀ - c p₁, q₁ - c p₀] := by
    funext s
    fin_cases s
    · change f 0 = expansionAtZero k (invert (toLaurentAlg p₀) + toLaurentAlg p₁) +
        LaurentSeries.ofPowerSeriesAlgHom k k (q₀ - c p₁)
      rw [map_add, map_sub, expansionAtZero_invert_toLaurent, expansionAtZero_toLaurent, h₀]
      ring
    · change f 1 = expansionAtInfty k (invert (toLaurentAlg p₀) + toLaurentAlg p₁) +
        LaurentSeries.ofPowerSeriesAlgHom k k (q₁ - c p₀)
      rw [expansionAtInfty, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, map_add,
        involutive_invert, map_add, map_sub, expansionAtZero_invert_toLaurent,
        expansionAtZero_toLaurent, h₁]
      ring
  rw [e]
  exact add_mem (Submodule.subset_span (Or.inl ⟨_, rfl⟩))
    (Submodule.subset_span (Or.inr ⟨_, rfl⟩))

/-- The cokernel of `k[T^±] × k[[t]]² → k((t))²` is finite-dimensional (it is zero). -/
theorem finiteDimensional_cokernel : FiniteDimensional k ((Fin 2 → LaurentSeries k) ⧸
    Submodule.span k (Set.range (twoPointExpansion k) ∪
      Set.range (AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k k) (Fin 2)))) := by
  rw [span_twoPointExpansion_eq_top]
  infer_instance

/-- The Laurent expansions at `0` and `∞` determine a function on `ℙ¹ ∖ {0, ∞}`. -/
theorem twoPointExpansion_injective : Function.Injective (twoPointExpansion k) :=
  fun f g h => LaurentPolynomial.ext fun n => by
    rw [← coeff_expansionAtZero, ← coeff_expansionAtZero, ← twoPointExpansion_zero,
      ← twoPointExpansion_zero, h]

/-- A function on `ℙ¹ ∖ {0, ∞}` regular at `0` and at `∞` is constant. -/
theorem regular (a : LaurentPolynomial k)
    (ha : ∀ s, ∃ p : PowerSeries k, LaurentSeries.ofPowerSeriesAlgHom k k p =
      twoPointExpansion k a s) :
    a ∈ Set.range (algebraMap k (LaurentPolynomial k)) := by
  obtain ⟨p, hp⟩ := ha 0
  obtain ⟨q, hq⟩ := ha 1
  have h₀ : ∀ n < 0, a.coeff n = 0 := fun n hn => by
    have e := congrArg (HahnSeries.coeff · n) hp
    change ((p : PowerSeries k) : LaurentSeries k).coeff n =
      (expansionAtZero k a).coeff n at e
    rw [PowerSeries.coeff_coe, if_pos hn, coeff_expansionAtZero] at e
    exact e.symm
  have h₁ : ∀ n > 0, a.coeff n = 0 := fun n hn => by
    have e := congrArg (HahnSeries.coeff · (-n)) hq
    change ((q : PowerSeries k) : LaurentSeries k).coeff (-n) =
      (expansionAtInfty k a).coeff (-n) at e
    rw [PowerSeries.coeff_coe, if_pos (by omega), coeff_expansionAtInfty, neg_neg] at e
    exact e.symm
  refine ⟨a.coeff 0, LaurentPolynomial.ext fun n => ?_⟩
  rw [← LaurentPolynomial.C_eq_algebraMap, ← single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs with hn
  · rw [hn]
  · rcases lt_or_gt_of_ne (Ne.symm hn) with h | h
    · exact (h₀ n h).symm
    · exact (h₁ n h).symm

/-- `k[T^±]`, a localization of the Dedekind domain `k[T]`, is a Dedekind domain. -/
theorem isDedekindDomain : IsDedekindDomain (LaurentPolynomial k) :=
  IsLocalization.isDedekindDomain k[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) _

/-- The function `T` on `ℙ¹ ∖ {0, ∞}` is not constant. -/
theorem T_not_const :
    (T 1 : LaurentPolynomial k) ∉ Set.range (algebraMap k (LaurentPolynomial k)) := by
  rintro ⟨c, hc⟩
  have e := congrArg (fun f : LaurentPolynomial k => f.coeff 1) hc
  change (C c : LaurentPolynomial k).coeff 1 = (T 1 : LaurentPolynomial k).coeff 1 at e
  rw [← single_eq_C, T, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply, if_neg (by omega), if_pos rfl] at e
  exact zero_ne_one e

end Line

end PuncturedLineModel
