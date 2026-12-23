import Canon.FieldTheory.Hilbertian
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Order.Filter.AtTopBot.Basic

open Polynomial Filter Function

namespace NT.Witnesses.FieldTheory.Hilbertian

variable (F : Type*) [Field F]

/-- The bijection `ℕ ≃ Option ℕ` sending `m` to `none`, fixing `j < m` and shifting `j > m`
down by one. -/
def shiftEquiv (m : ℕ) : ℕ ≃ Option ℕ where
  toFun j := if j < m then some j else if j = m then none else some (j - 1)
  invFun o := o.elim m fun j ↦ if j < m then j else j + 1
  left_inv j := by
    dsimp only
    split_ifs <;> simp_all; split_ifs <;> omega
  right_inv o := by
    rcases o with _ | j
    · simp
    · dsimp only [Option.elim_some]
      split_ifs <;> simp_all <;> omega

/-- `F[T₀, T₁, …] ≃ F[T₀, T₁, …][t]`, sending `T_m` to `t` (reindexing by `shiftEquiv m`). -/
noncomputable def splitEquiv (m : ℕ) : MvPolynomial ℕ F ≃ₐ[F] (MvPolynomial ℕ F)[X] :=
  (MvPolynomial.renameEquiv F (shiftEquiv m)).trans (MvPolynomial.optionEquivLeft F ℕ)

theorem splitEquiv_X_self (m : ℕ) : splitEquiv F m (MvPolynomial.X m) = X := by
  simp [splitEquiv, shiftEquiv, MvPolynomial.optionEquivLeft_X_none]

theorem splitEquiv_X_of_lt {m j : ℕ} (h : j < m) :
    splitEquiv F m (MvPolynomial.X j) = C (MvPolynomial.X j) := by
  simp [splitEquiv, shiftEquiv, h, MvPolynomial.optionEquivLeft_X_some]

/-- A polynomial in finitely many variables is fixed by `splitEquiv m` for all large `m`. -/
theorem eventually_splitEquiv_eq_C (a : MvPolynomial ℕ F) :
    ∀ᶠ m in atTop, splitEquiv F m a = C a := by
  obtain ⟨s, q, rfl⟩ := MvPolynomial.exists_finset_rename a
  filter_upwards [eventually_gt_atTop (s.sup id)] with m hm
  have : (splitEquiv F m).toAlgHom.comp (MvPolynomial.rename (Subtype.val : s → ℕ)) =
      (CAlgHom : MvPolynomial ℕ F →ₐ[F] (MvPolynomial ℕ F)[X]).comp
        (MvPolynomial.rename (Subtype.val : s → ℕ)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simpa using splitEquiv_X_of_lt F ((Finset.le_sup (f := id) i.2).trans_lt hm)
  exact DFunLike.congr_fun this q

local notation "R" => MvPolynomial ℕ F
local notation "K" => FractionRing (MvPolynomial ℕ F)

/-- `F[T₀, T₁, …] → K(t)` through `splitEquiv m`. -/
noncomputable def toRatFunc (m : ℕ) : R →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp
    ((mapRingHom (algebraMap R K)).comp (splitEquiv F m).toRingEquiv.toRingHom)

theorem toRatFunc_injective (m : ℕ) : Injective (toRatFunc F m) :=
  (IsFractionRing.injective K[X] (RatFunc K)).comp
    ((map_injective _ (IsFractionRing.injective R K)).comp (splitEquiv F m).injective)

/-- The field map `ψ_m : K → K(t)`, `T_m ↦ t`. -/
noncomputable def psi (m : ℕ) : K →+* RatFunc K :=
  IsFractionRing.lift (toRatFunc_injective F m)

/-- The constant embedding `K → K(t)`. -/
noncomputable def kappa : K →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp C

theorem psi_algebraMap (m : ℕ) (a : R) :
    psi F m (algebraMap R K a) =
      algebraMap K[X] (RatFunc K) ((splitEquiv F m a).map (algebraMap R K)) :=
  IsFractionRing.lift_algebraMap _ _

theorem psi_X (m : ℕ) :
    psi F m (algebraMap R K (MvPolynomial.X m)) = algebraMap K[X] (RatFunc K) X := by
  rw [psi_algebraMap, splitEquiv_X_self, Polynomial.map_X]

theorem eventually_psi_eq_kappa (c : K) : ∀ᶠ m in atTop, psi F m c = kappa F c := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  filter_upwards [eventually_splitEquiv_eq_C F a, eventually_splitEquiv_eq_C F b]
    with m ha hb
  rw [map_div₀, map_div₀, psi_algebraMap, psi_algebraMap, ha, hb, Polynomial.map_C,
    Polynomial.map_C]
  rfl

theorem psi_surjective (m : ℕ) : Surjective (psi F m) := by
  have hR : ∀ p : R[X], algebraMap K[X] (RatFunc K) (p.map (algebraMap R K)) ∈
      (psi F m).fieldRange := fun p ↦
    ⟨algebraMap R K ((splitEquiv F m).symm p), by rw [psi_algebraMap, AlgEquiv.apply_symm_apply]⟩
  have hK : ∀ p : K[X], algebraMap K[X] (RatFunc K) p ∈ (psi F m).fieldRange := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine mul_mem ?_ (pow_mem (by simpa using hR X) n)
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      change kappa F _ ∈ _
      rw [map_div₀]
      refine div_mem ?_ ?_
      · simpa [kappa] using hR (C a)
      · simpa [kappa] using hR (C b)
  intro z
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) z
  obtain ⟨x, hx⟩ := div_mem (hK p) (hK q)
  exact ⟨x, hx⟩

/-- `ψ_m` as a field isomorphism `K ≃ K(t)`. -/
noncomputable def psiEquiv (m : ℕ) : K ≃+* RatFunc K :=
  RingEquiv.ofBijective (psi F m) ⟨(psi F m).injective, psi_surjective F m⟩

/-- If `ψ_m` fixes the coefficients of `p ∈ K[t]`, it sends `p(T_m)` to `p`. -/
theorem psi_eval (m : ℕ) {p : K[X]} (h : ∀ i, psi F m (p.coeff i) = kappa F (p.coeff i)) :
    psi F m (p.eval (algebraMap R K (MvPolynomial.X m))) = algebraMap K[X] (RatFunc K) p := by
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [eval_eq_sum, Polynomial.sum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, psi_X, h i, map_mul, map_pow]
  rfl

theorem eventually_psi_coeff (f : K[X][X]) :
    ∀ᶠ m in atTop, ∀ j i, psi F m ((f.coeff j).coeff i) = kappa F ((f.coeff j).coeff i) := by
  have h : ∀ᶠ m in atTop, ∀ j ∈ f.support, ∀ i ∈ (f.coeff j).support,
      psi F m ((f.coeff j).coeff i) = kappa F ((f.coeff j).coeff i) :=
    (eventually_all_finset _).2 fun j _ ↦ (eventually_all_finset _).2 fun i _ ↦
      eventually_psi_eq_kappa F _
  filter_upwards [h] with m hm j i
  by_cases hj : j ∈ f.support
  · by_cases hi : i ∈ (f.coeff j).support
    · exact hm j hj i hi
    · rw [mem_support_iff, not_not] at hi
      rw [hi, map_zero, map_zero]
  · rw [mem_support_iff, not_not] at hj
    rw [hj, coeff_zero, map_zero, map_zero]

/-- `F(T₀, T₁, …)` is Hilbertian. -/
theorem isHilbertian_of_field : IsHilbertian (FractionRing (MvPolynomial ℕ F)) := by
  refine ⟨fun s hs ↦ ?_⟩
  have hev : ∀ᶠ m in atTop, ∀ f ∈ s, ∀ j i,
      psi F m ((f.coeff j).coeff i) = kappa F ((f.coeff j).coeff i) :=
    (eventually_all_finset _).2 fun f _ ↦ eventually_psi_coeff F f
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ algebraMap R K (MvPolynomial.X (N + n))) ?_ ?_
  · intro a b hab
    have := MvPolynomial.X_injective (IsFractionRing.injective R K hab)
    omega
  · intro n f hf
    obtain ⟨hirr, hd, -⟩ := hs f hf
    have h1 : Irreducible (f.map (algebraMap K[X] (RatFunc K))) :=
      (hirr.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.mp hirr
    have heq : (f.map (evalRingHom (algebraMap R K (MvPolynomial.X (N + n))))).map
        (psiEquiv F (N + n)).toRingHom = f.map (algebraMap K[X] (RatFunc K)) := by
      ext j : 1
      rw [coeff_map, coeff_map, coeff_map, coe_evalRingHom]
      exact psi_eval F (N + n) (hN (N + n) (by omega) f hf j)
    rw [← heq] at h1
    exact (MulEquiv.irreducible_iff (f := (mapEquiv (psiEquiv F (N + n))).toMulEquiv)).mp h1

/-- A Hilbertian field: `ℚ(T₀, T₁, …)`, the fraction field of the polynomial ring over `ℚ` in
countably many variables. Source for the class of examples: Fried–Jarden, *Field Arithmetic*,
Ch. 13 (purely transcendental extensions are Hilbertian). -/
theorem isHilbertian_rat : IsHilbertian (FractionRing (MvPolynomial ℕ ℚ)) :=
  isHilbertian_of_field ℚ

end NT.Witnesses.FieldTheory.Hilbertian
