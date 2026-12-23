import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingIdeal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The order of a module over `ℤ[T;T⁻¹]` as a characteristic polynomial

If a rational vector space is spanned by the image of a module over `ℤ[T;T⁻¹]` with torsion
kernel, with `T` acting as an automorphism `φ`, and the Fitting ideal of the module is not zero,
then the space is finite-dimensional and the extension of that ideal to `ℚ[T;T⁻¹]` is generated
by the characteristic polynomial of `φ`. In particular a generator `d ≠ 0` of the Fitting ideal
is that polynomial up to a unit of `ℚ[T;T⁻¹]`.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial Submodule

namespace Canon

/-- The Fitting ideal kills the module. -/
theorem smul_eq_zero_of_mem_fittingIdeal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {d : R} (hd : d ∈ fittingIdeal R M) (m : M) : d • m = 0 := by
  classical
  suffices h : fittingIdeal R M ≤ LinearMap.ker (LinearMap.toSpanSingleton R M m) from h hd
  refine Ideal.span_le.2 ?_
  rintro e ⟨n, x, A, hx, hA, rfl⟩
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun R).1 (hx ▸ mem_top : m ∈ span R (Set.range x))
  have hkill : ∀ i, A.det • x i = 0 := fun i => by
    have : ∑ j, (A.adjugate * A) i j • x j = 0 := by
      simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by rw [← Finset.smul_sum, hA k, smul_zero]
    simpa [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, ite_smul, smul_eq_mul]
        using this
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, hkill, smul_zero]

/-- A Laurent polynomial over `ℤ` with its coefficients read in `ℚ`. -/
abbrev laurentIntToRat : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)

lemma laurentIntToRat_C_mul_T (a : ℤ) (k : ℤ) :
    laurentIntToRat (C a * T k) = C (a : ℚ) * T k := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapRingHom_single ..

lemma exists_laurentIntToRat_eq_smul (s : ℚ[T;T⁻¹]) :
    ∃ (N : ℕ) (r : ℤ[T;T⁻¹]), N ≠ 0 ∧ laurentIntToRat r = (N : ℚ[T;T⁻¹]) * s := by
  induction s using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N, r, hN, hr⟩ := hp
    obtain ⟨M, u, hM, hu⟩ := hq
    refine ⟨N * M, M * r + N * u, mul_ne_zero hN hM, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, hr, hu, Nat.cast_mul]
    ring
  | C_mul_T n a =>
    refine ⟨a.den, C a.num * T n, a.den_nz, ?_⟩
    rw [laurentIntToRat_C_mul_T, ← mul_assoc, ← map_natCast (C : ℚ →+* ℚ[T;T⁻¹]), ← map_mul,
      Rat.den_mul_eq_num]

lemma exists_matrix_laurentIntToRat_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ[T;T⁻¹]) :
    ∃ (N : ℕ) (R : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]), N ≠ 0 ∧
      ∀ i j, laurentIntToRat (R i j) = (N : ℚ[T;T⁻¹]) * B i j := by
  classical
  choose N r hN hr using exists_laurentIntToRat_eq_smul
  refine ⟨∏ p : Fin n × Fin n, N (B p.1 p.2), fun i j =>
    ((∏ p ∈ Finset.univ.erase (i, j), N (B p.1 p.2) : ℕ) : ℤ[T;T⁻¹]) * r (B i j),
    Finset.prod_ne_zero_iff.2 fun p _ => hN _, fun i j => ?_⟩
  rw [map_mul, map_natCast, hr, ← mul_assoc, ← Nat.cast_mul]
  congr 2
  exact Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (i, j))

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] {V : Type*} [AddCommGroup V]
  [Module ℚ V]

/-- The algebra map that sends `T` to an automorphism. -/
def laurentAction (φ : V ≃ₗ[ℚ] V) : ℚ[T;T⁻¹] →ₐ[ℚ] Module.End ℚ V :=
  AddMonoidAlgebra.lift ℚ (Module.End ℚ V) ℤ
    ((Units.coeHom _).comp (zpowersHom (Module.End ℚ V)ˣ
      (LinearMap.GeneralLinearGroup.ofLinearEquiv φ)))

lemma laurentAction_T (φ : V ≃ₗ[ℚ] V) (n : ℤ) :
    laurentAction φ (T n) =
      ((LinearMap.GeneralLinearGroup.ofLinearEquiv φ ^ n : (Module.End ℚ V)ˣ) :
        Module.End ℚ V) := by
  rw [laurentAction, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma apply_smul_eq (φ : V ≃ₗ[ℚ] V) (ι : M →+ V)
    (hT : ∀ m, ι ((T 1 : ℤ[T;T⁻¹]) • m) = φ (ι m)) (r : ℤ[T;T⁻¹]) :
    ∀ m, ι (r • m) = laurentAction φ (laurentIntToRat r) (ι m) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    intro m
    rw [add_smul, map_add, hp, hq, map_add, map_add, LinearMap.add_apply]
  | C_mul_T n a =>
    intro m
    rw [laurentIntToRat_C_mul_T, mul_smul, eq_intCast C a, Int.cast_smul_eq_zsmul, map_zsmul,
      map_mul, map_intCast (C : ℚ →+* ℚ[T;T⁻¹]) a, map_intCast, Module.End.mul_apply,
        Module.End.intCast_apply,
      laurentAction_T]
    congr 1
    induction n using Int.induction_on generalizing m with
    | zero => simp
    | succ n ih =>
      rw [T_add, mul_smul, ih, hT, zpow_add, zpow_one, Units.val_mul, Module.End.mul_apply]
      rfl
    | pred n ih =>
      rw [sub_eq_add_neg, T_add, mul_smul, ih, zpow_add, zpow_neg_one, Units.val_mul,
        Module.End.mul_apply]
      congr 1
      refine φ.injective ?_
      rw [← hT, ← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
      exact (φ.apply_symm_apply (ι m)).symm

/-- A nonzero Laurent polynomial that vanishes on an automorphism puts all its integral powers in
a finite-dimensional algebra of endomorphisms. -/
lemma exists_finite_algebra (φ : V ≃ₗ[ℚ] V) {s : ℚ[T;T⁻¹]} (hs : s ≠ 0)
    (h0 : laurentAction φ s = 0) :
    ∃ A : Subalgebra ℚ (Module.End ℚ V), Module.Finite ℚ A ∧ ∀ p, laurentAction φ p ∈ A := by
  have haeval : ∀ p : Polynomial ℚ, laurentAction φ (Polynomial.toLaurent p) =
      Polynomial.aeval φ.toLinearMap p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul,
        Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, laurentAction_T, zpow_natCast, Units.val_pow_eq_pow_val,
        show (C a : ℚ[T;T⁻¹]) = algebraMap ℚ _ a from rfl, AlgHom.commutes]
      rfl
  obtain ⟨k, p, hp⟩ := exists_T_pow s
  have hp0 : p ≠ 0 := fun h => hs (by
    rw [h, map_zero] at hp
    exact (isUnit_T _).mul_left_eq_zero.1 hp.symm)
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at hpq
  have hq0 : Polynomial.aeval φ.toLinearMap q = 0 := by
    have h1 : laurentAction φ (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, h0, zero_mul]
    rw [haeval, hpq, map_mul, map_pow, Polynomial.aeval_X] at h1
    have hu : IsUnit (φ.toLinearMap : Module.End ℚ V) :=
      (LinearMap.GeneralLinearGroup.ofLinearEquiv φ).isUnit
    exact (hu.pow _).mul_right_eq_zero.1 h1
  have hint : IsIntegral ℚ (φ.toLinearMap : Module.End ℚ V) :=
    ⟨q * Polynomial.C q.leadingCoeff⁻¹,
      Polynomial.monic_mul_leadingCoeff_inv (fun h => hq (by simp [h])),
      by rw [← Polynomial.aeval_def, map_mul, hq0, zero_mul]⟩
  set A := Algebra.adjoin ℚ {(φ.toLinearMap : Module.End ℚ V)}
  have hφ : (φ.toLinearMap : Module.End ℚ V) ∈ A := Algebra.self_mem_adjoin_singleton ℚ _
  have hpoly : ∀ r : Polynomial ℚ, Polynomial.aeval φ.toLinearMap r ∈ A := fun r => by
    rw [show A = _ from Algebra.adjoin_singleton_eq_range_aeval ℚ _]
    exact ⟨r, rfl⟩
  have hinv : (φ.symm.toLinearMap : Module.End ℚ V) ∈ A := by
    have e : (φ.symm.toLinearMap : Module.End ℚ V) =
        (-(q.coeff 0)⁻¹) • Polynomial.aeval φ.toLinearMap q.divX := by
      have h1 := hq0
      rw [← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C] at h1
      refine LinearMap.ext fun v => φ.injective ?_
      have h2 : φ (Polynomial.aeval φ.toLinearMap q.divX v) + q.coeff 0 • v = 0 := by
        simpa using LinearMap.congr_fun h1 v
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
        map_smul]
      rw [eq_neg_of_add_eq_zero_left h2, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hq]
    rw [e]
    exact A.smul_mem (hpoly _) _
  refine ⟨A, Module.Finite.of_fg hint.fg_adjoin_singleton, fun r => ?_⟩
  induction r using LaurentPolynomial.induction_on' with
  | add r r' hr hr' => rw [map_add]; exact A.add_mem hr hr'
  | C_mul_T n c =>
    rw [map_mul, laurentAction_T, show (C c : ℚ[T;T⁻¹]) = algebraMap ℚ _ c from rfl,
      AlgHom.commutes]
    refine A.mul_mem (A.algebraMap_mem c) ?_
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact A.pow_mem hφ m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact A.pow_mem hinv m

/-- The rational space is finite-dimensional and the extension of the Fitting ideal is generated
by the characteristic polynomial. -/
theorem finite_and_map_fittingIdeal_eq_span_charpoly (φ : V ≃ₗ[ℚ] V) (ι : M →+ V)
    (hT : ∀ m, ι ((T 1 : ℤ[T;T⁻¹]) • m) = φ (ι m))
    (hker : ∀ m, ι m = 0 → ∃ N : ℕ, N ≠ 0 ∧ N • m = 0) (hspan : span ℚ (Set.range ι) = ⊤)
    (hne : fittingIdeal ℤ[T;T⁻¹] M ≠ ⊥) :
    ∃ h : Module.Finite ℚ V, (fittingIdeal ℤ[T;T⁻¹] M).map laurentIntToRat = Ideal.span
      {Polynomial.toLaurent (@LinearMap.charpoly ℚ _ _ _ _ _ h φ.toLinearMap)} := by
  classical
  let Λ := laurentAction φ
  let : Module ℚ[T;T⁻¹] V := Module.compHom V Λ.toRingHom
  have hsmul : ∀ (s : ℚ[T;T⁻¹]) (v : V), s • v = Λ s v := fun _ _ => rfl
  have hι : ∀ r m, ι (r • m) = laurentIntToRat r • ι m := apply_smul_eq φ ι hT
  have hC : ∀ (q : ℚ) (v : V), (C q : ℚ[T;T⁻¹]) • v = q • v := fun q v => by
    rw [hsmul, show (C q : ℚ[T;T⁻¹]) = algebraMap ℚ _ q from rfl, AlgHom.commutes]
    rfl
  obtain ⟨n, x, hx⟩ : ∃ (n : ℕ) (x : Fin n → M), span ℤ[T;T⁻¹] (Set.range x) = ⊤ := by
    by_contra hx
    exact hne (le_bot_iff.1 (Ideal.span_le.2 fun e ⟨k, y, B, hy, _⟩ => (hx ⟨k, y, hy⟩).elim))
  obtain ⟨d, hdmem, hd⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let v : Fin n → V := ι ∘ x
  have hv : span ℚ[T;T⁻¹] (Set.range v) = ⊤ := by
    have hι' : ∀ m, ι m ∈ span ℚ[T;T⁻¹] (Set.range v) := fun m => by
      obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ[T;T⁻¹]).1
        (hx ▸ mem_top : m ∈ span ℤ[T;T⁻¹] (Set.range x))
      rw [map_sum]
      exact sum_mem fun i _ => hι (c i) (x i) ▸ smul_mem _ _ (subset_span ⟨i, rfl⟩)
    refine eq_top_iff'.2 fun y => ?_
    induction (hspan ▸ mem_top : y ∈ span ℚ (Set.range ι)) using span_induction with
    | mem y hy => obtain ⟨m, rfl⟩ := hy; exact hι' m
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul q y _ hy => exact hC q y ▸ smul_mem _ _ hy
  have hd0 : laurentIntToRat d ≠ 0 := fun h => hd (AddMonoidAlgebra.ext (Finsupp.ext fun k => by
    simpa using congrArg (fun p : ℚ[T;T⁻¹] => p.coeff k) h))
  have hzero : Λ (laurentIntToRat d) = 0 := LinearMap.ext fun y => by
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℚ[T;T⁻¹]).1
      (hv ▸ mem_top : y ∈ span ℚ[T;T⁻¹] (Set.range v))
    rw [← hsmul, Finset.smul_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_comm, show v i = ι (x i) from rfl, ← hι,
      smul_eq_zero_of_mem_fittingIdeal hdmem, map_zero,
      smul_zero]
  obtain ⟨A, hA, hΛA⟩ := exists_finite_algebra φ hd0 hzero
  have hfin : Module.Finite ℚ V := by
    let L : (Fin n → A) →ₗ[ℚ] V :=
      { toFun := fun f => ∑ j, (f j : Module.End ℚ V) (v j)
        map_add' := fun f g => by simp [Finset.sum_add_distrib]
        map_smul' := fun q f => by simp [Finset.smul_sum] }
    refine Module.Finite.of_surjective L fun y => ?_
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℚ[T;T⁻¹]).1
      (hv ▸ mem_top : y ∈ span ℚ[T;T⁻¹] (Set.range v))
    exact ⟨fun j => ⟨Λ (c j), hΛA _⟩, rfl⟩
  refine ⟨hfin, ?_⟩
  let b := Module.finBasis ℚ V
  have hb : span ℚ[T;T⁻¹] (Set.range b) = ⊤ := eq_top_iff'.2 fun y => by
    rw [← b.sum_repr y]
    exact sum_mem fun i _ => hC _ (b i) ▸ smul_mem _ _ (subset_span ⟨i, rfl⟩)
  let P : Matrix _ _ ℚ[T;T⁻¹] :=
    (LinearMap.toMatrix b b φ.toLinearMap).charmatrix.transpose.map Polynomial.toLaurent
  have hPdet : P.det = Polynomial.toLaurent φ.toLinearMap.charpoly := by
    rw [← LinearMap.charpoly_toMatrix φ.toLinearMap b, Matrix.charpoly,
      ← Matrix.det_transpose (Matrix.charmatrix _), RingHom.map_det]
    rfl
  have hφ : ∀ y, φ y = (T 1 : ℚ[T;T⁻¹]) • y := fun y => by
    rw [hsmul, laurentAction_T, zpow_one]; rfl
  have hP : ∀ k l, P k l = (if l = k then T 1 else 0) -
      C (LinearMap.toMatrix b b φ.toLinearMap l k) := fun k l => by
    simp only [P, Matrix.map_apply, Matrix.transpose_apply]
    by_cases h : l = k
    · subst h; simp
    · simp [h]
  have hrow : ∀ k, ∑ l, P k l • b l = 0 := fun k => by
    simp only [hP, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hC, LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    rw [sub_eq_zero, ← hφ]
    exact (b.sum_repr _).symm
  have hchar : fittingIdeal ℚ[T;T⁻¹] V = Ideal.span {P.det} := by
    rw [fittingIdeal_eq_relationDetIdeal b hb]
    refine le_antisymm (Ideal.span_le.2 ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (det_mem_relationDetIdeal P hrow))
    rintro e ⟨B, hB, rfl⟩
    let U : Submodule ℚ[T;T⁻¹] (Fin (Module.finrank ℚ V) → ℚ[T;T⁻¹]) := span _ (Set.range P)
    let g : V →ₗ[ℚ] (_ ⧸ U) := b.constr ℚ fun l => U.mkQ (Pi.single l 1)
    have hsingle : ∀ w : Fin (Module.finrank ℚ V) → ℚ[T;T⁻¹], ∑ l, w l • Pi.single l 1 = w :=
      fun w => funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    have hgb : ∀ l, g (b l) = U.mkQ (Pi.single l 1) := fun l => b.constr_basis ℚ _ l
    have hg1 : ∀ y, g (φ y) = (T 1 : ℚ[T;T⁻¹]) • g y := by
      suffices g ∘ₗ φ.toLinearMap = (LinearMap.restrictScalars ℚ
          (DistribSMul.toLinearMap ℚ[T;T⁻¹] _ (T 1 : ℚ[T;T⁻¹]))) ∘ₗ g from
        LinearMap.congr_fun this
      refine b.ext fun k => ?_
      have h0 : U.mkQ (∑ l, P k l • Pi.single l 1) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [hsingle]
        exact subset_span (Set.mem_range_self k)
      rw [map_sum] at h0
      simp only [map_smul] at h0
      simp only [hP, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, sub_eq_zero] at h0
      show g (φ (b k)) = (T 1 : ℚ[T;T⁻¹]) • g (b k)
      rw [hgb, h0, ← b.sum_repr (φ (b k)), map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hgb, LinearMap.toMatrix_apply, ← algebraMap_smul ℚ[T;T⁻¹]]
      rfl
    have hg : ∀ (s : ℚ[T;T⁻¹]) (y : V), g (s • y) = s • g y := fun s => by
      induction s using LaurentPolynomial.induction_on' with
      | add p q hp hq => intro y; rw [add_smul, map_add, hp, hq, add_smul]
      | C_mul_T m a =>
        intro y
        rw [mul_smul, hC, map_smul, mul_smul,
          show (C a : ℚ[T;T⁻¹]) = algebraMap ℚ _ a from rfl, algebraMap_smul]
        congr 1
        induction m using Int.induction_on generalizing y with
        | zero => simp
        | succ m ih => rw [T_add, mul_smul, ih, mul_smul, ← hφ, hg1]
        | pred m ih =>
          rw [sub_eq_add_neg, T_add, mul_smul, ih, mul_smul]
          congr 1
          have h := hg1 ((T (-1) : ℚ[T;T⁻¹]) • y)
          rw [hφ, ← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul] at h
          rw [h, ← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
    have hmem : ∀ k, B k ∈ U := fun k => by
      have h := congrArg g (hB k)
      rw [map_sum, map_zero] at h
      simp only [hg, hgb, ← map_smul, ← map_sum] at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      rwa [hsingle] at h
    choose Q hQ using fun k => (mem_span_range_iff_exists_fun ℚ[T;T⁻¹]).1 (hmem k)
    have e : B = Matrix.of Q * P := by
      ext k l
      rw [← hQ k, Matrix.mul_apply, Finset.sum_apply]
      rfl
    rw [e, Matrix.det_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hbase : fittingIdeal ℚ[T;T⁻¹] V = (fittingIdeal ℤ[T;T⁻¹] M).map laurentIntToRat := by
    rw [fittingIdeal_eq_relationDetIdeal v hv, fittingIdeal_eq_relationDetIdeal x hx]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.map_le_iff_le_comap.2 ?_)
    · rintro e ⟨B, hB, rfl⟩
      obtain ⟨N, R, hN, hR⟩ := exists_matrix_laurentIntToRat_eq B
      have hrel : ∀ k, ι (∑ j, R k j • x j) = 0 := fun k => by
        rw [map_sum]
        simp only [hι, hR, mul_smul, ← Finset.smul_sum]
        rw [show ∑ j, B k j • ι (x j) = 0 from hB k, smul_zero]
      choose K hK hK0 using fun k => hker _ (hrel k)
      have hdet : (Matrix.of fun k j => (K k : ℤ[T;T⁻¹]) * R k j).det ∈
          relationDetIdeal (R := ℤ[T;T⁻¹]) x := by
        refine det_mem_relationDetIdeal _ fun k => ?_
        simp only [Matrix.of_apply, mul_smul, ← Finset.smul_sum]
        rw [Nat.cast_smul_eq_nsmul, hK0]
      have hc : (∏ k, (K k : ℚ[T;T⁻¹])) * (N : ℚ[T;T⁻¹]) ^ n * B.det =
          laurentIntToRat (Matrix.of fun k j => (K k : ℤ[T;T⁻¹]) * R k j).det := by
        rw [Matrix.det_mul_column, map_mul, map_prod, mul_assoc, RingHom.map_det]
        congr 1
        · simp
        · rw [show laurentIntToRat.mapMatrix R = (N : ℚ[T;T⁻¹]) • B from Matrix.ext hR,
            Matrix.det_smul, Fintype.card_fin]
      have hunit : ∀ m : ℕ, m ≠ 0 → IsUnit (m : ℚ[T;T⁻¹]) := fun m hm => by
        rw [← map_natCast (C : ℚ →+* ℚ[T;T⁻¹])]
        exact (Nat.cast_ne_zero.2 hm).isUnit.map C
      refine (Ideal.unit_mul_mem_iff_mem _ (IsUnit.mul ?_ ((hunit N hN).pow n))).1
        (hc ▸ Ideal.mem_map_of_mem _ hdet)
      exact IsUnit.prod_iff.2 fun k _ => hunit _ (hK k)
    · refine Ideal.span_le.2 ?_
      rintro e ⟨B, hB, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.map_det]
      refine det_mem_relationDetIdeal _ fun k => ?_
      have := congrArg ι (hB k)
      rw [map_sum, map_zero] at this
      simpa [hι, v] using this
  rw [← hbase, hchar, hPdet]

/-- The rational space is finite-dimensional and the generator of the Fitting ideal is the
characteristic polynomial, up to a unit. -/
theorem finite_and_associated_charpoly (φ : V ≃ₗ[ℚ] V) (ι : M →+ V)
    (hT : ∀ m, ι ((T 1 : ℤ[T;T⁻¹]) • m) = φ (ι m))
    (hker : ∀ m, ι m = 0 → ∃ N : ℕ, N ≠ 0 ∧ N • m = 0) (hspan : span ℚ (Set.range ι) = ⊤)
    {d : ℤ[T;T⁻¹]} (hd : d ≠ 0) (hfit : fittingIdeal ℤ[T;T⁻¹] M = Ideal.span {d}) :
    ∃ h : Module.Finite ℚ V, Associated (laurentIntToRat d)
      (Polynomial.toLaurent (@LinearMap.charpoly ℚ _ _ _ _ _ h φ.toLinearMap)) := by
  obtain ⟨h, hmap⟩ := finite_and_map_fittingIdeal_eq_span_charpoly φ ι hT hker hspan
    (by rwa [hfit, Ne, Ideal.span_singleton_eq_bot])
  refine ⟨h, Ideal.span_singleton_eq_span_singleton.1 ?_⟩
  rwa [hfit, Ideal.map_span, Set.image_singleton] at hmap

end Canon

end
