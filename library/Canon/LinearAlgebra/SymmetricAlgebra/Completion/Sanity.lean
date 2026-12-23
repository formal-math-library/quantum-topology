import Canon.LinearAlgebra.SymmetricAlgebra.Completion
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace CompletedSymmetricAlgebra.Sanity

open Finset

variable {R : Type*} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- In `Ŝ(V)` the element `1 - x`, `x ∈ V`, is a unit (inverse `∑ xᵏ`); it is not one in `S(V)`. -/
theorem isUnit_one_sub_ι (x : V) :
    IsUnit (1 - algebraMap (SymmetricAlgebra R V) (CompletedSymmetricAlgebra R V)
      (SymmetricAlgebra.ι R V x)) := by
  let I := RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V))
  have hpow : ∀ n, SymmetricAlgebra.ι R V x ^ n ∈ I ^ n := fun n ↦
    Ideal.pow_mem_pow (by simp only [RingHom.mem_ker, SymmetricAlgebra.algebraMapInv_ι, I]) n
  let f : AdicCompletion.AdicCauchySequence I (SymmetricAlgebra R V) :=
    AdicCompletion.AdicCauchySequence.mk I _
      (fun n ↦ ∑ k ∈ Finset.range n, SymmetricAlgebra.ι R V x ^ k) fun n ↦ by
        rw [SModEq.sub_mem, Finset.sum_range_succ, sub_add_cancel_left, neg_mem_iff,
          smul_eq_mul, Ideal.mul_top]
        exact hpow n
  refine isUnit_iff_exists_inv.mpr ⟨AdicCompletion.mkₐ I f, AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
  have hf : f.val n = ∑ k ∈ Finset.range n, SymmetricAlgebra.ι R V x ^ k := rfl
  have key : (1 - SymmetricAlgebra.ι R V x) * (∑ k ∈ Finset.range n, SymmetricAlgebra.ι R V x ^ k)
      - 1 ∈ I ^ n := by
    rw [mul_neg_geom_sum, sub_sub_cancel_left, neg_mem_iff]
    exact hpow n
  have hq := Ideal.Quotient.eq.mpr key
  rw [map_mul, map_sub, map_one] at hq
  simp only [map_mul, map_sub, map_one]
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mkₐ, hf,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact hq

/-- Over a nontrivial ring, `Ŝ(V)` is not the zero ring (it maps onto `S(V) ⧸ I = R`). -/
theorem nontrivial [Nontrivial R] : Nontrivial (CompletedSymmetricAlgebra R V) := by
  have hI : RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V)) ^ 1 ≠ ⊤ := by
    rw [pow_one, Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  exact (AdicCompletion.evalₐ _ 1).toRingHom.domain_nontrivial

/-- At level `n`, `Ŝ(f) g` is the class of `S(f) y` when `g` is the class of `y`. -/
theorem evalₐ_map_of_evalₐ_eq {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)
    {n : ℕ} {g : CompletedSymmetricAlgebra R V} {y : SymmetricAlgebra R V}
    (h : AdicCompletion.evalₐ _ n g = Ideal.Quotient.mk _ y) :
    AdicCompletion.evalₐ _ n (map R f g) =
      Ideal.Quotient.mk _ (SymmetricAlgebra.lift (SymmetricAlgebra.ι R W ∘ₗ f) y) := by
  rw [map, AdicCompletion.evalₐ_liftAlgHom]
  · simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply, h,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]
  · intro m n hle
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
    have hm : AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ y := by
      rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right hle), hy,
        ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
        ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
        AdicCompletion.eval_apply, AdicCompletion.eval_apply,
        ← AdicCompletion.transitionMap_comp_eval_apply _ _ hle x]
      induction x.1 n using Submodule.Quotient.induction_on with
      | H y => rfl
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← hy, hm,
      Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply,
      Ideal.Quotient.factor_mk]

/-- At level `n`, `Ŝ(f)` on the image of `y ∈ S(V)` is the class of `S(f) y`. -/
theorem evalₐ_map_of {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (n : ℕ)
    (y : SymmetricAlgebra R V) :
    AdicCompletion.evalₐ _ n (map R f (AdicCompletion.of _ _ y)) =
      Ideal.Quotient.mk _ (SymmetricAlgebra.lift (SymmetricAlgebra.ι R W ∘ₗ f) y) :=
  evalₐ_map_of_evalₐ_eq f (AdicCompletion.evalₐ_of _ n y)

/-- The completed coproduct extends that of `S(V)`: `Δ(x) = (x, 0) + (0, x)` in `Ŝ(V × V)`, i.e.
`x ⊗ 1 + 1 ⊗ x`, for `x ∈ V` (both slots, not only one). -/
theorem comul_of_ι (v : V) :
    comul R (AdicCompletion.of _ _ (SymmetricAlgebra.ι R V v)) =
      AdicCompletion.of _ _ (SymmetricAlgebra.ι R (V × V) (v, 0)) +
        AdicCompletion.of _ _ (SymmetricAlgebra.ι R (V × V) (0, v)) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [comul, evalₐ_map_of, map_add, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, ← map_add,
    ← map_add, SymmetricAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, LinearMap.coe_inl,
    LinearMap.coe_inr, Prod.mk_add_mk, add_zero, zero_add]

/-- The counit extends that of `S(V)`: on the image of `y ∈ S(V)` it is the constant term of `y`
(so `ε(x) = 0` for `x ∈ V` and `ε(1) = 1`). -/
theorem counit_of (y : SymmetricAlgebra R V) :
    counit R (AdicCompletion.of _ _ y : CompletedSymmetricAlgebra R V) =
      SymmetricAlgebra.algebraMapInv y :=
  AdicCompletion.kerProj_of _ y

/-- The truncated exponential is multiplicative modulo `J ^ n` on elements of `J`,
`e_n(a) e_n(b) ≡ e_n(a + b)` with `e_n(t) = ∑_{k < n} tᵏ / k!` (binomial theorem; the terms
`aⁱ bʲ` with `i + j ≥ n` lie in `J ^ n`). -/
theorem sum_exp_mul_sum_exp_sub_mem [Algebra ℚ R] {S : Type*} [CommRing S] [Algebra R S]
    (J : Ideal S) {a b : S} (ha : a ∈ J) (hb : b ∈ J) (n : ℕ) :
    (∑ i ∈ range n, algebraMap ℚ R (i.factorial : ℚ)⁻¹ • a ^ i) *
        (∑ j ∈ range n, algebraMap ℚ R (j.factorial : ℚ)⁻¹ • b ^ j) -
      ∑ k ∈ range n, algebraMap ℚ R (k.factorial : ℚ)⁻¹ • (a + b) ^ k ∈ J ^ n := by
  set c : ℕ → R := fun i ↦ algebraMap ℚ R (i.factorial : ℚ)⁻¹ with hc
  have hk : ∀ k, c k • (a + b) ^ k =
      ∑ m ∈ range (k + 1), (c m • a ^ m) * (c (k - m) • b ^ (k - m)) := fun k ↦ by
    rw [add_pow, smul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [smul_mul_smul_comm, mul_comm _ ((k.choose m : ℕ) : S), ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
    congr 1
    rw [hc, ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul,
      Nat.cast_choose ℚ (mem_range_succ_iff.mp hm)]
    congr 1
    field_simp
  have hflip := sum_range_diag_flip n fun i j ↦ (c i • a ^ i) * (c j • b ^ j)
  beta_reduce at hflip
  rw [sum_congr rfl fun k _ ↦ hk k, hflip, sum_mul_sum, ← sum_sub_distrib]
  refine Ideal.sum_mem _ fun i hi ↦ ?_
  rw [← sum_sdiff_eq_sub (range_subset_range.mpr (Nat.sub_le n i))]
  refine Ideal.sum_mem _ fun j hj ↦ ?_
  have hij : n ≤ i + j := by
    simp only [mem_sdiff, mem_range, not_lt] at hj
    omega
  refine Ideal.pow_le_pow_right hij ?_
  rw [pow_add]
  exact Ideal.mul_mem_mul
    (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ha i))
    (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hb j))

/-- Over a `ℚ`-algebra, `exp(x) = ∑ₖ xᵏ / k!` exists in `Ŝ(V)` for every `x ∈ V`, i.e.
the truncations `∑_{k < n} xᵏ / k!` form an adic Cauchy sequence (so the hypothesis of
`isGroupLike_of_evalₐ_eq_exp` is satisfiable). -/
theorem exists_evalₐ_eq_exp [Algebra ℚ R] (x : V) :
    ∃ g : CompletedSymmetricAlgebra R V, ∀ n, AdicCompletion.evalₐ _ n g = Ideal.Quotient.mk _
      (∑ k ∈ range n, algebraMap ℚ R (k.factorial : ℚ)⁻¹ • SymmetricAlgebra.ι R V x ^ k) := by
  let I := RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V))
  have hpow : ∀ n, SymmetricAlgebra.ι R V x ^ n ∈ I ^ n := fun n ↦
    Ideal.pow_mem_pow (by simp only [RingHom.mem_ker, SymmetricAlgebra.algebraMapInv_ι, I]) n
  let f : AdicCompletion.AdicCauchySequence I (SymmetricAlgebra R V) :=
    AdicCompletion.AdicCauchySequence.mk I _ (fun n ↦ ∑ k ∈ range n,
      algebraMap ℚ R (k.factorial : ℚ)⁻¹ • SymmetricAlgebra.ι R V x ^ k) fun n ↦ by
        rw [SModEq.sub_mem, sum_range_succ, sub_add_cancel_left, neg_mem_iff, smul_eq_mul,
          Ideal.mul_top]
        exact Submodule.smul_of_tower_mem _ _ (hpow n)
  exact ⟨AdicCompletion.mkₐ I f, fun n ↦ AdicCompletion.evalₐ_mkₐ _ _ _⟩

/-- Test, direction `exp ⇒ group-like`, over a `ℚ`-algebra: `exp(x)`, `x ∈ V` (the element whose
truncation at every level `n` is `∑_{k < n} xᵏ / k!`), is group-like: `Δ g = g ⊗ 1 · 1 ⊗ g`, with
`g ⊗ 1 = Ŝ(inl) g` and `1 ⊗ g = Ŝ(inr) g` in `Ŝ(V × V)`, and `ε g = 1`. -/
theorem isGroupLike_of_evalₐ_eq_exp [Algebra ℚ R] (x : V) (g : CompletedSymmetricAlgebra R V)
    (hg : ∀ n, AdicCompletion.evalₐ _ n g = Ideal.Quotient.mk _
      (∑ k ∈ range n, algebraMap ℚ R (k.factorial : ℚ)⁻¹ • SymmetricAlgebra.ι R V x ^ k)) :
    comul R g = map R (LinearMap.inl R V V) g * map R (LinearMap.inr R V V) g ∧
      counit R g = 1 := by
  have hJ : ∀ v, SymmetricAlgebra.ι R (V × V) v ∈
      RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V × V)) := fun v ↦ by
    simp only [RingHom.mem_ker, SymmetricAlgebra.algebraMapInv_ι]
  refine ⟨AdicCompletion.ext_evalₐ fun n ↦ ?_, ?_⟩
  · rw [map_mul, comul, evalₐ_map_of_evalₐ_eq _ (hg n), evalₐ_map_of_evalₐ_eq _ (hg n),
      evalₐ_map_of_evalₐ_eq _ (hg n), ← map_mul, eq_comm, Ideal.Quotient.eq]
    simp only [map_sum, map_smul, map_pow, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.add_apply, LinearMap.coe_inl, LinearMap.coe_inr, map_add]
    exact sum_exp_mul_sum_exp_sub_mem _ (hJ _) (hJ _) n
  · have h1 : AdicCompletion.evalOneₐ _ g = 1 := by
      rw [← AdicCompletion.factorₐ_evalₐ_one, hg 1]
      simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
        one_smul]
    rw [counit, AdicCompletion.kerProj, AlgHom.comp_apply, AlgHom.restrictScalars_apply, h1,
      map_one]

end CompletedSymmetricAlgebra.Sanity
