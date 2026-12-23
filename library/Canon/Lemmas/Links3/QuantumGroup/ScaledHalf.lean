/-
The lattice dual to Lusztig's integral form along a PBW basis, in the positive half of the generic
quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.QPochhammerFactorial
import Canon.Lemmas.QuantumGroup.LusztigPBW.Integral
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid
import Canon.Published3.QuantumGroup.DualIntegralForm

/-!
# The scaled PBW monomials of the positive half

Let `U` be the quantum group of a Cartan datum of finite type over `ℚ(X)` at the parameter
`v = X⁻¹`, and `A = ℤ[X, X⁻¹]`. The elements of Lusztig's algebra `f` that pair with his integral
form `A_f` in `A` form a subalgebra, the dual integral form. Its image `V⁺` in `U` under `θ_i ↦ E_i`
is spanned over `A` by the products `(q; q)_n E^(n)` along every longest reduced word, where `q` is
`v ^ 2`, because the monomials `E^(n)` are a basis of `A_f` and orthogonal for Lusztig's form.

## Main results

* `Published3.ScaledForm.positiveHalf`: the image `V⁺` of the dual integral form.
* `Published3.ScaledForm.positiveHalf_eq_span`: it is spanned by the elements `(q; q)_n E^(n)`.
* `Published3.ScaledForm.smul_der_mem`, `Published3.ScaledForm.smul_derRight_mem`: the skew
  derivations, divided by `1 - X ^ (2 d_i)`, preserve the dual integral form.
-/

noncomputable section

namespace Published3.ScaledForm

open _root_.QuantumGroup _root_.QuantumGroup.LusztigAlgebraB LusztigAlgebra
open _root_.QuantumGroup.LusztigFree (vParameter)

variable {I : Type*} {C : CartanDatum I}

/-- The skew derivation `_i r`, divided by `1 - q_i ^ 2`, preserves the dual integral form: it is
adjoint to the left multiplication by `θ_i`. -/
theorem smul_der_mem (i : I) {x : LusztigAlgebraB C} (hx : x ∈ dualIntegralForm C) :
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • der C i x ∈ dualIntegralForm C := by
  intro y hy
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, form_symm, ← form_theta_mul, form_symm]
  exact hx _ (mul_mem (theta_mem_integralForm C _ i) hy)

/-- The anti-involution `*` preserves the dual integral form. -/
theorem star_mem {x : LusztigAlgebraB C} (hx : x ∈ dualIntegralForm C) :
    star C x ∈ dualIntegralForm C := fun y hy => by
  rw [← LusztigAlgebraB.star_star C y, form_star]
  exact hx _ (star_mem_dividedPowerSubalgebra C _ hy)

/-- The skew derivation `r_i`, divided by `1 - q_i ^ 2`, preserves the dual integral form. -/
theorem smul_derRight_mem (i : I) {x : LusztigAlgebraB C} (hx : x ∈ dualIntegralForm C) :
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ • derRight C i x ∈ dualIntegralForm C := by
  have h := star_mem (smul_der_mem i (star_mem hx))
  rwa [map_smul, der_star, LusztigAlgebraB.star_star] at h

/-- Let `y` be an orthogonal family in `f` with nonzero square lengths `N n` that spans the integral
form over `ℤ[q, q⁻¹]` and `f` over `ℚ(q)`. Then the elements `y n / N n` span the dual integral
form. -/
theorem dualIntegralForm_eq_span {ι : Type*} [DecidableEq ι] {y : ι → LusztigAlgebraB C}
    {N : ι → RatFunc ℚ} (hN : ∀ n, N n ≠ 0)
    (hy : ∀ n m, form C (y n) (y m) = if n = m then N n else 0)
    (hint : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range y) =
      Subalgebra.toSubmodule (integralForm C))
    (hspan : Submodule.span (RatFunc ℚ) (Set.range y) = ⊤) :
    Subalgebra.toSubmodule (dualIntegralForm C) =
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n => (N n)⁻¹ • y n) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · have hx1 : x ∈ Submodule.span (RatFunc ℚ) (Set.range y) := hspan ▸ Submodule.mem_top
    obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx1
    have hl : ∀ n, l n * N n ∈ laurentSubalgebra ℤ ℚ := fun n => by
      have h1 : y n ∈ integralForm C := by
        rw [← Subalgebra.mem_toSubmodule, ← hint]
        exact Submodule.subset_span ⟨n, rfl⟩
      have h2 := hx _ h1
      rw [Finsupp.sum, map_sum, LinearMap.sum_apply] at h2
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hy, mul_ite, mul_zero] at h2
      rw [Finset.sum_ite_eq'] at h2
      by_cases hn : n ∈ l.support
      · rwa [if_pos hn] at h2
      · rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
        exact zero_mem _
    refine sum_mem fun n _ => ?_
    have h3 : l n • y n = (⟨l n * N n, hl n⟩ : laurentSubalgebra ℤ ℚ) • ((N n)⁻¹ • y n) := by
      rw [Subalgebra.smul_def, smul_smul, mul_assoc, mul_inv_cancel₀ (hN n), mul_one]
    show l n • y n ∈ _
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩ z hz
    rw [← Subalgebra.mem_toSubmodule, ← hint] at hz
    obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Finsupp.sum, map_sum]
    have h4 : ∀ m ∈ l.support, form C (y n) (l m • y m) =
        if n = m then (l m : RatFunc ℚ) * N n else 0 := fun m _ => by
      rw [Subalgebra.smul_def, map_smul, smul_eq_mul, hy, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq]
    split_ifs
    · rw [mul_left_comm, inv_mul_cancel₀ (hN n), mul_one]
      exact (l n).2
    · rw [mul_zero]
      exact zero_mem _

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)

/-- Along a longest reduced word the monomials `E^(n)` come from a basis of Lusztig's integral form
`A_f` that is orthogonal for his form on `f`. -/
theorem exists_pbw {w : List I} (hw : C.IsLongestWord w) :
    ∃ y : (Fin w.length → ℕ) → LusztigAlgebraB C,
      (∀ n, toUq hC (y n) = Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n) ∧
      (∀ n m, form C (y n) (y m) = if n = m then ∏ r : Fin w.length, ∏ s ∈ Finset.range (n r),
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get r)) ^ (2 * (s + 1)))⁻¹ else 0) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range y) =
        Subalgebra.toSubmodule (integralForm C) ∧
      Submodule.span (RatFunc ℚ) (Set.range y) = ⊤ := by
  have hmem : ∀ n, ∃ x, toUq hC x = Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n :=
    fun n => by
    have h1 : Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n ∈
        LinearMap.range (toUq hC).toLinearMap := by
      rw [range_toUq, Uq.posSub_eq_posPart]
      unfold Uq.posDividedMonomial Uq.posRootVector
      refine Subalgebra.list_prod_mem _ fun z hz => ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hz)
      rw [dividedPowerB]
      refine Subalgebra.smul_mem _ (pow_mem ?_ _) _
      rw [Uq.rootVectorE_eq_braidWord hC inv_mk0_X_pow_ne_one]
      exact (Uq.braidWord_take_E_mem_posPart hC inv_mk0_X_pow_ne_one hw.1 r).1
    exact h1
  choose y hy using hmem
  have hyP : Set.range y = star C '' pbwMonomials C w := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact ⟨star C (y n), (mem_pbwMonomials_iff_toUq_star hC w _).mpr
        ⟨n, by rw [LusztigAlgebraB.star_star]; exact hy n⟩, LusztigAlgebraB.star_star C _⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨n, hn⟩ := (mem_pbwMonomials_iff_toUq_star hC w _).mp hp
      exact ⟨n, toUq_injective hC ((hy n).trans hn.symm)⟩
  refine ⟨y, hy, fun n m => ?_, ?_, ?_⟩
  · rw [← form_star]
    exact form_eq_of_toUq_star_eq hC hw.1 (by rw [LusztigAlgebraB.star_star]; exact hy n)
      (by rw [LusztigAlgebraB.star_star]; exact hy m)
  · have h1 : ((star C).restrictScalars (laurentSubalgebra ℤ ℚ)) '' pbwMonomials C w =
        Set.range y := hyP.symm
    rw [← h1, Submodule.span_image, span_laurent_pbwMonomials hC hw]
    refine le_antisymm ?_ fun x hx => ⟨star C x, star_mem_dividedPowerSubalgebra C _ hx,
      LusztigAlgebraB.star_star C x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact star_mem_dividedPowerSubalgebra C _ hx
  · rw [hyP, Submodule.span_image, span_pbwMonomials hC hw, Submodule.map_top,
      LinearMap.range_eq_top]
    exact fun x => ⟨star C x, LusztigAlgebraB.star_star C x⟩

/-- The factor `(q; q)_n` of the monomial `E^(n)` of a word: the product over the positions `r`,
with letter `i`, of the factors `1 - v_i ^ (2 s)` for `1 ≤ s ≤ n r`, where `v = X⁻¹`. -/
def pochhammer (C : CartanDatum I) (w : List I) (n : Fin w.length → ℕ) : RatFunc ℚ :=
  ∏ r, qPochhammerSelf ((vParameter ^ (2 * C.d (w.get r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) (n r)

/-- The group of the scalars `± v ^ m`, which are units of the ring `ℤ[v, v⁻¹]`. -/
def monomialUnits : Subgroup (RatFunc ℚ)ˣ :=
  Subgroup.closure {-1, vParameter}

/-- `-1` is one of the scalars `± v ^ m`. -/
theorem neg_one_mem_monomialUnits : -1 ∈ monomialUnits :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- `v` is one of the scalars `± v ^ m`. -/
theorem vParameter_mem_monomialUnits : vParameter ∈ monomialUnits :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The scalars `± v ^ m` lie in `ℤ[v, v⁻¹]`. -/
theorem val_mem_of_mem_monomialUnits {c : (RatFunc ℚ)ˣ} (hc : c ∈ monomialUnits) :
    (c : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ := by
  have h : ∀ c ∈ monomialUnits, (c : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ ∧
      ((c⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ := fun c hc => by
    unfold monomialUnits at hc
    induction hc using Subgroup.closure_induction with
    | mem c hc =>
      rcases hc with rfl | rfl
      · simp
      · have h1 := X_zpow_mem_laurentSubalgebra_int 1
        have h2 := X_zpow_mem_laurentSubalgebra_int (-1)
        rw [zpow_one] at h1
        rw [zpow_neg_one] at h2
        exact ⟨by simpa using h2, by simpa using h1⟩
    | one => simp
    | mul a b _ _ ha hb =>
      rw [mul_inv, Units.val_mul, Units.val_mul]
      exact ⟨mul_mem ha.1 hb.1, mul_mem ha.2 hb.2⟩
    | inv a _ ha => exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
  exact (h c hc).1

/-- Two families whose members differ by factors `± v ^ m` have the same span over
`ℤ[v, v⁻¹]`. -/
theorem span_range_eq {M ι : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] {x y : ι → M}
    (h : ∀ n, ∃ c ∈ monomialUnits, x n = (c : RatFunc ℚ) • y n) :
    Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range x) =
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range y) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨n, rfl⟩
    obtain ⟨c, hc, hn⟩ := h n
    rw [hn]
    exact Submodule.smul_mem _ (⟨c, val_mem_of_mem_monomialUnits hc⟩ : laurentSubalgebra ℤ ℚ)
      (Submodule.subset_span ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    obtain ⟨c, hc, hn⟩ := h n
    have h1 : y n = ((c⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x n := by
      rw [hn, smul_smul, Units.inv_mul, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ (⟨_, val_mem_of_mem_monomialUnits (inv_mem hc)⟩ :
      laurentSubalgebra ℤ ℚ) (Submodule.subset_span ⟨n, rfl⟩)

omit [Fintype I] [DecidableEq I] in
/-- The factor `(q; q)_n` is, up to a factor `± v ^ m`, the inverse of the square length of the
monomial `E^(n)` for Lusztig's form. -/
theorem exists_pochhammer_eq (w : List I) (n : Fin w.length → ℕ) : ∃ c ∈ monomialUnits,
    pochhammer C w n = (c : RatFunc ℚ) * (∏ r : Fin w.length, ∏ s ∈ Finset.range (n r),
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get r)) ^ (2 * (s + 1)))⁻¹)⁻¹ := by
  refine ⟨∏ r : Fin w.length, ∏ s ∈ Finset.range (n r),
    (-1 * (vParameter ^ (2 * C.d (w.get r))) ^ (s + 1)), ?_, ?_⟩
  · exact Subgroup.prod_mem _ fun r _ => Subgroup.prod_mem _ fun s _ =>
      mul_mem neg_one_mem_monomialUnits (pow_mem (pow_mem vParameter_mem_monomialUnits _) _)
  · rw [← Finset.prod_inv_distrib, Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← Finset.prod_inv_distrib, Units.coe_prod, ← Finset.prod_mul_distrib, qPochhammerSelf,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hX : (RatFunc.X : RatFunc ℚ) ^ (2 * C.d (w.get r) * (s + 1)) ≠ 0 :=
      pow_ne_zero _ RatFunc.X_ne_zero
    have h1 : ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get r)) ^ (2 * (s + 1)) =
        RatFunc.X ^ (2 * C.d (w.get r) * (s + 1)) := by
      rw [← pow_mul]
      congr 1
      ring
    have h2 : ((vParameter ^ (2 * C.d (w.get r)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (s + 1) =
        (RatFunc.X ^ (2 * C.d (w.get r) * (s + 1)))⁻¹ := by
      rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, ← pow_mul, inv_pow]
    rw [inv_inv, h1, Units.val_mul, Units.val_pow_eq_pow_val (vParameter ^ _), add_comm 1 s, h2,
      Units.val_neg, Units.val_one]
    field_simp
    ring

/-- The positive half `V⁺` of the form: the image in the generic quantum group, under `θ_i ↦ E_i`,
of the lattice of Lusztig's algebra `f` that is dual to his integral form. -/
def positiveHalf : Subalgebra (laurentSubalgebra ℤ ℚ)
    (Uq (RatFunc ℚ) vParameter (RootDatum.rootLattice C)) :=
  (dualIntegralForm C).map ((toUq hC).restrictScalars (laurentSubalgebra ℤ ℚ))

/-- **The PBW basis of the positive half.** Along every longest reduced word the positive half is
spanned by the elements `(q; q)_n E^(n)`. -/
theorem positiveHalf_eq_span {w : List I} (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (positiveHalf hC) =
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun n =>
        pochhammer C w n • Uq.posDividedMonomial (RatFunc ℚ) vParameter C w n) := by
  obtain ⟨y, hy, horth, hint, hspan⟩ := exists_pbw hC hw
  have hN : ∀ n : Fin w.length → ℕ, (∏ r : Fin w.length, ∏ s ∈ Finset.range (n r),
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get r)) ^ (2 * (s + 1)))⁻¹) ≠ 0 := fun n => by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s _ =>
      inv_ne_zero fun h => ?_
    have h1 := inv_mk0_X_pow_ne_one (C.d (w.get r) * (2 * (s + 1)))
      (Nat.mul_ne_zero (C.d_pos _).ne' (by omega))
    rw [sub_eq_zero, ← pow_mul] at h
    refine h1 (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, ← h, inv_one,
      Units.val_one]
  have h1 : Subalgebra.toSubmodule (positiveHalf hC) =
      (Subalgebra.toSubmodule (dualIntegralForm C)).map
        ((toUq hC).restrictScalars (laurentSubalgebra ℤ ℚ)).toLinearMap := rfl
  rw [h1, dualIntegralForm_eq_span hN horth hint hspan, Submodule.map_span, ← Set.range_comp]
  refine (span_range_eq fun n => ?_).symm
  obtain ⟨c, hc, h⟩ := exists_pochhammer_eq (C := C) w n
  refine ⟨c, hc, ?_⟩
  rw [h, mul_smul, ← hy, ← map_smul]
  rfl

end Published3.ScaledForm

end
