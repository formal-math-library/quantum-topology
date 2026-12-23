/-
Bar-invariant elements of the integral form of `U̇` are determined modulo `q`.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Limit
import Canon.Lemmas.QuantumGroup.LowestHighest.PlusMinus
import Canon.Lemmas.LinearAlgebra.SubringSpan

/-!
# Bar-invariant elements of the integral form modulo `q`

The products `b⁺ b'⁻ 1_lam` of members of the canonical basis of `f` span the integral form
`AU̇ 1_lam` over `ℤ[q, q⁻¹]`, and `b⁺ b'⁻ (1 ⊗ 1)` is `b ⊗ b'` modulo tensors of lower weights.  So
the coefficients of a bar-invariant element `u` of the integral form at the highest products that
occur in it are the coefficients of `u (1 ⊗ 1)` at `q = 0`.

## Main definitions and results

* `QuantumGroup.LowestHighest.IsBelow`: the order on the pairs of members of the canonical basis.
* `QuantumGroup.LowestHighest.eq_zero_of_toTensor_fromTensor_eq_zero`: the products `b⁺ b'⁻ 1_lam`
  are linearly independent.
* `QuantumGroup.LowestHighest.coeff_eq_of_forall_not_isBelow`: the highest coefficients.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open _root_.Crystal (regularAtZero evalZero IsOrthonormalAtZero)
open LusztigAlgebraB Udot Udot.TensorRep

variable {I : Type*} (C : CartanDatum I)

/-- The weight of a member of the canonical basis of `f`. -/
noncomputable def degreeOf (b : LusztigAlgebraB.canonicalBasis C) : I →₀ ℕ :=
  (canonicalBasis_subset_signedBasis C b.2).1.choose

theorem mem_weightSpace_degreeOf (b : LusztigAlgebraB.canonicalBasis C) :
    (b : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C (degreeOf C b) :=
  (canonicalBasis_subset_signedBasis C b.2).1.choose_spec

/-- The pair `r` is below the pair `p` when the weights of `r` are those of `p` minus the same
nonzero weight. -/
def IsBelow (r p : BasisPair C) : Prop :=
  ∃ κ : I →₀ ℕ, κ ≠ 0 ∧ degreeOf C r.1 + κ = degreeOf C p.1 ∧ degreeOf C r.2 + κ = degreeOf C p.2

/-- A pair below another one has a smaller height. -/
theorem IsBelow.degree_lt {C : CartanDatum I} {r p : BasisPair C} (hr : IsBelow C r p) :
    (degreeOf C r.1).degree < (degreeOf C p.1).degree := by
  obtain ⟨κ, hκ, h1, -⟩ := hr
  rw [← h1, map_add]
  exact Nat.lt_add_of_pos_right
    (Nat.pos_of_ne_zero fun h0 => hκ ((Finsupp.degree_eq_zero_iff κ).1 h0))

theorem IsBelow.trans {C : CartanDatum I} {r s p : BasisPair C} (hr : IsBelow C r s)
    (hs : IsBelow C s p) : IsBelow C r p := by
  obtain ⟨κ, hκ, h1, h2⟩ := hr
  obtain ⟨κ', -, h3, h4⟩ := hs
  exact ⟨κ + κ', fun h0 => hκ (add_eq_zero.1 h0).1, by rw [← add_assoc, h1, h3],
    by rw [← add_assoc, h2, h4]⟩

/-- The coordinate at a pair `p` of the combinations of the tensors `b ⊗ b'` vanishes on the tensors
lower than a pair that `p` is not below. -/
theorem exists_pairCoordinate (p : BasisPair C) :
    ∃ φ : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ,
      (∀ c, φ (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c) = c p) ∧
      ∀ r, ¬ IsBelow C p r → ∀ t ∈ lowerTensors C (degreeOf C r.1) (degreeOf C r.2), φ t = 0 := by
  classical
  obtain ⟨φ, h1, h2, h3⟩ := exists_coordinate C p.1.2 (mem_weightSpace_degreeOf C p.1)
  obtain ⟨φ', h1', h2', h3'⟩ := exists_coordinate C p.2.2 (mem_weightSpace_degreeOf C p.2)
  have key : ∀ a b : LusztigAlgebraB C,
      (LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ TensorProduct.map φ φ') (a ⊗ₜ[RatFunc ℚ] b) =
        φ a * φ' b := fun a b => rfl
  refine ⟨LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ TensorProduct.map φ φ', fun c => ?_,
    fun r hr t ht => ?_⟩
  · have h4 : ∀ r, (LinearMap.mul' (RatFunc ℚ) (RatFunc ℚ) ∘ₗ TensorProduct.map φ φ')
        (pairTensor C r) = if r = p then 1 else 0 := fun r => by
      rw [pairTensor, key]
      split_ifs with hr
      · rw [hr, h1, h1', one_mul]
      · by_cases e : r.1 = p.1
        · rw [h2' _ r.2.2 fun e' => hr (Prod.ext e (Subtype.ext e')), mul_zero]
        · rw [h2 _ r.1.2 fun e' => e (Subtype.ext e'), zero_mul]
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.zero_apply]
    | add a b ha hb => rw [map_add, map_add, ha, hb, Finsupp.add_apply]
    | single r a =>
      rw [Finsupp.linearCombination_single, map_smul, h4, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finsupp.single_apply]
  · unfold lowerTensors at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨κ, ρ, ρ', hκ, h4, h5, a, ha, b, hb, rfl⟩ := ht
      rw [key]
      by_cases e : ρ = degreeOf C p.1
      · by_cases e' : ρ' = degreeOf C p.2
        · exact absurd ⟨κ, hκ, e ▸ h4, e' ▸ h5⟩ hr
        · rw [h3' _ e' b hb, mul_zero]
      · rw [h3 _ e a ha, zero_mul]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- In a finite set of pairs, every pair is equal to or below a pair that is not below any pair of
the set. -/
theorem exists_maximal {S : Finset (BasisPair C)} {r : BasisPair C} (hr : r ∈ S) :
    ∃ p ∈ S, (r = p ∨ IsBelow C r p) ∧ ∀ s ∈ S, ¬ IsBelow C p s := by
  classical
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (S.filter fun p => r = p ∨ IsBelow C r p)
    (fun p => (degreeOf C p.1).degree) ⟨r, Finset.mem_filter.2 ⟨hr, Or.inl rfl⟩⟩
  rw [Finset.mem_filter] at hp
  refine ⟨p, hp.1, hp.2, fun s hs hps => ?_⟩
  have h1 : IsBelow C r s := by
    rcases hp.2 with rfl | h1
    exacts [hps, h1.trans hps]
  exact absurd hps.degree_lt (hmax s (Finset.mem_filter.2 ⟨hs, Or.inr h1⟩)).not_gt

variable {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ) (lam : X)
  (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- The coordinate of `u (1 ⊗ 1)` at a pair `p`, for a combination `u` of the products
`b⁺ b'⁻ 1_lam`, is the coefficient of `u` at `p` if `p` is not below the pairs that occur in `u`. -/
theorem coordinate_toTensor_fromTensor {c : BasisPair C →₀ RatFunc ℚ} {p : BasisPair C}
    (hp : ∀ r ∈ c.support, ¬ IsBelow C p r)
    {φ : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ}
    (h1 : ∀ c, φ (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c) = c p)
    (h2 : ∀ r, ¬ IsBelow C p r →
      ∀ t ∈ lowerTensors C (degreeOf C r.1) (degreeOf C r.2), φ t = 0) :
    φ (toTensor C α h hα lam (fromTensor C α h lam
      (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c))) = c p := by
  rw [← h1 c, ← sub_eq_zero, ← map_sub, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    map_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_eq_zero fun r hr => ?_
  have h3 := h2 r (hp r hr) _ (toTensor_fromTensor_sub_mem C α h lam hα
    (mem_weightSpace_degreeOf C r.1) (mem_weightSpace_degreeOf C r.2))
  rw [map_smul, map_smul, ← smul_sub, map_smul, pairTensor, h3, smul_zero]

/-- The products `b⁺ b'⁻ 1_lam` are linearly independent: the map `x ⊗ y ↦ x⁺ y⁻ 1_lam` is
injective. -/
theorem eq_zero_of_toTensor_fromTensor_eq_zero
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : toTensor C α h hα lam (fromTensor C α h lam t) = 0) : t = 0 := by
  have h1 : t ∈ Submodule.span (RatFunc ℚ) (Set.range (pairTensor C)) := by
    rw [span_range_canonicalBasis_tmul]
    trivial
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  have h0 : c = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.2 hne
    obtain ⟨p, hp, -, hmax⟩ := exists_maximal C hr
    obtain ⟨φ, h2, h3⟩ := exists_pairCoordinate C p
    have h4 := coordinate_toTensor_fromTensor C α h lam hα hmax h2 h3
    rw [Finsupp.linearCombination_apply, ht, map_zero] at h4
    exact Finsupp.mem_support_iff.1 hp h4.symm
  rw [h0, Finsupp.sum_zero_index]

/-- The bar involution of `U̇` is that of `f` on both factors. -/
theorem barFrom_fromTensor_tmul (x y : LusztigAlgebraB C) :
    barFrom C α h lam (fromTensor C α h lam (x ⊗ₜ[RatFunc ℚ] y)) =
      fromTensor C α h lam (LusztigAlgebraB.bar C x ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.bar C y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 := fromTensor_mk_tmul_mk C α h lam x y
  have h2 := fromTensor_mk_tmul_mk C α h lam (LusztigFree.bar x) (LusztigFree.bar y)
  rw [← bar_mk, ← bar_mk] at h2
  refine (congrArg (barFrom C α h lam) h1).trans (Eq.trans ?_ h2.symm)
  rw [plusMinus, barFrom_mkFrom, map_mul, side, side, bar_lift_ι, bar_lift_ι]
  rfl

/-- The members of the canonical basis of `f` are fixed by the bar involution, and so are the
products `b⁺ b'⁻ 1_lam`. -/
theorem barFrom_fromTensor_linearCombination (c : BasisPair C →₀ RatFunc ℚ) :
    barFrom C α h lam (fromTensor C α h lam
        (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c)) =
      fromTensor C α h lam (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C)
        (c.mapRange ratFuncBar (map_zero _))) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, map_add, map_add, ha, hb]
  | single r a =>
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul (fromTensor C α h lam), map_smul (fromTensor C α h lam), barFrom_smul, pairTensor,
      barFrom_fromTensor_tmul,
      (isCanonicalBasisUpToSign_canonicalBasis C).2.2.1 _ r.1.2,
      (isCanonicalBasisUpToSign_canonicalBasis C).2.2.1 _ r.2.2]

include hα in
/-- The coefficients of a bar-invariant combination of the products `b⁺ b'⁻ 1_lam` are
bar-invariant. -/
theorem ratFuncBar_coeff_eq {c : BasisPair C →₀ RatFunc ℚ}
    (hc : barFrom C α h lam (fromTensor C α h lam
        (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c)) =
      fromTensor C α h lam (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c))
    (r : BasisPair C) : ratFuncBar (c r) = c r := by
  rw [barFrom_fromTensor_linearCombination, ← sub_eq_zero, ← map_sub, ← map_sub] at hc
  have h1 := eq_zero_of_toTensor_fromTensor_eq_zero C α h lam hα (by rw [hc, map_zero])
  rw [map_sub, sub_eq_zero] at h1
  exact DFunLike.congr_fun ((orthonormalAtZero_tensorForm C).linearIndependent h1) r

/-- The elements of the integral form `AU̇` are combinations over `ℤ[q, q⁻¹]` of the products
`b⁺ b'⁻ 1_lam`. -/
theorem exists_fromTensor_eq {mu : X} (β : AUdot.Hom C α h lam mu) :
    ∃ c : BasisPair C →₀ RatFunc ℚ, (∀ r, c r ∈ laurentSubalgebra ℤ ℚ) ∧
      fromTensor C α h lam (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c) = β.1.1 := by
  have h1 : β.1.1 ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun r => fromTensor C α h lam (pairTensor C r)) := by
    refine Submodule.span_le.2 ?_ (val_mem_sortedForm C α h β)
    rintro _ ⟨w, w', rfl⟩
    rw [mkFrom_divWordFree_sortedDiv, ← fromTensor_mk_tmul_mk]
    have hB := (isCanonicalBasisUpToSign_canonicalBasis C).2.1
    have h2 : ∀ v : List (I × ℕ), mk C (LusztigFree.divMonomial C v) ∈
        Submodule.span (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB.canonicalBasis C) := fun v => by
      rw [hB, mk_divMonomial, integralForm_toSubmodule_eq_span]
      exact Submodule.subset_span ⟨v, rfl⟩
    refine TensorProduct.tmul_mem_of_mem_span (P := (Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun r => fromTensor C α h lam (pairTensor C r))).comap
        ((fromTensor C α h lam).restrictScalars (laurentSubalgebra ℤ ℚ))) ?_ (h2 w) (h2 w')
    exact fun b hb b' hb' => Submodule.subset_span ⟨(⟨b, hb⟩, ⟨b', hb'⟩), rfl⟩
  obtain ⟨c, hc, h2⟩ := Submodule.exists_linearCombination_eq_of_mem_span (K := RatFunc ℚ) h1
  refine ⟨c, fun r => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hc r
    exact hy ▸ y.2
  · rw [← h2, Finsupp.apply_linearCombination]
    rfl

/-- A coordinate of a tensor congruent to `0` modulo `q` is divisible by `q`. -/
theorem exists_eq_X_mul_of_mem_X_smul_limitLattice {p : BasisPair C}
    {φ : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hφ : ∀ c, φ (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c) = c p)
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C) :
    ∃ y ∈ regularAtZero, φ t = RatFunc.X * y := by
  rw [_root_.Crystal.mem_X_smul_iff] at ht
  obtain ⟨c, hc, h1⟩ := Submodule.exists_linearCombination_eq_of_mem_span (K := RatFunc ℚ) ht
  obtain ⟨y, hy⟩ := hc p
  refine ⟨y, y.2, ?_⟩
  have h2 := hφ c
  rw [h1, map_smul, smul_eq_mul] at h2
  rw [← inv_mul_eq_iff_eq_mul₀ RatFunc.X_ne_zero, h2]
  exact hy.symm

/-- **The highest coefficients.**  Let `u` be a combination of the products `b⁺ b'⁻ 1_lam` and `t`
one of the tensors `b ⊗ b'`, both with bar-invariant coefficients in `ℤ[q, q⁻¹]`.  If `u (1 ⊗ 1)` is
congruent to `t` modulo `q`, the coefficients of `u` and `t` agree at every pair that is not below a
pair occurring in `u`. -/
theorem coeff_eq_of_forall_not_isBelow {c e : BasisPair C →₀ RatFunc ℚ}
    (hc : ∀ r, c r ∈ laurentSubalgebra ℤ ℚ) (hc' : ∀ r, ratFuncBar (c r) = c r)
    (he : ∀ r, e r ∈ laurentSubalgebra ℤ ℚ) (he' : ∀ r, ratFuncBar (e r) = e r)
    (ht : toTensor C α h hα lam (fromTensor C α h lam
        (Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) c)) -
      Finsupp.linearCombination (RatFunc ℚ) (pairTensor C) e ∈
        (RatFunc.X : RatFunc ℚ) • limitLattice C)
    {p : BasisPair C} (hp : ∀ r ∈ c.support, ¬ IsBelow C p r) : c p = e p := by
  classical
  obtain ⟨φ, h1, h2⟩ := exists_pairCoordinate C p
  obtain ⟨y, hy, h3⟩ := exists_eq_X_mul_of_mem_X_smul_limitLattice C h1 ht
  rw [map_sub, coordinate_toTensor_fromTensor C α h lam hα hp h1 h2, h1] at h3
  refine sub_eq_zero.1 (_root_.Crystal.eq_zero_of_mem_laurentSubalgebra_of_bar_mem
    (mem_laurentSubalgebra_rat_of_mem_int (sub_mem (hc p) (he p))) hy h3 ?_)
  rw [map_sub, hc', he', h3]
  exact mul_mem _root_.Crystal.X_mem_regularAtZero hy

end LowestHighest

end QuantumGroup
