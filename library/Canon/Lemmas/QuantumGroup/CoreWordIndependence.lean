/-
The submodule `X_h` of Habiro and Lê does not depend on the reduced word of the longest element.
-/
import Canon.Lemmas.Checks.QuantumGroup.SqrtBasis
import Canon.Lemmas.Checks.QuantumGroup.HabiroLe
import Canon.Lemmas.Hadic.Slice
import Canon.Lemmas.Hadic.StabilityPrinciple
import Canon.Lemmas.QuantumGroup.RMatrix.SqrtWordIndependence
import Canon.Lemmas.QuantumGroup.HadicPBW.Tests

/-!
# The scaled monomials along two longest words

The quasi-R-matrix `Θ = ∑ F_n ⊗̂ E_n` of the `h`-adic quantum group has, along a reduced word of
the longest element of the Weyl group, the terms `(h t) ^ |n| F^(n) ⊗̂ E^(n)` up to units, and it
does not depend on the word.  So a slice of `Θ` by a coordinate of `E^(m)` along one word expresses
`(h t) ^ |m| F^(m)` through the elements `(h t) ^ |n| F^(n)` of another word, and conversely for
the `E^(m)`.  In `U_√h` the stability principle of Habiro and Lê turns this into the same statement
for the elements `√h ^ |n| F^(n)` and `√h ^ |n| E^(n)`: the span of the monomials `√h ^ ‖n‖ e_h(n)`
is the same along all longest words.

## Main results

* `QuantumGroup.UhB.smul_pbwElement_neg_mem`, `QuantumGroup.UhB.smul_pbwElement_pos_mem`: the
  comparison of two longest words with equal quasi-R-matrices.
* `QuantumGroup.UhSqrt.quasiRMatrixOp_eq_of_isLongestWord`: the quasi-R-matrix of `U_√h` does not
  depend on the word.
* `QuantumGroup.UhSqrt.span_pbwElement_eq_of_isLongestWord`: **the span of the scaled monomials does
  not depend on the word.**
-/

open PowerSeries

namespace Hadic

/-- Let two families `x` and `x'` have the same sum, and let a linear map `T` send almost all
members of `x` to zero, the others to multiples of elements `b n`, and one member of `x'` to a unit
times `y`, the others to zero.  Then `y` is a combination of the `b n`. -/
theorem mem_span_range_of_hasSum {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V]
    [Module k⟦X⟧ V] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] [AddCommGroup W] [Module k⟦X⟧ W]
    {κ κ' : Type*} {x : κ → W} {x' : κ' → W} {s : W} (hx : HasSum k x s) (hx' : HasSum k x' s)
    (T : W →ₗ[k⟦X⟧] V) {b : κ → V} {c : κ → k⟦X⟧} (hc : (Function.support c).Finite)
    (hb : ∀ n, T (x n) = c n • b n) {m : κ'} (hm : ∀ n, n ≠ m → T (x' n) = 0) {u : k⟦X⟧}
    (hu : IsUnit u) {y : V} (hy : T (x' m) = u • y) :
    y ∈ Submodule.span k⟦X⟧ (Set.range b) := by
  have h1 : T s = ∑ n ∈ hc.toFinset, T (x n) := (hx.map k T).unique k
    (hasSum_of_eq_zero k _ fun n hn => by
      rw [hb, Function.notMem_support.1 fun h => hn (hc.mem_toFinset.2 h), zero_smul])
  have h2 : T s = ∑ n ∈ {m}, T (x' n) := (hx'.map k T).unique k
    (hasSum_of_eq_zero k _ fun n hn => hm n (by simpa using hn))
  rw [Finset.sum_singleton, hy, h1] at h2
  obtain ⟨u, rfl⟩ := hu
  rw [← one_smul k⟦X⟧ y, ← Units.inv_mul u, mul_smul, ← h2]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ => ?_)
  rw [hb]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

end Hadic

namespace QuantumGroup

/-- In a topological basis of weight vectors an element of weight `ν` has no coordinate at a basis
vector of another weight. -/
theorem coord_eq_zero_of_mem_adWeight {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B]
    [Algebra k⟦X⟧ B] {M : Type*} [AddCommGroup M] {ι : Type*} {e : ι → B}
    (he : Hadic.IsTopologicalBasis k e) {h : B} {c : M →+ ℤ} {μ : ι → M}
    (hμ : ∀ i, e i ∈ adWeight k⟦X⟧ h c (μ i)) {x : B} {ν : M} (hx : x ∈ adWeight k⟦X⟧ h c ν)
    {i : ι} (hi : c (μ i) ≠ c ν) : he.coord x i = 0 := by
  let D : B →ₗ[k⟦X⟧] B := LinearMap.mulLeft k⟦X⟧ h - LinearMap.mulRight k⟦X⟧ h
  have hD : ∀ {y : B} {ρ : M}, y ∈ adWeight k⟦X⟧ h c ρ → D y = (c ρ : k⟦X⟧) • y := fun hy => by
    rw [Int.cast_smul_eq_zsmul]
    exact mem_adWeight.1 hy
  have h1 : he.coord (D x) = fun j => (c (μ j) : k⟦X⟧) * he.coord x j := by
    refine he.coord_eq ((he.isZeroConvergent_coord x).smul_left k _) ?_
    have h2 := (he.hasSum_coord x).map k D
    have hfun : (fun j => ((c (μ j) : k⟦X⟧) * he.coord x j) • e j) =
        fun j => D (he.coord x j • e j) := by
      funext j
      rw [map_smul, hD (hμ j), smul_smul, mul_comm]
    rw [hfun]
    exact h2
  rw [hD hx, map_smul] at h1
  have h3 := congrFun h1 i
  have h4 : ((c ν - c (μ i) : ℤ) : k⟦X⟧) * he.coord x i = 0 := by
    rw [Int.cast_sub, sub_mul, sub_eq_zero]
    exact h3
  have hu : IsUnit ((c ν - c (μ i) : ℤ) : k⟦X⟧) := by
    rw [← map_intCast (algebraMap ℚ k⟦X⟧)]
    exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 hi.symm))).map _
  exact hu.mul_right_eq_zero.1 h4

namespace UhB

/-- In finite type an element of the root lattice is determined by its weights. -/
theorem eq_of_cartanWeight_eq {I : Type*} [Fintype I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {μ ν : I →₀ ℤ} (h : ∀ i, cartanWeight C i μ = cartanWeight C i ν) :
    μ = ν := by
  have h0 : C.toWeight ⇑(μ - ν) = 0 := by
    funext i
    have h1 : cartanWeight C i (μ - ν) = 0 := by rw [map_sub, h, sub_self]
    rw [cartanWeight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
    rw [CartanDatum.toWeight_apply, Pi.zero_apply, ← h1]
    rfl
  have h2 := hC.eq_zero_of_rootNorm_eq_zero
    (by rw [CartanDatum.rootNorm, h0, CartanDatum.form_zero_right])
  exact sub_eq_zero.1 (DFunLike.coe_injective h2)

section Term

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The difference `q^d - q^{-d}`, `d ≠ 0`, is a unit times `h t`. -/
theorem exists_isUnit_q_pow_sub_inv_eq {d : ℕ} (hd : d ≠ 0) :
    ∃ u : k⟦X⟧, IsUnit u ∧
      ((q k t ^ d : k⟦X⟧ˣ) : k⟦X⟧) - (((q k t ^ d)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = u * (X * t) := by
  have hc : constantCoeff (X * (d • t) : k⟦X⟧) = 0 := by simp
  refine ⟨((2 * d : ℕ) : k⟦X⟧) * (sinhc k).subst (X * (d • t) : k⟦X⟧), ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, map_mul, constantCoeff_sinhc_subst hc, mul_one, map_natCast,
      ← map_natCast (algebraMap ℚ k)]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (mul_ne_zero two_ne_zero hd))).map _
  · have h := two_mul_sinhc_subst (1 : k) hc
    rw [map_one, one_mul] at h
    rw [q_pow_val, q_pow_inv_val, ← h, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- The term of the quasi-R-matrix at the family `n` is `F^(n) ⊗̂ E^(n)` times a unit and
`(h t) ^ ∑ r, n r`. -/
theorem exists_isUnit_term_eq (w : List I) (n : Fin w.length → ℕ) :
    ∃ u : k⟦X⟧, IsUnit u ∧ quasiRMatrixOp.term k C t w n =
      (u * (X * t) ^ ∑ r, n r) •
        Hadic.tmul k (negDividedMonomial k C t w n) (posDividedMonomial k C t w n) := by
  choose c hc hc' using fun r : Fin w.length =>
    exists_isUnit_q_pow_sub_inv_eq k t (C.d_pos (w.get r)).ne'
  have hE : (fun r : Fin w.length => ((((q k t ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k t ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ n r) • posRootVector k C t w r ^ n r) =
      fun r => (((X * t) ^ n r) * (c r ^ n r * qFactorial (q k t ^ C.d (w.get r)) (n r))) •
        dividedPowerB (q k t ^ C.d (w.get r)) (posRootVector k C t w r) (n r) := by
    funext r
    rw [hc', dividedPowerB, smul_smul, mul_assoc, mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_qFactorial_q_pow k t _ _), mul_one, ← mul_pow,
      mul_comm (c r)]
  refine ⟨(∏ r, ((-1) ^ n r *
      (((q k t ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧))) *
        ∏ r, c r ^ n r * qFactorial (q k t ^ C.d (w.get r)) (n r), ?_, ?_⟩
  · refine IsUnit.mul ?_ ?_
    · exact IsUnit.prod_iff.2 fun r _ => (isUnit_one.neg.pow _).mul (Units.isUnit _)
    · exact IsUnit.prod_iff.2 fun r _ => ((hc r).pow _).mul (isUnit_qFactorial_q_pow k t _ _)
  · rw [quasiRMatrixOp.term, hE, Hadic.prod_reverse_ofFn_smul, Hadic.prod_reverse_ofFn_smul,
      Hadic.smul_tmul, Hadic.tmul_smul, smul_smul,
      Finset.prod_mul_distrib (f := fun r => (X * t) ^ n r), Finset.prod_pow_eq_pow_sum,
      mul_comm ((X * t) ^ _), ← mul_assoc]
    rfl

/-- The quasi-R-matrix is the sum of its terms. -/
theorem hasSum_term (w : List I) :
    Hadic.HasSum k (quasiRMatrixOp.term k C t w) (quasiRMatrixOp k C t w) := by
  refine (Hadic.isZeroConvergent_of_X_pow_sum_smul k fun n => ?_).hasSum_tsum k
  obtain ⟨u, -, hu⟩ := exists_isUnit_term_eq k C t w n
  exact ⟨_, by rw [hu, mul_pow, mul_left_comm, mul_smul]⟩

omit [DecidableEq I] in
/-- The elements `K_γ` commute with the `H_i`. -/
theorem commute_rootK_H (γ : I →₀ ℤ) (i : I) :
    Commute (rootK k C t γ : UhB k C t) (H k C t i) := by
  rw [rootK_eq_cartanEval]
  refine cartanEval_commute ?_ _
  rw [Checks.HabiroLe.rootH_eq_sum]
  exact Commute.sum_left _ _ _ fun j _ =>
    Commute.smul_left (Commute.smul_left (H_mul_H k C t j i) _) _

omit [DecidableEq I] in
/-- A product, in reverse order, of weight vectors has the sum of their weights. -/
theorem list_prod_reverse_mem_adWeight (i : I) {l : ℕ} (μ : Fin l → I →₀ ℤ) (x : Fin l → UhB k C t)
    (hx : ∀ r, x r ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i) (μ r)) :
    (List.ofFn x).reverse.prod ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i) (∑ r, μ r) := by
  have h := SetLike.list_prod_map_mem_graded (A := adWeight k⟦X⟧ (H k C t i) (cartanWeight C i))
    (List.finRange l).reverse μ x fun r _ => hx r
  rwa [List.map_reverse, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map,
    ← List.ofFn_eq_map, List.sum_ofFn] at h

/-- The monomial `F^(n)` has the weight `-∑ n r • γ_r`. -/
theorem negDividedMonomial_mem_adWeight (w : List I) (n : Fin w.length → ℕ) (i : I) :
    negDividedMonomial k C t w n ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i)
      (-∑ r, n r • C.wordRoot w r) := by
  have h := list_prod_reverse_mem_adWeight k C t i (fun r => n r • -C.wordRoot w r)
    (fun r => dividedPowerB (q k t ^ C.d (w.get r)) (negRootVector k C t w r) (n r)) fun r =>
      Submodule.smul_mem _ _ (SetLike.pow_mem_graded (n r) (by
        rw [mem_adWeight, map_neg, neg_smul]
        exact H_mul_rootVectorF_sub k C t _ _ _ (fun i j => (K_commute_H k C t j i).symm)
          (fun i j => (K_commute_H k C t j i).symm.units_inv_right) w r i))
  rwa [Finset.sum_congr rfl fun r _ => smul_neg (n r) (C.wordRoot w r),
    Finset.sum_neg_distrib] at h

/-- The monomial `E^(n)` has the weight `∑ n r • γ_r`. -/
theorem posDividedMonomial_mem_adWeight (w : List I) (n : Fin w.length → ℕ) (i : I) :
    posDividedMonomial k C t w n ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i)
      (∑ r, n r • C.wordRoot w r) :=
  list_prod_reverse_mem_adWeight k C t i _ _ fun r =>
    Submodule.smul_mem _ _ (SetLike.pow_mem_graded (n r) (mem_adWeight.2
      (H_mul_rootVectorE_sub k C t _ _ _ (fun i j => (K_commute_H k C t j i).symm)
        (fun i j => (K_commute_H k C t j i).symm.units_inv_right) w r i)))

/-- The members of the topological basis of `U_h` are weight vectors: `e_h(n)` has the weight
`∑ n₃ r • γ_r - ∑ n₁ r • γ_r`. -/
theorem pbwElement_mem_adWeight (w : List I)
    (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) (i : I) :
    pbwElement k C t w n ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i)
      (∑ r, n.2.2 r • C.wordRoot w r - ∑ r, n.1 r • C.wordRoot w r) := by
  have hz : ∀ x : UhB k C t, Commute (H k C t i) x →
      x ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i) 0 := fun x hx => by
    rw [mem_adWeight, map_zero, zero_smul, hx.eq, sub_self]
  have hH := hz (cartanMonomial k C t n.2.1) (Finset.noncommProd_commute _ _ _ _ fun j _ =>
    Commute.pow_right (Commute.smul_right (H_mul_H k C t i j) _) _)
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (negDividedMonomial_mem_adWeight k C t w n.1 i)
    (hz _ (commute_rootK_H k C t (∑ r, n.1 r • C.wordRoot w r) i).symm)) hH)
    (posDividedMonomial_mem_adWeight k C t w n.2.2 i)
  rwa [add_zero, add_zero, neg_add_eq_sub] at h

/-- `e_h(n₁, 0, 0) = F^(n₁) K_(n₁)`. -/
theorem pbwElement_negDividedMonomial (w : List I) (n : Fin w.length → ℕ) :
    pbwElement k C t w (n, 0, 0) = negDividedMonomial k C t w n *
      (rootK k C t (∑ r, n r • C.wordRoot w r) : UhB k C t) := by
  have hE : posDividedMonomial k C t w 0 = 1 := by
    simp [posDividedMonomial, dividedPower_zero, List.ofFn_const]
  have hH : cartanMonomial k C t 0 = 1 := Finset.noncommProd_empty _ _
  exact (congrArg₂ (· * ·) (congrArg _ hH) hE).trans (by rw [mul_one, mul_one]; rfl)

/-- `e_h(0, 0, n₃) = E^(n₃)`. -/
theorem pbwElement_posDividedMonomial (w : List I) (n : Fin w.length → ℕ) :
    pbwElement k C t w (0, 0, n) = posDividedMonomial k C t w n := by
  have hF : negDividedMonomial k C t w 0 = 1 := by
    simp [negDividedMonomial, dividedPower_zero, List.ofFn_const]
  have hH : cartanMonomial k C t 0 = 1 := Finset.noncommProd_empty _ _
  have hK : (rootK k C t (∑ r : Fin w.length, (0 : Fin w.length → ℕ) r • C.wordRoot w r) :
      UhB k C t) = 1 := by
    have h0 : rootH k C t (0 : I →₀ ℤ) = 0 := by simp [rootH, preRootH]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [rootK_eq_cartanEval, h0, cartanEval_zero_exp]
  exact (congrArg (· * _) (congrArg₂ (· * ·) (congrArg₂ (· * ·) hF hK) hH)).trans
    (by rw [one_mul, one_mul, one_mul]; rfl)

end Term

section Field

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The lowering part of the comparison of two longest words `w` and `w'`: if their
quasi-R-matrices agree, the element `(h t) ^ |m| F^(m) K_m` of `w'` is a combination of the elements
`(h t) ^ |n| F^(n) K_n` of `w`. -/
theorem smul_pbwElement_neg_mem (hC : C.IsFiniteType) (ht : t ≠ 0) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (hΘ : quasiRMatrixOp k C t w = quasiRMatrixOp k C t w') (m : Fin w'.length → ℕ) :
    (X * t) ^ (∑ r, m r) • pbwElement k C t w' (m, 0, 0) ∈
      Submodule.span k⟦X⟧ (Set.range fun n : Fin w.length → ℕ =>
        (X * t) ^ (∑ r, n r) • pbwElement k C t w (n, 0, 0)) := by
  classical
  have he' := Checks.SqrtBasis.isTopologicalBasis_pbwElement k t C hw' ht
  set γ := ∑ r, m r • C.wordRoot w' r with hγ
  let ψ : UhB k C t →ₗ[k⟦X⟧] k⟦X⟧ :=
    LinearMap.proj ((0 : Fin w'.length → ℕ), m, (0 : I →₀ ℕ)) ∘ₗ he'.coord
  have hψ : ∀ (v : List I) (n : Fin v.length → ℕ), ψ (posDividedMonomial k C t v n) ≠ 0 →
      ∑ r, n r • C.wordRoot v r = γ := by
    intro v n hn
    refine eq_of_cartanWeight_eq hC fun i => ?_
    by_contra hi
    refine hn (coord_eq_zero_of_mem_adWeight he' (h := H k C t i) (c := cartanWeight C i)
      (μ := fun ν => ∑ r, ν.2.1 r • C.wordRoot w' r - ∑ r, ν.1 r • C.wordRoot w' r)
      (fun ν => pbwElement_mem_adWeight k C t w' (ν.1, ν.2.2, ν.2.1) i)
      (posDividedMonomial_mem_adWeight k C t v n i) ?_)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
    exact Ne.symm hi
  let T : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₗ[k⟦X⟧] UhB k C t :=
    LinearMap.mulRight k⟦X⟧ (rootK k C t γ : UhB k C t) ∘ₗ Hadic.completedTensorSliceLeft ψ
  have hT : ∀ (v : List I) (n : Fin v.length → ℕ), ∃ u : k⟦X⟧, IsUnit u ∧
      T (quasiRMatrixOp.term k C t v n) = (ψ (posDividedMonomial k C t v n) * u) •
        (X * t) ^ (∑ r, n r) • pbwElement k C t v (n, 0, 0) := by
    intro v n
    obtain ⟨u, hu, h⟩ := exists_isUnit_term_eq k C t v n
    refine ⟨u, hu, ?_⟩
    rw [h, map_smul, LinearMap.comp_apply, Hadic.completedTensorSliceLeft_tmul, map_smul,
      LinearMap.mulRight_apply]
    rcases eq_or_ne (ψ (posDividedMonomial k C t v n)) 0 with h0 | h0
    · rw [h0, zero_smul, smul_zero, zero_mul, zero_smul]
    · rw [pbwElement_negDividedMonomial, hψ v n h0, smul_smul, smul_smul]
      congr 1
      ring
  have := he'.isAdicComplete
  have hcoord : ∀ n, ψ (posDividedMonomial k C t w' n) = if n = m then 1 else 0 := by
    intro n
    have h2 := congrFun (he'.coord_basis (0, n, 0)) (0, m, 0)
    simp only [pbwElement_posDividedMonomial, Pi.single_apply, Prod.mk.injEq, true_and,
      and_true, eq_comm (a := m)] at h2
    exact h2
  choose u hu hT using hT
  refine Hadic.mem_span_range_of_hasSum (hasSum_term k C t w) (hΘ ▸ hasSum_term k C t w') T
    ((finite_setOf_sum_smul_wordRoot_eq C hw.1 γ).subset fun n hn => hψ w n fun h0 => hn ?_)
    (hT w) (m := m) (fun n hn => ?_) (hu w' m) ?_
  · rw [h0, zero_mul]
  · rw [hT, hcoord, if_neg hn, zero_mul, zero_smul]
  · rw [hT, hcoord, if_pos rfl, one_mul]

/-- The raising part of the comparison of two longest words `w` and `w'`: if their quasi-R-matrices
agree, the element `(h t) ^ |m| E^(m)` of `w'` is a combination of the elements
`(h t) ^ |n| E^(n)` of `w`. -/
theorem smul_pbwElement_pos_mem (hC : C.IsFiniteType) (ht : t ≠ 0) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (hΘ : quasiRMatrixOp k C t w = quasiRMatrixOp k C t w') (m : Fin w'.length → ℕ) :
    (X * t) ^ (∑ r, m r) • pbwElement k C t w' (0, 0, m) ∈
      Submodule.span k⟦X⟧ (Set.range fun n : Fin w.length → ℕ =>
        (X * t) ^ (∑ r, n r) • pbwElement k C t w (0, 0, n)) := by
  classical
  have he' := Checks.SqrtBasis.isTopologicalBasis_pbwElement k t C hw' ht
  set γ := ∑ r, m r • C.wordRoot w' r with hγ
  let φ : UhB k C t →ₗ[k⟦X⟧] k⟦X⟧ :=
    LinearMap.proj (m, (0 : Fin w'.length → ℕ), (0 : I →₀ ℕ)) ∘ₗ he'.coord ∘ₗ
      LinearMap.mulRight k⟦X⟧ (rootK k C t γ : UhB k C t)
  have hφ : ∀ (v : List I) (n : Fin v.length → ℕ), φ (negDividedMonomial k C t v n) ≠ 0 →
      ∑ r, n r • C.wordRoot v r = γ := by
    intro v n hn
    refine eq_of_cartanWeight_eq hC fun i => ?_
    by_contra hi
    have hK : (rootK k C t γ : UhB k C t) ∈ adWeight k⟦X⟧ (H k C t i) (cartanWeight C i) 0 := by
      rw [mem_adWeight, map_zero, zero_smul, (commute_rootK_H k C t γ i).eq, sub_self]
    refine hn (coord_eq_zero_of_mem_adWeight he' (h := H k C t i) (c := cartanWeight C i)
      (μ := fun ν => ∑ r, ν.2.1 r • C.wordRoot w' r - ∑ r, ν.1 r • C.wordRoot w' r)
      (fun ν => pbwElement_mem_adWeight k C t w' (ν.1, ν.2.2, ν.2.1) i)
      (SetLike.mul_mem_graded (negDividedMonomial_mem_adWeight k C t v n i) hK) ?_)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_sub, add_zero, map_neg,
      ne_eq, neg_inj]
    exact Ne.symm hi
  let T : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₗ[k⟦X⟧] UhB k C t :=
    Hadic.completedTensorSliceRight φ
  have hT : ∀ (v : List I) (n : Fin v.length → ℕ), ∃ u : k⟦X⟧, IsUnit u ∧
      T (quasiRMatrixOp.term k C t v n) = (φ (negDividedMonomial k C t v n) * u) •
        (X * t) ^ (∑ r, n r) • pbwElement k C t v (0, 0, n) := by
    intro v n
    obtain ⟨u, hu, h⟩ := exists_isUnit_term_eq k C t v n
    refine ⟨u, hu, ?_⟩
    rw [h, map_smul, Hadic.completedTensorSliceRight_tmul, pbwElement_posDividedMonomial,
      smul_smul, smul_smul]
    congr 1
    ring
  have := he'.isAdicComplete
  have hcoord : ∀ n, ∑ r, n r • C.wordRoot w' r = γ →
      φ (negDividedMonomial k C t w' n) = if n = m then 1 else 0 := by
    intro n hn
    have h2 := congrFun (he'.coord_basis (n, 0, 0)) (m, 0, 0)
    simp only [pbwElement_negDividedMonomial, hn, Pi.single_apply, Prod.mk.injEq,
      and_true, eq_comm (a := m)] at h2
    exact h2
  choose u hu hT using hT
  refine Hadic.mem_span_range_of_hasSum (hasSum_term k C t w) (hΘ ▸ hasSum_term k C t w') T
    ((finite_setOf_sum_smul_wordRoot_eq C hw.1 γ).subset fun n hn => hφ w n fun h0 => hn ?_)
    (hT w) (m := m) (fun n hn => ?_) (hu w' m) ?_
  · rw [h0, zero_mul]
  · have h0 : φ (negDividedMonomial k C t w' n) = 0 := by
      by_contra h0
      rw [hcoord n (hφ w' n h0), if_neg hn] at h0
      exact h0 rfl
    rw [hT, h0, zero_mul, zero_smul]
  · rw [hT, hcoord m rfl, if_pos rfl, one_mul]

end Field

end UhB

namespace UhSqrt

open UhB

section Ring

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

variable [Fintype I]

/-- The quasi-R-matrix of `U_√h` is the same along all reduced words of the longest element. -/
theorem quasiRMatrixOp_eq_of_isLongestWord (hC : C.IsFiniteType) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    quasiRMatrixOp k C (parameter k) w = quasiRMatrixOp k C (parameter k) w' := by
  have h := rMatrixOp_eq_of_isLongestWord k C hC hw hw'
  rw [rMatrixOp, rMatrixOp, Units.mul_right_inj] at h
  obtain ⟨u, hu⟩ := isUnit_quasiRMatrixOp k C (parameter k) w
  obtain ⟨u', hu'⟩ := isUnit_quasiRMatrixOp k C (parameter k) w'
  rw [← hu, ← hu', Ring.inverse_unit, Ring.inverse_unit, Units.val_inj, inv_inj] at h
  rw [← hu, ← hu', h]

end Ring

section Field

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)

/-- From the powers of `h t = h / 2` to the powers of `h`: both scale the members of a family by
the same submodule. -/
private theorem X_pow_smul_mem_of_pow_smul_mem {V κ : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {b : κ → V} {p : κ → ℕ} {m : ℕ} {y : V} (h : (X * parameter k) ^ m • y ∈
      Submodule.span k⟦X⟧ (Set.range fun n => (X * parameter k) ^ p n • b n)) :
    (X ^ (2 * m) : k⟦X⟧) • y ∈
      Submodule.span k⟦X⟧ (Set.range fun n => (X ^ (2 * p n) : k⟦X⟧) • b n) := by
  obtain ⟨u, hu⟩ : IsUnit (algebraMap ℚ k⟦X⟧ 2⁻¹) := (isUnit_iff_ne_zero.2 (by norm_num)).map _
  have hX : ∀ (n : ℕ) (z : V), (X * parameter k) ^ n • z =
      ((u ^ n : k⟦X⟧ˣ) : k⟦X⟧) • (X ^ (2 * n) : k⟦X⟧) • z := fun n z => by
    rw [parameter, Algebra.smul_def, ← hu, smul_smul, Units.val_pow_eq_pow_val]
    congr 1
    ring
  simp only [hX] at h
  have h1 := Submodule.smul_mem _ (((u ^ m)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) h
  rw [smul_smul, Units.inv_mul, one_smul] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨n, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- For two longest reduced words, every scaled monomial `√h ^ ‖n‖ e_h(n)` of the one is a
combination of the scaled monomials of the other. -/
theorem smul_pbwElement_mem_span {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') (n : (Fin w'.length → ℕ) × (I →₀ ℕ) × (Fin w'.length → ℕ)) :
    (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
        pbwElement k C (parameter k) w' n ∈
      Submodule.span k⟦X⟧ (Set.range fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
        (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
          pbwElement k C (parameter k) w n) := by
  have : Finite I := CartanDatum.IsLongestWord.finite C hw
  let _ : Fintype I := Fintype.ofFinite I
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw
  have ht : parameter k ≠ 0 := smul_ne_zero (by norm_num) X_ne_zero
  have hΘ := quasiRMatrixOp_eq_of_isLongestWord k C hC hw hw'
  have he := Checks.SqrtBasis.isTopologicalBasis_pbwElement k (parameter k) C hw ht
  have hF := X_pow_smul_mem_of_pow_smul_mem k
    (smul_pbwElement_neg_mem k C (parameter k) hC ht hw hw' hΘ n.1)
  have hE := X_pow_smul_mem_of_pow_smul_mem k
    (smul_pbwElement_pos_mem k C (parameter k) hC ht hw hw' hΘ n.2.2)
  have key := fun (s : Set _) (m : ℕ) (y : UhB k C (parameter k)) => he.X_pow_smul_mem_span_image
    (s := s) (p := fun ν => ∑ r, ν.1 r + (ν.2.2.sum fun _ m => m) + ∑ r, ν.2.1 r) (m := m) (y := y)
  have hF' := key (Set.range fun a => (a, 0, 0)) _ _ (by
    rw [← Set.range_comp]
    simpa [Function.comp_def] using hF)
  have hE' := key (Set.range fun a => (0, a, 0)) _ _ (by
    rw [← Set.range_comp]
    simpa [Function.comp_def] using hE)
  rw [← Set.range_comp] at hF' hE'
  have hH : (X ^ (n.2.1.sum fun _ m => m) : k⟦X⟧) • cartanMonomial k C (parameter k) n.2.1 ∈
      Submodule.span k⟦X⟧ (Set.range fun p : I →₀ ℕ =>
        (X ^ (p.sum fun _ m => m) : k⟦X⟧) • cartanMonomial k C (parameter k) p) :=
    Submodule.subset_span ⟨_, rfl⟩
  have hprod : ∀ (v : List I) (a b : Fin v.length → ℕ) (p : I →₀ ℕ) (i j l : ℕ),
      (X ^ i : k⟦X⟧) • pbwElement k C (parameter k) v (a, 0, 0) *
          (X ^ j : k⟦X⟧) • cartanMonomial k C (parameter k) p *
        (X ^ l : k⟦X⟧) • pbwElement k C (parameter k) v (0, 0, b) =
      (X ^ (i + j + l) : k⟦X⟧) • pbwElement k C (parameter k) v (a, p, b) := fun v a b p i j l => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add,
      pbwElement_negDividedMonomial, pbwElement_posDividedMonomial]
    rfl
  have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul hF' hH) hE'
  rw [hprod, Submodule.span_mul_span, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨p, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨(a, p, b), ?_⟩
  simpa using (hprod w a b p _ _ _).symm

/-- **The scaled monomials of two longest reduced words have the same span.** -/
theorem span_pbwElement_eq_of_isLongestWord {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') :
    Submodule.span k⟦X⟧ (Set.range fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
        (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
          pbwElement k C (parameter k) w n) =
      Submodule.span k⟦X⟧ (Set.range fun n : (Fin w'.length → ℕ) × (I →₀ ℕ) ×
        (Fin w'.length → ℕ) =>
          (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
            pbwElement k C (parameter k) w' n) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨n, rfl⟩
    exact smul_pbwElement_mem_span k C hw' hw n
  · rintro _ ⟨n, rfl⟩
    exact smul_pbwElement_mem_span k C hw hw' n

end Field

end UhSqrt

end QuantumGroup
