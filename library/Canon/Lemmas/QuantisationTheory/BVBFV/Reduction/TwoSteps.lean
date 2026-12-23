/-
Fibre integrals of the state in two steps.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.WitnessAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition

/-!
# Fibre integrals in two steps

The exponential of the sum of two contractions is the product of the exponentials, and a
contraction of a restriction along a reduction is the restriction of a contraction.  So a fibre
integral of a fibre integral of the state is the fibre integral along the composite reduction, over
the composite lines, and the constants multiply.

## Main definitions

* `QuantisationTheory.BVBFV.contractionEnd`: a contraction as an endomorphism of formal functionals.

## Main results

* `QuantisationTheory.BVBFV.agreeUpTo_contractionExp_add`: the exponential of a sum.
* `QuantisationTheory.BVBFV.isFibreIntegral_composeReduction`: **fibre integrals in two steps.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' W'' : ResidualSpace P}
  {c c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {X Y : List (W.gaugeData.variables ι).Point → StateRing} {K C m N N' : ℕ}

section Exponentials

/-- A contraction as an endomorphism of the formal functionals. -/
def contractionEnd (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    Module.End StateRing (formalFunctionals (W.gaugeData.variables ι) StateRing) where
  toFun X := ⟨scaledContraction c X.1, scaledContraction_mem X.2⟩
  map_add' X Y := Subtype.ext (scaledContraction_add X.1 Y.1)
  map_smul' a X := Subtype.ext (scaledContraction_smul a X.1)

theorem coe_contractionEnd_pow (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (j : ℕ)
    (X : formalFunctionals (W.gaugeData.variables ι) StateRing) :
    ((contractionEnd c ^ j) X).1 = (scaledContraction c)^[j] X.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Function.iterate_succ_apply', ← ih]; rfl

/-- The truncated exponential of a contraction as an endomorphism. -/
theorem contractionExp_eq (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ)
    (X : formalFunctionals (W.gaugeData.variables ι) StateRing) :
    contractionExp c N X.1 = ((∑ j ∈ Finset.range N,
      algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) • contractionEnd c ^ j) X).1 := by
  rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by rw [← coe_contractionEnd_pow]; rfl

/-- Contractions of degree zero commute. -/
theorem commute_contractionEnd
    (hc₁ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c₁ y z = 0)
    (hc₀ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c₀ y z = 0) :
    Commute (contractionEnd c₁) (contractionEnd c₀) :=
  LinearMap.ext fun X => Subtype.ext (by
    show scaledContraction c₁ (scaledContraction c₀ X.1) =
      scaledContraction c₀ (scaledContraction c₁ X.1)
    simp only [scaledContraction, secondOrder_smul, secondOrder_comm X.2 hc₁ hc₀,
      koszulSign_zero_right, one_smul])

/-- **The exponential of a sum of two contractions is the product of the exponentials**, at each
order and weight up to which the functional carries boundedly many residual variables. -/
theorem agreeUpTo_contractionExp_add
    (hc₁ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c₁ y z = 0)
    (hc₀ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c₀ y z = 0)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hvan : VanishesBeyond K C m X) (hN : m ≤ N) (hN' : N ≤ N')
    {l : List (W.gaugeData.variables ι).Point} (hl : (l.map variableWeight).sum ≤ C) :
    AgreeUpTo K (contractionExp c₁ N (contractionExp c₀ N' X) l)
      (contractionExp (c₁ + c₀) N X l) := by
  let T₁ := contractionEnd c₁
  let T₀ := contractionEnd c₀
  let a : ℕ → StateRing := fun j => algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹)
  let t : ℕ × ℕ → Module.End StateRing (formalFunctionals (W.gaugeData.variables ι) StateRing) :=
    fun x => (a x.1 * a x.2) • (T₁ ^ x.1 * T₀ ^ x.2)
  have hadd : contractionEnd (c₁ + c₀) = T₁ + T₀ := LinearMap.ext fun Z => Subtype.ext (by
    show constantCoefficient (Complex.I / 2) 1 • secondOrder (c₁ + c₀) Z.1 = _
    rw [secondOrder_matrix_add, smul_add]
    rfl)
  have hprod : (∑ i ∈ Finset.range N, a i • T₁ ^ i) * (∑ j ∈ Finset.range N', a j • T₀ ^ j) =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N', t x := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_mul_smul_comm _ _ _ _
  have hsum : ∑ p ∈ Finset.range N, a p • (T₁ + T₀) ^ p =
      ∑ x ∈ (Finset.range N ×ˢ Finset.range N').filter fun x => x.1 + x.2 < N, t x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2)
      (t := Finset.range N) fun x hx => Finset.mem_range.2 (Finset.mem_filter.1 hx).2]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_range.1 hp
    rw [(commute_contractionEnd hc₁ hc₀).add_pow', Finset.smul_sum]
    refine Finset.sum_congr (Finset.ext fun x => ?_) fun x hx => ?_
    · simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      omega
    · obtain rfl := (Finset.mem_filter.1 hx).2
      rw [← Nat.cast_smul_eq_nsmul StateRing, smul_smul]
      refine congrArg (· • (T₁ ^ x.1 * T₀ ^ x.2)) ?_
      rw [← map_natCast (algebraMap ℝ StateRing), ← map_mul, ← map_mul]
      refine congrArg _ ?_
      have h := congrArg (Nat.cast (R := ℝ)) (Nat.add_choose_mul_factorial_mul_factorial x.1 x.2)
      rw [← Nat.choose_symm_add] at h
      push_cast at h
      field_simp
      linarith
  have hE : contractionExp c₁ N (contractionExp c₀ N' X) =
      ((∑ x ∈ Finset.range N ×ˢ Finset.range N', t x) ⟨X, hX⟩).1 := by
    rw [← hprod, contractionExp_eq c₀ N' ⟨X, hX⟩, contractionExp_eq c₁ N]
    rfl
  have hE' : contractionExp (c₁ + c₀) N X = ((∑ x ∈ (Finset.range N ×ˢ Finset.range N').filter
      fun x => x.1 + x.2 < N, t x) ⟨X, hX⟩).1 := by
    rw [← hsum, contractionExp_eq _ N ⟨X, hX⟩, hadd]
  intro j hj
  rw [hE, hE', ← Finset.sum_filter_add_sum_filter_not _ fun x : ℕ × ℕ => x.1 + x.2 < N,
    LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, map_add, add_eq_left,
    LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := (Finset.mem_filter.1 hx).2
  have h := (hvan.iterate c₀ x.2).iterate c₁ x.1
  rw [show m - 2 * x.2 - 2 * x.1 = 0 by omega] at h
  have h0 := ((h.eq_zero hl).mul_left (a x.1 * a x.2)) j hj
  rw [mul_zero, map_zero] at h0
  refine Eq.trans (congrArg (PowerSeries.coeff j) (congrArg (_ * ·) (congrFun ?_ l))) h0
  show ((T₁ ^ x.1) ((T₀ ^ x.2) ⟨X, hX⟩)).1 = _
  rw [coe_contractionEnd_pow, coe_contractionEnd_pow]

/-- Iterated contractions of functionals that agree on lists with two more variables for each
contraction. -/
theorem agreeUpTo_iterate_scaledContraction (j : ℕ)
    (h : ∀ k : List (W.gaugeData.variables ι).Point, (k.map variableWeight).sum ≤ C + 2 * j →
      AgreeUpTo K (X k) (Y k))
    {l : List (W.gaugeData.variables ι).Point} (hl : (l.map variableWeight).sum ≤ C) :
    AgreeUpTo K ((scaledContraction c)^[j] X l) ((scaledContraction c)^[j] Y l) := by
  induction j generalizing C l with
  | zero => exact h l (by simpa using hl)
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine AgreeUpTo.mul_left (fun i hi => ?_) _
    simp only [secondOrder, map_sum, Algebra.smul_def]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    refine AgreeUpTo.mul_left (ih (C := C + 2) (fun k hk => h k (by omega)) ?_) _ i hi
    simp only [List.map_cons, List.sum_cons, variableWeight, coordinatePoint, Sum.elim_inl] at hl ⊢
    omega

/-- So do truncated exponentials. -/
theorem agreeUpTo_contractionExp
    (h : ∀ k : List (W.gaugeData.variables ι).Point, (k.map variableWeight).sum ≤ C + 2 * N →
      AgreeUpTo K (X k) (Y k))
    {l : List (W.gaugeData.variables ι).Point} (hl : (l.map variableWeight).sum ≤ C) :
    AgreeUpTo K (contractionExp c N X l) (contractionExp c N Y l) := fun i hi => by
  simp only [contractionExp, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j hj => AgreeUpTo.mul_left (agreeUpTo_iterate_scaledContraction j
    (fun k hk => h k (by have := Finset.mem_range.1 hj; omega)) hl) _ i hi

/-- **The exponential of a contraction of a restriction** is the restriction of that of the image
of the tensor. -/
theorem contractionExp_comap {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (b : Matrix (Bool × ι × W'.Res) (Bool × ι × W'.Res) ℝ) (N : ℕ) :
    contractionExp b N (comap (substitutionMap (componentMatrix ι M)) X) =
      comap (substitutionMap (componentMatrix ι M)) (contractionExp
        ((reductionMatrix W W' ι M)ᵀ * b * reductionMatrix W W' ι M) N X) := by
  have hit : ∀ j, (scaledContraction b)^[j] (comap (substitutionMap (componentMatrix ι M)) X) =
      comap (substitutionMap (componentMatrix ι M)) ((scaledContraction
        ((reductionMatrix W W' ι M)ᵀ * b * reductionMatrix W W' ι M))^[j] X) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, scaledContraction,
        ← comap_secondOrder (fun _ _ => reductionMatrix_eq_zero hM)
          (iterate_scaledContraction_mem hX j), ← comap_smul]
      rfl
  simp only [contractionExp, hit, comap_finset_sum, comap_smul]

end Exponentials

variable {M : Bool → W'.Res → W.Res → ℝ} {M' : Bool → W''.Res → W'.Res → ℝ}

/-- The image of a tensor of one degree has this degree. -/
theorem image_tensor_eq_zero (hM : IsResidualReduction W W' M) {d : ℤ}
    {b : Matrix (Bool × ι × W'.Res) (Bool × ι × W'.Res) ℝ}
    (hb : ∀ x x', coordinateDegree W'.deg x + coordinateDegree W'.deg x' ≠ d → b x x' = 0)
    (y z : Bool × ι × W.Res) (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d) :
    ((reductionMatrix W W' ι M)ᵀ * b * reductionMatrix W W' ι M) y z = 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, reductionMatrix,
    Matrix.of_apply]
  refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun x _ => ?_
  by_cases hy : coordinateDegree W.deg y = coordinateDegree W'.deg x
  swap; · simp [reductionMatrix_eq_zero hM hy]
  by_cases hz : coordinateDegree W.deg z = coordinateDegree W'.deg x'
  swap; · simp [reductionMatrix_eq_zero hM hz]
  rw [hb x x' (by rw [← hy, ← hz]; exact h), mul_zero, zero_mul]

/-- **The contraction along composite lines** is the sum of those along both families. -/
theorem contractionTensor_compositeLines {m m' : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × W.Res → ℝ} {e' : Fin m' → Bool × ι × W'.Res → ℝ}
    (hM : IsResidualReduction W W' M)
    (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
    (hdet : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0)
    (hdet' : (Matrix.of fun r s => actionValue W' (e' r) (e' s)).det ≠ 0) :
    contractionTensor (compositeLines M e e') (Matrix.of fun r s =>
        actionValue W (compositeLines M e e' r) (compositeLines M e e' s)) =
      (reductionMatrix W W' ι M)ᵀ *
          contractionTensor e' (Matrix.of fun r s => actionValue W' (e' r) (e' s)) *
          reductionMatrix W W' ι M +
        contractionTensor e (Matrix.of fun r s => actionValue W (e r) (e s)) := by
  set q := Matrix.of fun r s => actionValue W (e r) (e s)
  set q' := Matrix.of fun r s => actionValue W' (e' r) (e' s)
  set Q := Matrix.of fun r s => actionValue W (compositeLines M e e' r) (compositeLines M e e' s)
  have hblocks : Q.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks q 0 0 q' :=
    actionMatrix_compositeLines hM hdeg horth
  have hinv : Q⁻¹.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks q⁻¹ 0 0 q'⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv, hblocks, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _
      (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet')))]
    simp
  have himage : (reductionMatrix W W' ι M)ᵀ * contractionTensor e' q' * reductionMatrix W W' ι M =
      contractionTensor (fun r => e' r ᵥ* reductionMatrix W W' ι M) q' := by
    have h : Matrix.of (fun r => e' r ᵥ* reductionMatrix W W' ι M) =
        Matrix.of e' * reductionMatrix W W' ι M := rfl
    rw [contractionTensor, contractionTensor, h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  ext y z
  rw [himage, Matrix.add_apply, contractionTensor_apply, contractionTensor_apply,
    contractionTensor_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, add_comm]
  have hval : ∀ a b, Q⁻¹ (finSumFinEquiv a) (finSumFinEquiv b) = fromBlocks q⁻¹ 0 0 q'⁻¹ a b :=
    fun a b => congrFun (congrFun hinv a) b
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_) (Finset.sum_congr rfl fun r _ => ?_)
  all_goals
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [hval, compositeLines, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]

/-- Truncated exponentials keep formal functionals. -/
theorem contractionExp_mem (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (N : ℕ) : contractionExp c N X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (iterate_scaledContraction_mem hX j)

/-- The contracted functional is one at order zero on residual variables if the functional is. -/
theorem coeff_zero_contractionExp_residual (hN : N ≠ 0)
    (hX : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0)
    (res : List (W.gaugeData.variables ι).Point)
    (hres : ∀ x ∈ res, CompositeIndex.block? x.1 = none) :
    PowerSeries.coeff 0 (contractionExp c N X res) = if res = [] then 1 else 0 := by
  have hvan : VanishesBeyond 0 0 1 X := fun r k hr hk hlen j hj => by
    obtain rfl : j = 0 := by omega
    have hk' : k = [] := by
      rcases k with _ | ⟨⟨x | ⟨b, I, p⟩, v⟩, k⟩
      · rfl
      · simp [variableWeight] at hk
      · have := List.length_pos_of_ne_nil I.2
        simp only [List.map_cons, List.sum_cons, variableWeight, Sum.elim_inr] at hk
        omega
    rw [hk', List.append_nil, hX r hr, if_neg (List.length_pos_iff.1 hlen), map_zero]
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [contractionExp, Finset.sum_range_succ', Pi.add_apply, map_add, ← hX res hres,
    Finset.sum_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_]
  · simp
  have h := hvan.iterate c (j + 1)
  rw [show 1 - 2 * (j + 1) = 0 by omega] at h
  have h0 := (AgreeUpTo.mul_left (h res [] hres le_rfl (Nat.zero_le _))
    (algebraMap ℝ StateRing (((j + 1).factorial : ℝ)⁻¹))) 0 le_rfl
  rwa [List.append_nil, mul_zero, map_zero] at h0

variable [hd : DecidableEq ι]

/-- **A series that agrees, coefficient by coefficient, with the exponentials of a contraction of a
functional times that of the smaller action** is the latter times a formal functional, which is one
at order zero on residual variables. -/
theorem exists_eq_mul_exp_residualAction
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hvan : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (hX₀ : ∀ res : List (W.gaugeData.variables ι).Point,
      (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
        PowerSeries.coeff 0 (X res) = if res = [] then 1 else 0)
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing}
    (hΨ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c N X)) l)) :
    ∃ Y ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing,
      Ψ = mul (exp W'.residualAction) Y ∧
      EventuallyAgree variableWeight (fun _ => Y) (fun N =>
        comap (substitutionMap (componentMatrix ι M)) (contractionExp c N X)) ∧
      ∀ res : List (W'.gaugeData.variables ι).Point,
        (∀ x ∈ res, CompositeIndex.block? x.1 = none) →
          PowerSeries.coeff 0 (Y res) = if res = [] then 1 else 0 := by
  set S := substitutionMap (W := W) (W' := W') (componentMatrix ι M)
  obtain ⟨Y, hY, hYmem, -⟩ := exists_stable_limit (fun N => comap S (contractionExp c N X))
    ((eventuallyAgree_contractionExp_succ hvan c).comap S
      (variableWeight_le_of_mem_apply_substitutionMap _))
  refine ⟨Y, hYmem fun N => comap_mem S (contractionExp_mem hX N),
    funext fun l => PowerSeries.ext fun K => ?_, hY, fun res hres => ?_⟩
  · obtain ⟨N, h₁, h₂⟩ := ((hΨ l K).and ((hY.mul (exp W'.residualAction)).apply l K)).exists
    rw [h₁, h₂]
  · obtain ⟨N, h₁, h₂⟩ := ((hY.apply res 0).and (Filter.eventually_ne_atTop 0)).exists
    rw [h₁]
    split_ifs with h
    · subst h
      rw [comap_nil, coeff_zero_contractionExp_residual h₂ hX₀ [] (by simp), if_pos rfl]
    · rw [comap, map_list_sum, List.map_map]
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      obtain ⟨hlen, hk'⟩ := marked_of_mem_choices (p := fun y => CompositeIndex.block? y.1 = none)
        S (fun x hx y hy => block_of_mem_substitutionMap _ hx hy) hres hk
      refine (coeff_zero_contractionExp_residual h₂ hX₀ k hk').trans (if_neg fun hc => h ?_)
      exact List.length_eq_zero_iff.1 (by rw [← hlen, hc]; rfl)

variable {V : Interaction n P.M ι}

/-- **Fibre integrals in two steps.** A fibre integral along a reduction of a fibre integral of the
state is a fibre integral of the state along the composite, and the constants multiply. -/
theorem isFibreIntegral_composeReduction (hM : IsResidualReduction W W' M)
    (hM' : IsResidualReduction W' W'' M')
    {Ψ : List (W'.gaugeData.variables ι).Point → StateRing}
    {Ψ' : List (W''.gaugeData.variables ι).Point → StateRing} {κ κ' : LaurentSeries ℂ}
    (h : ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V) Ψ κ)
    (h' : ∃ L, IsFibreIntegral n P.aPart W'.deg W''.deg (componentMatrix ι M') L Ψ Ψ' κ') :
    ∃ L, IsFibreIntegral n P.aPart W.deg W''.deg (componentMatrix ι (composeReduction M M')) L
      (W.state V) Ψ' (κ * κ') := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨_, m, de, e, f, σ, q, g, -, hdeg, horth, hdual, hspan, hpar, hev, hqq, hdet, -, hg₂, hFg,
    hΨ, rfl⟩ := h
  obtain ⟨_, m', de', e', f', σ', q', g', -, hdeg', horth', hdual', hspan', hpar', hev', hqq',
    hdet', -, hg₂', hFg', hΨ', rfl⟩ := h'
  let F := feynmanState V W.gaugeData P.orientation P.boundaryOrientation
  have hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V)
  have hq := fun r s => (hqq r s).2
  have hq' := fun r s => (hqq' r s).2
  have hact := fun r s => actionValue_eq_exponent (fun r y => (hdeg r y).1) hq hg₂ hFg r s
  obtain ⟨Y, hY, rfl, hlim, hY₀⟩ := exists_eq_mul_exp_residualAction hF
    (exists_vanishesBeyond_feynmanState V) (coeff_zero_feynmanState_residual V)
    (eventually_coeff_eq_contractionExp hM (fun r y => (hdeg r y).1) (fun r x => (horth r x).1) hq
      hact hF hFg hΨ)
  have hact' := fun r s =>
    actionValue_eq_exponent_of_factor (fun r y => (hdeg' r y).1) hq' hg₂' hY₀ hFg' r s
  have hval' := eventually_coeff_eq_contractionExp hM' (fun r y => (hdeg' r y).1)
    (fun r x => (horth' r x).1) hq' hact' hY hFg' hΨ'
  obtain rfl : q = Matrix.of fun r s => actionValue W (e r) (e s) :=
    Matrix.ext fun r s => (hact r s).symm
  obtain rfl : q' = Matrix.of fun r s => actionValue W' (e' r) (e' s) :=
    Matrix.ext fun r s => (hact' r s).symm
  have hMM := isResidualReduction_composeReduction hM hM'
  have hdegE := compositeLines_eq_zero hM hdeg hdeg'
  obtain ⟨A, hA⟩ :=
    exists_forall_coeff_feynmanState_eq_zero V W.gaugeData P.orientation P.boundaryOrientation
  obtain ⟨Ψ₂, h₂, hΨ₂⟩ := exists_isFibreIntegral_of_frame hMM (compositeMatch σ σ') hdegE
    (coordinatePairing_compositeLines_image hM horth horth')
    (coordinatePairing_compositeLines hM horth hdual hdual') (span_compositeLines hspan hspan')
    (parity_compositeMatch σ σ' hpar hpar') (even_card_compositeDegree hev hev')
    (det_actionMatrix_compositeLines hM hdeg horth hdet hdet')
    (actionValue_image_eq_zero hMM (fun r y => (hdegE r y).1)
      fun r x => (coordinatePairing_compositeLines_image hM horth horth' r x).1)
    hF (fun y y' => hA 0 [y, y'] [] (by simp)) fun K l => ⟨_, fun res hres => hA K res l hres⟩
  rw [gaussianFactor_composite σ σ' hM hM' hdeg horth hdeg' hpar' ⟨hev, even_card_odd hqq hdet⟩
    ⟨hev', even_card_odd hqq' hdet'⟩] at h₂
  suffices he : Ψ₂ = Ψ' from ⟨_, he ▸ h₂⟩
  funext l
  refine PowerSeries.ext fun K => ?_
  set c := contractionTensor e (Matrix.of fun r s => actionValue W (e r) (e s))
  set c' := contractionTensor e' (Matrix.of fun r s => actionValue W' (e' r) (e' s))
  set b := (reductionMatrix W W' ι M)ᵀ * c' * reductionMatrix W W' ι M
  set C := (l.map variableWeight).sum
  have hc := contractionTensor_eq_zero hdeg hdet hq
  have hb := image_tensor_eq_zero (ι := ι) hM (contractionTensor_eq_zero hdeg' hdet' hq')
  obtain ⟨m₀, hm₀⟩ := exists_vanishesBeyond_feynmanState (W := W) V K C
  obtain ⟨N, hN, h₁, hN₂⟩ := ((Filter.eventually_ge_atTop m₀).and
    ((hval' l K).and (eventually_coeff_truncatedExpectation hΨ₂ l K))).exists
  obtain ⟨N', hN', hYN⟩ := ((Filter.eventually_ge_atTop N).and (hlim K (C + 2 * N))).exists
  rw [h₁, hN₂, truncatedExpectation_mul_comap (fun r y => (hdegE r y).1)
    (fun b => twist_exp (twist_residualAction W'') b) hF,
    contractionTensor_compositeLines hM hdeg horth hdet hdet']
  have hG : contractionExp c N' F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing :=
    contractionExp_mem hF N'
  have key : ∀ k : List (W''.gaugeData.variables ι).Point, (k.map variableWeight).sum ≤ C →
      AgreeUpTo K (comap (substitutionMap (componentMatrix ι (composeReduction M M')))
          (contractionExp (b + c) N F) k)
        (comap (substitutionMap (componentMatrix ι M')) (contractionExp c' N Y) k) := by
    intro k hk j hj
    have h₃ : comap (substitutionMap (componentMatrix ι M')) (contractionExp c' N
        (comap (substitutionMap (componentMatrix ι M)) (contractionExp c N' F))) k =
        comap (substitutionMap (componentMatrix ι (composeReduction M M')))
          (contractionExp b N (contractionExp c N' F)) k := by
      rw [contractionExp_comap hM hG, comap_substitutionMap_substitutionMap
        (fun x u h => componentMatrix_eq_zero hM'.1 h) (fun u y h => componentMatrix_eq_zero hM.1 h)
        (contractionExp_mem hG N)]
      simp only [sum_componentMatrix_mul]
      rfl
    refine Eq.trans (AgreeUpTo.list_sum _ (fun k' hk' => ?_) j hj)
      ((congrArg (PowerSeries.coeff j) h₃).symm.trans
        (AgreeUpTo.list_sum _ (fun k' hk' => ?_) j hj))
    · exact fun i hi => (agreeUpTo_contractionExp_add hb hc hF hm₀ hN hN'
        ((sum_map_le_of_mem_choices _ (variableWeight_le_of_mem_apply_substitutionMap _)
          hk').trans hk) i hi).symm
    · exact fun i hi => (agreeUpTo_contractionExp hYN
        ((sum_map_le_of_mem_choices _ (variableWeight_le_of_mem_apply_substitutionMap _)
          hk').trans hk) i hi).symm
  exact AgreeUpTo.list_sum _ (fun s hs => ((key s.2.1 ((Nat.le_add_left _ _).trans
    (sum_map_of_mem_splits _ hs).le)).mul_left (exp W''.residualAction s.1)).mul_left s.2.2)
      K le_rfl

end QuantisationTheory.BVBFV
