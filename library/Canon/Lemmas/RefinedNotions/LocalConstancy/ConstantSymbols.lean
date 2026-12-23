/-
Elliptic complexes of first order with constant coefficients.
-/
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.RefinedNotions.LocalConstancy.ConstantCoefficients
import Canon.Lemmas.RefinedNotions.LocalConstancy.ExactSymbol

/-!
# Symbols of first order operators with constant coefficients

A linear bracket of first order with constant coefficients, given by a table, makes an elliptic
complex if it squares to zero and its Laplacian, formed with the transposed matrices, is that of
Euclidean space.

## Main results

* `RefinedNotions.LocalConstancy.isFirstOrderExact_firstOrderOp`: the symbol is exact.
* `RefinedNotions.LocalConstancy.isEllipticComplex_firstOrderOp`: the complex is elliptic.
-/

open scoped Manifold ContDiff Matrix
open BVTheory FurtherTheory.BVExamples FurtherNotions.PolyDifferential

noncomputable section

namespace RefinedNotions.LocalConstancy

variable {n N : ℕ} {deg : Fin N → ℤ} {L : Fin N → List (FirstOrderTerm n N 1)}

/-- The matrix of the derivatives in the direction `i`. -/
def tableMatrix (L : Fin N → List (FirstOrderTerm n N 1)) (i : Fin n) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun a b => ((L a).map fun t => if t.dir = i ∧ t.word 0 = b then t.coeff else 0).sum

/-- A product with the matrix of a table is a sum over the terms of one row. -/
theorem tableMatrix_mul (L : Fin N → List (FirstOrderTerm n N 1)) (i : Fin n)
    (M : Matrix (Fin N) (Fin N) ℤ) : tableMatrix L i * M = Matrix.of fun a b =>
      ((L a).map fun t => if t.dir = i then t.coeff * M (t.word 0) b else 0).sum := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [tableMatrix, Matrix.of_apply]
  induction L a with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul, zero_mul]
    congr 1
    by_cases h : t.dir = i <;> simp [h]

/-- The matrix of the derivatives in the direction `i`, acting on the values of the fields. -/
def tableMap (L : Fin N → List (FirstOrderTerm n N 1)) (i : Fin n) :
    (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
  ((tableMatrix L i).map (Int.cast : ℤ → ℝ)).mulVecLin.toContinuousLinearMap

/-- The operator of a table on smooth maps. -/
theorem toFieldOp_firstOrderOp {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu : ContDiff ℝ ∞ u) :
    (firstOrderOp (deg := deg) L).toFieldOp u =
      firstOrder (tableMap L) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) u := by
  have hs : ∀ (v : EuclideanSpace ℝ (Fin n)) (i : Fin 1) (x : EuclideanSpace ℝ (Fin n))
      (α : Fin 1 → Fin N), slotDeriv (E := euclideanBundle n deg) i v (fun y α => u (y 0) (α 0))
        (fun _ => x) α = fderiv ℝ u x v (α 0) := fun v i x α => by
    have h := slotDeriv_prod (E := euclideanBundle n deg) (e := fun _ : Fin 1 => u)
      (fun _ => hu) i v
    simp only [Fin.prod_univ_one, Subsingleton.elim i 0, Function.update_self] at h
    rw [Subsingleton.elim i 0, h]
  funext x a
  rw [firstOrder_apply _ _ hu, Finset.sum_apply]
  simp only [MultiOp.toFieldOp, firstOrderOp, hs, ContinuousLinearMap.id_apply]
  show _ = ∑ i, ∑ b, (((L a).map fun t =>
    if t.dir = i ∧ t.word 0 = b then t.coeff else 0).sum : ℤ) * partialDeriv i u x b
  induction L a with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, ih,
      ite_and, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
    simp [partialDeriv]

/-- The symbol of an operator of first order with constant coefficients. -/
theorem symbol_firstOrderOp {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ (Fin n)) (v : Fin N → ℝ) :
    (firstOrderOp (deg := deg) L).toFieldOp.symbol 1 f x v =
      (∑ i, partialDeriv i f x • (tableMatrix L i).map (Int.cast : ℤ → ℝ)) *ᵥ v := by
  have e := congrFun (BVTheory.iteratedCommutator_congr (IX := 𝓡 n)
    (fun u hu => toFieldOp_firstOrderOp (deg := deg) (L := L) (contMDiff_iff_contDiff.1 hu)) [f]
    (fun g hg => (List.mem_singleton.1 hg) ▸ contMDiff_iff_contDiff.2 hf)
    (fun _ => v) contMDiff_const) x
  refine e.trans ((congrFun (commutator_firstOrder _ (ContinuousLinearMap.id ℝ _) hf
    contDiff_const) x).trans ?_)
  simp [tableMap, Matrix.sum_mulVec, Matrix.smul_mulVec]

/-- **An operator of first order with constant coefficients whose Laplacian is the Euclidean one
has an exact symbol.** -/
theorem isFirstOrderExact_firstOrderOp
    (hlap : ∀ i j, tableMatrix L i * (tableMatrix L j)ᵀ + (tableMatrix L j)ᵀ * tableMatrix L i +
      (tableMatrix L j * (tableMatrix L i)ᵀ + (tableMatrix L i)ᵀ * tableMatrix L j) =
        if i = j then 2 else 0) :
    IsFirstOrderExact (firstOrderOp (deg := deg) L).toFieldOp where
  isDiffOp := isDiffOpOfOrder_congr (isDiffOpOfOrder_firstOrder _ _)
    fun u hu => toFieldOp_firstOrderOp (contMDiff_iff_contDiff.1 hu)
  exists_symbol_eq x f hf hdf v h0 := by
    have hf' := contMDiff_iff_contDiff.1 hf
    let R : Fin n → Matrix (Fin N) (Fin N) ℝ := fun i => (tableMatrix L i).map (Int.cast : ℤ → ℝ)
    have hR : ∀ i j, R i * (R j)ᵀ + (R j)ᵀ * R i + (R j * (R i)ᵀ + (R i)ᵀ * R j) =
        if i = j then 2 else 0 := fun i j => by
      have e := congrArg (Int.castRingHom ℝ).mapMatrix (hlap i j)
      rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, apply_ite
        (Int.castRingHom ℝ).mapMatrix, map_zero, map_ofNat] at e
      exact e
    let ξ : Fin n → ℝ := fun i => partialDeriv i f x
    let σ : Matrix (Fin N) (Fin N) ℝ := ∑ i, ξ i • R i
    have hσ : σ * σᵀ + σᵀ * σ = (∑ i, ξ i * ξ i) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      have h1 : σ * σᵀ = ∑ i, ∑ j, (ξ i * ξ j) • (R i * (R j)ᵀ) := by
        simp only [σ, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul_sum,
          smul_mul_smul_comm]
      have h2 : σᵀ * σ = ∑ i, ∑ j, (ξ i * ξ j) • ((R j)ᵀ * R i) := by
        simp only [σ, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul_sum,
          smul_mul_smul_comm]
        rw [Finset.sum_comm]
        simp only [mul_comm (ξ _) (ξ _)]
      have h3 : σ * σᵀ + σᵀ * σ = ∑ i, ∑ j, (ξ i * ξ j) • (R i * (R j)ᵀ + (R j)ᵀ * R i) := by
        simp only [h1, h2, smul_add, Finset.sum_add_distrib]
      have h4 : σ * σᵀ + σᵀ * σ = ∑ i, ∑ j, (ξ i * ξ j) • (R j * (R i)ᵀ + (R i)ᵀ * R j) := by
        rw [h3, Finset.sum_comm]
        simp only [mul_comm (ξ _) (ξ _)]
      refine smul_right_injective _ (two_ne_zero' ℝ) ?_
      show (2 : ℝ) • (σ * σᵀ + σᵀ * σ) = (2 : ℝ) • _
      rw [two_smul]
      nth_rewrite 1 [h3]
      rw [h4]
      simp only [← Finset.sum_add_distrib, ← smul_add, hR, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [← Finset.sum_smul, smul_comm, two_smul ℝ (1 : Matrix (Fin N) (Fin N) ℝ),
        one_add_one_eq_two]
    have hpos : ∑ i, ξ i * ξ i ≠ 0 := by
      refine fun h => hdf ?_
      have hξ : ∀ i, ξ i = 0 := fun i => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (ξ i)).1 h i
          (Finset.mem_univ i))
      rw [mfderiv_eq_fderiv]
      show (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = 0
      exact ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
        fun i => by simpa [ξ, partialDeriv] using hξ i)
    rw [symbol_firstOrderOp hf'] at h0
    refine ⟨(∑ i, ξ i * ξ i)⁻¹ • σᵀ *ᵥ v, ?_⟩
    rw [symbol_firstOrderOp hf']
    have e := congrArg (· *ᵥ v) hσ
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at e
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, add_zero] at e
    rw [Matrix.mulVec_smul, e, inv_smul_smul₀ hpos]

/-- The matrices of a table whose terms have degree one have degree one. -/
theorem degree_of_tableMatrix_ne_zero (hdeg : ∀ a, ∀ t ∈ L a, ∑ i, deg (t.word i) + 1 = deg a)
    {i : Fin n} {a b : Fin N} (h : tableMatrix L i a b ≠ 0) : deg b + 1 = deg a := by
  contrapose! h
  refine List.sum_eq_zero fun c hc => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
  refine if_neg fun hb => h ?_
  rw [← hdeg a t ht, Fin.sum_univ_one, hb.2]

/-- **A complex of first order with constant coefficients whose Laplacian is the Euclidean one is
elliptic.** -/
theorem isEllipticComplex_firstOrderOp
    (hdeg : ∀ a, ∀ t ∈ L a, ∑ i, deg (t.word i) + 1 = deg a)
    (hsq : ∀ i j, tableMatrix L i * tableMatrix L j + tableMatrix L j * tableMatrix L i = 0)
    (hlap : ∀ i j, tableMatrix L i * (tableMatrix L j)ᵀ + (tableMatrix L j)ᵀ * tableMatrix L i +
      (tableMatrix L j * (tableMatrix L i)ᵀ + (tableMatrix L i)ᵀ * tableMatrix L j) =
        if i = j then 2 else 0) :
    IsEllipticComplex (firstOrderOp (deg := deg) L).toFieldOp := by
  refine (isFirstOrderExact_firstOrderOp hlap).isEllipticComplex ?_ fun u hu => ?_
  · refine ⟨⟨1, isDiffOpOfOrder_congr (isDiffOpOfOrder_firstOrder _ _)
      fun u hu => toFieldOp_firstOrderOp (contMDiff_iff_contDiff.1 hu)⟩,
      fun u _ => by rw [projectField_euclideanBundle], fun u _ => projectField_euclideanBundle _ _,
      fun u hu a x h => ?_⟩
    have hu' := contMDiff_iff_contDiff.1 hu
    rw [toFieldOp_firstOrderOp hu', firstOrder_apply _ _ hu', Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    show ∑ b, (tableMatrix L i).map (Int.cast : ℤ → ℝ) a b * partialDeriv i u x b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hA : tableMatrix L i a b = 0
    · simp [hA]
    have e := congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N => ℝ) b) hu' i) x
    simp only [ContinuousLinearMap.proj_apply] at e
    rw [← e, show (fun y => u y b) = fun _ => (0 : ℝ) from funext fun y =>
      h y b (degree_of_tableMatrix_ne_zero hdeg hA),
      partialDeriv_const]
    exact mul_zero _
  · have hu' := contMDiff_iff_contDiff.1 hu
    have hc : ContDiff ℝ ∞ (firstOrder (tableMap L) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) u) :=
      contMDiff_iff_contDiff.1 ((isDiffOpOfOrder_firstOrder _ _).contMDiff_apply u hu)
    rw [toFieldOp_firstOrderOp hu', toFieldOp_firstOrderOp hc]
    funext x
    have hd : ∀ i, partialDeriv i
        (firstOrder (tableMap L) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) u) x =
          ∑ j, tableMap L j (partialDeriv i (partialDeriv j u) x) := fun i => by
      have hL : ∀ j, DifferentiableAt ℝ (fun y => tableMap L j (partialDeriv j u y)) x := fun j =>
        ((tableMap L j).contDiff.comp (contDiff_partialDeriv hu' j)).differentiable (by simp) x
      rw [show firstOrder (tableMap L) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) u =
          fun y => ∑ j, tableMap L j (partialDeriv j u y) from
        funext fun y => firstOrder_apply _ _ hu' y, partialDeriv, fderiv_fun_sum fun j _ => hL j,
        sum_apply]
      exact Finset.sum_congr rfl fun j _ =>
        congrFun (partialDeriv_comp (tableMap L j) (contDiff_partialDeriv hu' j) i) x
    have hs : ∀ i j, (tableMatrix L i).map (Int.cast : ℤ → ℝ) *
          (tableMatrix L j).map (Int.cast : ℤ → ℝ) +
        (tableMatrix L j).map (Int.cast : ℤ → ℝ) *
          (tableMatrix L i).map (Int.cast : ℤ → ℝ) = 0 := fun i j => by
      have e := congrArg (Int.castRingHom ℝ).mapMatrix (hsq i j)
      rwa [map_add, map_mul, map_mul, map_zero] at e
    have hm : ∀ i j (w : Fin N → ℝ), tableMap L i (tableMap L j w) =
        ((tableMatrix L i).map (Int.cast : ℤ → ℝ) *
          (tableMatrix L j).map (Int.cast : ℤ → ℝ)) *ᵥ w := fun i j w => by
      simp [tableMap, Matrix.mulVec_mulVec]
    rw [firstOrder_apply _ _ hc, Pi.zero_apply]
    simp only [hd, map_sum, ContinuousLinearMap.id_apply, hm]
    refine self_eq_neg.1 (eq_neg_of_add_eq_zero_left ?_)
    nth_rewrite 2 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [partialDeriv_comm hu' j i, ← Matrix.add_mulVec, hs, Matrix.zero_mulVec]

end RefinedNotions.LocalConstancy
