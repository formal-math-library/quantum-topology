/-
The inverse bivector of a nondegenerate holomorphic two-form in charts.
-/
import Canon.Lemmas.RozanskyWitten.Contraction
import Canon.RozanskyWitten.WeightSystem
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The bivector inverse to a two-form

* `RozanskyWitten.twoFormMatrix s`: the matrix of a two-form on coordinate space.
* `RozanskyWitten.bivectorInChart σ a`: the inverse matrix of a two-form read in the chart at `a`.
* `RozanskyWitten.raiseIndex π`: the inverse of `RozanskyWitten.lowerIndex`.
-/

open scoped Manifold ContDiff Topology Matrix
open Manifold Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m : ℕ}

/-- The matrix of a two-form on coordinate space. -/
def twoFormMatrix (s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => s ![EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)]

theorem twoForm_apply_eq (s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ)
    (u v : EuclideanSpace ℂ (Fin m)) :
    s ![u, v] = ∑ a, ∑ b, u a * twoFormMatrix s a b * v b := by
  rw [← pairing_apply]
  conv_lhs => rw [← euclidean_sum_single u, ← euclidean_sum_single v]
  simp only [map_sum, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum, sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [pairing_apply, twoFormMatrix, Matrix.of_apply]
  ring

theorem transpose_twoFormMatrix (s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ) :
    (twoFormMatrix s)ᵀ = -twoFormMatrix s := by
  ext a b
  have h := s.toAlternatingMap.map_swap
    ![EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)]
    (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)] ∘
      Equiv.swap (0 : Fin 2) 1 =
      ![EuclideanSpace.single b (1 : ℂ), EuclideanSpace.single a (1 : ℂ)] := by
    funext i; fin_cases i <;> simp
  rw [e] at h
  simpa [twoFormMatrix] using h

theorem isUnit_det_twoFormMatrix {s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ}
    (h : ∀ v, (∀ w, s ![v, w] = 0) → v = 0) : IsUnit (twoFormMatrix s).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv ?_
  have := h (WithLp.toLp 2 v) fun w => by
    rw [twoForm_apply_eq, Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul]
    have hb : ∑ a, v a * twoFormMatrix s a b = 0 := congrFun hv' b
    simp [hb]
  simpa using congrArg WithLp.ofLp this

theorem twoFormMatrix_compContinuousLinearMap (s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ)
    (A : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    twoFormMatrix (s.compContinuousLinearMap A) =
      (coordMatrix A)ᵀ * twoFormMatrix s * coordMatrix A := by
  ext a b
  have e : (A ∘ ![EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)]) =
      ![A (EuclideanSpace.single a 1), A (EuclideanSpace.single b 1)] := by
    funext i; fin_cases i <;> rfl
  rw [twoFormMatrix, Matrix.of_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, e,
    twoForm_apply_eq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, coordMatrix,
    Matrix.of_apply]
  exact Finset.sum_comm

theorem contDiffAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix (Fin m) (Fin m) ℂ} {z : E} {n : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffAt ℂ n (fun y => M y a b) z) :
    ContDiffAt ℂ n (fun y => (M y).det) z := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact ContDiffAt.sum fun p _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hM (p i) i)

theorem contDiffAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix (Fin m) (Fin m) ℂ} {z : E} {n : WithTop ℕ∞}
    (hM : ∀ a b, ContDiffAt ℂ n (fun y => M y a b) z) (h : IsUnit (M z).det) (a b : Fin m) :
    ContDiffAt ℂ n (fun y => (M y)⁻¹ a b) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((contDiffAt_det hM).inv h.ne_zero).mul (contDiffAt_det fun i j => ?_)
  by_cases hi : i = b
  · subst hi
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hi]
    exact hM i j

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin m)) X]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 2]→L[ℂ] ℂ}

variable (σ) in
/-- The inverse of the matrix of a two-form read in the chart at `a`. -/
def bivectorInChart (a : X) (z : EuclideanSpace ℂ (Fin m)) : Fin m → Fin m → ℂ := fun p q =>
  (twoFormMatrix (twoFormInChart a σ z))⁻¹ p q

theorem of_bivectorInChart (a : X) (z : EuclideanSpace ℂ (Fin m)) :
    Matrix.of (bivectorInChart σ a z) = (twoFormMatrix (twoFormInChart a σ z))⁻¹ := rfl

theorem twoFormInChart_apply (a : X) (z : EuclideanSpace ℂ (Fin m))
    (v : Fin 2 → EuclideanSpace ℂ (Fin m)) :
    twoFormInChart a σ z v =
      (show EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ from
        σ ((extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).symm z))
        fun i => chartChangeDeriv a ((extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).symm z) z (v i) :=
  rfl

theorem twoFormInChart_center (x : X) :
    twoFormInChart x σ (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x x) = σ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [twoFormInChart_apply, extChartAt_to_inv x]
  simp only [chartDeriv_center]

theorem bivectorInChart_center (x : X) :
    bivectorInChart σ x (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x x) =
      poissonBivector σ x := by
  funext p q
  rw [bivectorInChart, twoFormInChart_center]
  rfl

theorem twoFormInChart_eq_chartChange {a b : X} {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ chartOverlap (E := EuclideanSpace ℂ (Fin m)) a b)
    (v : Fin 2 → EuclideanSpace ℂ (Fin m)) :
    twoFormInChart a σ z v =
      twoFormInChart b σ (chartChange a b z) fun i => chartChangeDeriv a b z (v i) := by
  have key : ∀ x' : X, x' = (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).symm z →
      twoFormInChart a σ z v =
        (show EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ from σ x')
          fun i => chartChangeDeriv b x' (chartChange a b z) (chartChangeDeriv a b z (v i)) := by
    rintro _ rfl
    rw [twoFormInChart_apply]
    simp only [chartDeriv_comp hz (mem_chartOverlap_self hz.1)]
  exact key _ (symm_chartChange hz)

theorem nondegenerate_twoFormInChart (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X}
    {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).target)
    (v : EuclideanSpace ℂ (Fin m)) (hv : ∀ w, twoFormInChart a σ z ![v, w] = 0) : v = 0 := by
  have hax := mem_chartOverlap_self hz
  let x : X := (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).symm z
  have h := hσ.2 x (chartChangeDeriv a x z v) fun w => by
    have hw := hv (chartChangeDeriv x a (chartChange a x z) w)
    rw [twoFormInChart_apply] at hw
    refine Eq.trans ?_ hw
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact (chartDeriv_inv' hax w).symm
  have h' : chartChangeDeriv x a (chartChange a x z) (chartChangeDeriv a x z v) =
      chartChangeDeriv x a (chartChange a x z) 0 := congrArg _ h
  rwa [chartDeriv_inv hax, map_zero] at h'

theorem isUnit_det_twoFormInChart (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X}
    {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).target) :
    IsUnit (twoFormMatrix (twoFormInChart a σ z)).det :=
  isUnit_det_twoFormMatrix (nondegenerate_twoFormInChart hσ hz)

theorem contDiffAt_twoFormInChart (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X}
    {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).target) :
    ContDiffAt ℂ ω (twoFormInChart a σ) z :=
  (hσ.1 a).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)

theorem contDiffAt_bivectorInChart (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : X}
    {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ (extChartAt 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) a).target) :
    ContDiffAt ℂ ω (bivectorInChart σ a) z :=
  contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j =>
    contDiffAt_matrix_inv (M := fun y => twoFormMatrix (twoFormInChart a σ y))
      (fun k l => ((ContinuousAlternatingMap.apply ℂ (EuclideanSpace ℂ (Fin m)) ℂ
        ![EuclideanSpace.single k (1 : ℂ),
          EuclideanSpace.single l (1 : ℂ)]).contDiff.contDiffAt).comp
          z (contDiffAt_twoFormInChart hσ hz))
      (isUnit_det_twoFormInChart hσ hz) i j

/-- The transformation law of the bivector. -/
theorem bivectorInChart_eq_chartChange (hσ : IsNondegenerateHolomorphicTwoForm σ) {a b : X}
    {z : EuclideanSpace ℂ (Fin m)}
    (hz : z ∈ chartOverlap (E := EuclideanSpace ℂ (Fin m)) a b) :
    coordMatrix (chartChangeDeriv a b z) * Matrix.of (bivectorInChart σ a z) *
      (coordMatrix (chartChangeDeriv a b z))ᵀ = Matrix.of (bivectorInChart σ b (chartChange a b z)) := by
  have hb := isUnit_det_twoFormInChart hσ (chartChange_mem_overlap hz).1
  have ha := isUnit_det_twoFormInChart hσ hz.1
  have hS : twoFormMatrix (twoFormInChart a σ z) = (coordMatrix (chartChangeDeriv a b z))ᵀ *
      twoFormMatrix (twoFormInChart b σ (chartChange a b z)) * coordMatrix (chartChangeDeriv a b z) := by
    rw [← twoFormMatrix_compContinuousLinearMap]
    congr 1
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [twoFormInChart_eq_chartChange hz]
    rfl
  rw [hS, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, IsUnit.mul_iff] at ha
  rw [of_bivectorInChart, of_bivectorInChart, hS, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← mul_assoc, ← mul_assoc,
    Matrix.mul_nonsing_inv _ ha.2, one_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact ha.2), mul_one]

theorem bivectorInChart_antisymm (a : X) (z : EuclideanSpace ℂ (Fin m)) (p q : Fin m) :
    bivectorInChart σ a z q p = -bivectorInChart σ a z p q := by
  have h := congrFun (congrFun (Matrix.transpose_nonsing_inv
    (twoFormMatrix (twoFormInChart a σ z))) p) q
  rw [transpose_twoFormMatrix] at h
  by_cases hu : IsUnit (twoFormMatrix (twoFormInChart a σ z)).det
  · have hn : (-twoFormMatrix (twoFormInChart a σ z))⁻¹ =
        -(twoFormMatrix (twoFormInChart a σ z))⁻¹ :=
      Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hu])
    rw [hn] at h
    exact h
  · simp only [bivectorInChart, Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.zero_apply,
      neg_zero]

/-- A vector is recovered from its pairings. -/
theorem eq_sum_bivector {s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ}
    (h : IsUnit (twoFormMatrix s).det) (w : EuclideanSpace ℂ (Fin m)) :
    w = ∑ q, (∑ p, (twoFormMatrix s)⁻¹ q p * s ![EuclideanSpace.single p (1 : ℂ), w]) •
      EuclideanSpace.single q (1 : ℂ) := by
  conv_lhs => rw [← euclidean_sum_single w]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have h1 : ∀ p, s ![EuclideanSpace.single p (1 : ℂ), w] =
      (twoFormMatrix s *ᵥ w.ofLp) p := fun p => by
    rw [twoForm_apply_eq]
    simp [Matrix.mulVec, dotProduct]
  simp only [h1]
  show w q = ((twoFormMatrix s)⁻¹ *ᵥ (twoFormMatrix s *ᵥ w.ofLp)) q
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

/-- Raising the first index with the bivector `π`. -/
def raiseIndex (π : Fin m → Fin m → ℂ) (t : CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  ∑ q, ∑ p, ∑ a, ∑ b, (π q p * t ![EuclideanSpace.single p (1 : ℂ),
      EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)]) •
    (EuclideanSpace.proj (𝕜 := ℂ) a).smulRight
      ((EuclideanSpace.proj (𝕜 := ℂ) b).smulRight (EuclideanSpace.single q (1 : ℂ)))

theorem raiseIndex_single (π : Fin m → Fin m → ℂ)
    (t : CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) (a b : Fin m) :
    raiseIndex π t (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      ∑ q, (∑ p, π q p * t ![EuclideanSpace.single p (1 : ℂ), EuclideanSpace.single a (1 : ℂ),
        EuclideanSpace.single b (1 : ℂ)]) • EuclideanSpace.single q (1 : ℂ) := by
  simp only [raiseIndex, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single a (fun a' _ ha => by simp [ha]) (by simp),
    Finset.sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]
  simp

theorem lowerIndex_raiseIndex {s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ}
    (h : IsUnit (twoFormMatrix s).det) (t : CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) :
    lowerIndex s (raiseIndex (fun p q => (twoFormMatrix s)⁻¹ p q) t) = t := by
  refine ContinuousMultilinearMap.toMultilinearMap_injective ?_
  refine Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin m) ℂ).toBasis)
    fun i => ?_
  show lowerIndex s (raiseIndex (fun p q => (twoFormMatrix s)⁻¹ p q) t) _ = t _
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, lowerIndex_apply,
    raiseIndex_single]
  rw [← pairing_apply, map_sum]
  simp only [map_smul, pairing_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single (i 0)]
  · have h1 : ∑ q, (twoFormMatrix s)⁻¹ q (i 0) * twoFormMatrix s (i 0) q = 1 := by
      have := congrFun (congrFun (Matrix.mul_nonsing_inv _ h) (i 0)) (i 0)
      simpa [Matrix.mul_apply, mul_comm] using this
    have e : ![EuclideanSpace.single (i 0) (1 : ℂ), EuclideanSpace.single (i 1) (1 : ℂ),
        EuclideanSpace.single (i 2) (1 : ℂ)] = fun j => EuclideanSpace.single (i j) (1 : ℂ) := by
      funext j; fin_cases j <;> rfl
    calc _ = (∑ q, (twoFormMatrix s)⁻¹ q (i 0) * twoFormMatrix s (i 0) q) *
          t ![EuclideanSpace.single (i 0) (1 : ℂ), EuclideanSpace.single (i 1) (1 : ℂ),
            EuclideanSpace.single (i 2) (1 : ℂ)] := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ => by simp only [twoFormMatrix, Matrix.of_apply]; ring
      _ = _ := by rw [h1, one_mul, e]
  · intro p _ hp
    have h1 : ∑ q, (twoFormMatrix s)⁻¹ q p * twoFormMatrix s (i 0) q = 0 := by
      have := congrFun (congrFun (Matrix.mul_nonsing_inv _ h) (i 0)) p
      simpa [Matrix.mul_apply, mul_comm, Matrix.one_apply_ne (Ne.symm hp)] using this
    calc _ = (∑ q, (twoFormMatrix s)⁻¹ q p * twoFormMatrix s (i 0) q) *
          t ![EuclideanSpace.single p (1 : ℂ), EuclideanSpace.single (i 1) (1 : ℂ),
            EuclideanSpace.single (i 2) (1 : ℂ)] := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ => by simp only [twoFormMatrix, Matrix.of_apply]; ring
      _ = 0 := by rw [h1, zero_mul]
  · simp

/-- Lowering the index is injective. -/
theorem lowerIndex_injective {s : EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ}
    (h : IsUnit (twoFormMatrix s).det) : Function.Injective (lowerIndex s) := by
  intro R R' hR
  ext v w : 2
  rw [eq_sum_bivector h (R v w), eq_sum_bivector h (R' v w)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simpa using DFunLike.congr_fun hR ![EuclideanSpace.single p (1 : ℂ), v, w]

end RozanskyWitten

end
