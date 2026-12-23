import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian

/-!
# Two frames and their cofactors

For two positively oriented frames `e`, `e'` with matrix `T` the components of 1-forms change by
`T` and those of 2-forms read through the Hodge stars by the cofactors `det T • T⁻ᵀ`.  So the
covariant rotation of one frame goes to that of the other, and a form orthogonal to the gauge
orbit for one metric has, moved by the cofactors, the same property for the other.

## Main definitions

* `FarTopology.InstantonClosed.cofactorField e e'`: the cofactors of the matrix of `e'` in `e`.
* `FarTopology.InstantonClosed.IsGaugeOrthogonal e A V`: orthogonality to the gauge orbit.

## Main results

* `FarTopology.InstantonClosed.starCovCurl_matForm_transition`: the rotation in another frame.
* `FarTopology.InstantonClosed.IsGaugeOrthogonal.matForm_cofactor`: orthogonality in another
  frame.
* `FarTopology.InstantonClosed.isGaugeOrthogonal_starCurvature`,
  `FarTopology.InstantonClosed.isGaugeOrthogonal_gradient`: the two parts of the vector field.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The cofactors of the matrix of `e'` in `e`. -/
def cofactorField (e e' : OrientedFrame o) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  (e.transition e' x).det • (e.transition e' x)ᵀ⁻¹

/-- The entries of the cofactors are the minors. -/
theorem cofactorField_apply (e e' : OrientedFrame o) (x : M) (a b : Fin 3) :
    cofactorField e e' x a b =
      e.transition e' x (a + 1) (b + 1) * e.transition e' x (a + 2) (b + 2) -
        e.transition e' x (a + 1) (b + 2) * e.transition e' x (a + 2) (b + 1) :=
  det_smul_inv_transpose_apply (det_transition_pos e e' x).ne' a b

/-- The cofactors of the two directions are inverse. -/
theorem cofactorField_mul (e e' : OrientedFrame o) (x : M) :
    cofactorField e' e x * cofactorField e e' x = 1 := by
  have h : (e.transition e' x)⁻¹ = e'.transition e x := congrFun (inv_transition e e') x
  have hu : IsUnit (e.transition e' x).det := (det_transition_pos e e' x).ne'.isUnit
  rw [cofactorField, cofactorField, ← h, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ (by rwa [Matrix.det_transpose]),
    smul_mul_smul_comm, inv_mul_cancel₀ hu.ne_zero, one_smul,
    Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose])]

/-- Moving by the cofactors and back. -/
theorem matForm_cofactorField_symm (e e' : OrientedFrame o) (V : Form M) :
    matForm (cofactorField e' e) (matForm (cofactorField e e') V) = V := by
  simp only [matForm_matForm, cofactorField_mul, matForm_one]

/-- Moving by the transition and back. -/
theorem matForm_transition_symm (e e' : OrientedFrame o) (V : Form M) :
    matForm (e'.transition e) (matForm (e.transition e') V) = V := by
  simp only [matForm_matForm, transition_mul_transition_eq_one, matForm_one]

/-- The components moved by the cofactors of a connection form one. -/
theorem isConnection_matForm_cofactor (e e' : OrientedFrame o) {V : Form M} (hV : IsConnection V) :
    IsConnection (matForm (cofactorField e e') V) := fun a => by
  refine ⟨contMDiff_finsetSum fun b _ => ?_, fun x => ?_⟩
  · simp only [cofactorField_apply]
    exact (((contMDiff_transition e e' _ _).mul (contMDiff_transition e e' _ _)).sub
      ((contMDiff_transition e e' _ _).mul (contMDiff_transition e e' _ _))).smul (hV b).1
  · simp [matForm, Fin.sum_univ_three, (hV 0).2 x, (hV 1).2 x, (hV 2).2 x]

/-- **The covariant rotation in another frame.** -/
theorem starCovCurl_matForm_transition (e e' : OrientedFrame o) (A : Form M) {b : Form M}
    (hb : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b l)) :
    starCovCurl e' (matForm (e.transition e') A) (matForm (e.transition e') b) =
      matForm (cofactorField e e') (starCovCurl e A b) := by
  funext a x
  simp only [starCovCurl]
  rw [exteriorDeriv_matForm e e' hb, lie_matForm, lie_matForm]
  conv_lhs => rw [Finset.sum_comm (f := fun k l =>
    (e.transition e' x (a + 2) k * e.transition e' x (a + 1) l) • ⁅A k x, b l x⁆)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    show _ = (e.transition e' x (a + 1) k * e.transition e' x (a + 2) l) •
      (e.deriv k (b l) x - e.deriv l (b k) x -
        ∑ n, Manifold.structureFunction e.isFrame k l n x • b n x +
        ⁅A k x, b l x⁆ - ⁅A l x, b k x⁆) by
    rw [mul_comm (e.transition e' x (a + 2) l)]; module]
  rw [sum_mul_mul_smul_eq_cofactor (det_transition_pos e e' x).ne' _ (fun k => ?_)
    (fun k l => ?_) a]
  · rfl
  · simp [structureFunction_swap_self e k]
  · simp only [fun m => structureFunction_swap e k l m x, neg_smul, Finset.sum_neg_distrib]
    abel

variable [MeasurableSpace M] [BorelSpace M]

/-- The form `V` is orthogonal to the infinitesimal gauge orbit of `A` for the metric of the
frame. -/
def IsGaugeOrthogonal (e : OrientedFrame o) (A V : Form M) : Prop :=
  ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
    l2Inner e V (covDeriv e A ξ) = 0

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- Sums and multiples of orthogonal forms are orthogonal. -/
theorem IsGaugeOrthogonal.add_smul {A V W : Form M} (hA : IsConnection A)
    (hV : IsGaugeOrthogonal e A V) (hW : IsGaugeOrthogonal e A W) (hVc : ∀ a, Continuous (V a))
    (hWc : ∀ a, Continuous (W a)) (c : ℝ) : IsGaugeOrthogonal e A (V + c • W) := by
  intro ξ hs hr
  have hd : ∀ a, Continuous (covDeriv e A ξ a) := fun a =>
    (contMDiff_covDeriv e hA hs a).continuous
  have hV0 := hV ξ hs hr
  have hW0 := hW ξ hs hr
  simp only [l2Inner] at hV0 hW0 ⊢
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [integral_add (integrable_inner_forms e hVc hd)
      ((integrable_inner_forms e hWc hd).const_mul c),
    integral_const_mul, hV0, hW0, mul_zero, add_zero]

omit [T2Space M] in
/-- **Orthogonality in another frame.** The inner product of a form moved by the cofactors with
one moved by the transition is that of the two forms. -/
theorem IsGaugeOrthogonal.matForm_cofactor (e e' : OrientedFrame o) {A V : Form M}
    (h : IsGaugeOrthogonal e A V) :
    IsGaugeOrthogonal e' (matForm (e.transition e') A) (matForm (cofactorField e e') V) := by
  intro ξ hs hr
  rw [covDeriv_matForm, ← h ξ hs hr]
  simp only [l2Inner]
  rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame e'.isFrame]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hdet := det_transition_pos e e' x
  unfold cofactorField
  simp only [real_inner_comm (matForm (e.transition e') (covDeriv e A ξ) _ x)]
  rw [sum_inner_matForm_cofactor (covDeriv e A ξ) V x hdet.ne']
  simp only [Manifold.frameRatio, ← transition_eq_frameMatrix, abs_of_pos hdet, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hdet.ne', one_mul]
  exact Finset.sum_congr rfl fun a _ => real_inner_comm _ _

/-- An orthogonal smooth form is coclosed. -/
theorem IsGaugeOrthogonal.covAdjoint_eq_zero {A V : Form M} (h : IsGaugeOrthogonal e A V)
    (hA : IsConnection A) (hV : IsConnection V) : covAdjoint e A V = 0 :=
  covAdjoint_eq_zero_of_forall_l2Inner hA hV h

variable (P : PerturbationFamily e)

omit [T2Space M] [CompactSpace M] in
/-- The gradient of the zero element vanishes. -/
theorem gradient_zero_element (A : Form M) :
    P.gradient P.zero A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, PerturbationFamily.zero]

include P in
/-- The curvature is orthogonal to the gauge orbit. -/
theorem isGaugeOrthogonal_starCurvature {A : Form M} (hA : IsConnection A) :
    IsGaugeOrthogonal e A (starCurvature e A) := fun ξ hs hr => by
  have h := l2Inner_vectorField_covDeriv P
    P.zero hA hs hr
  rwa [vectorField, gradient_zero_element, add_zero] at h

/-- **The gradient is orthogonal to the gauge orbit.** -/
theorem isGaugeOrthogonal_gradient (π : P.Element) {A : Form M} (hA : IsConnection A) :
    IsGaugeOrthogonal e A (P.gradient π A) := by
  have h := IsGaugeOrthogonal.add_smul hA
    (fun ξ hs hr => l2Inner_vectorField_covDeriv P π hA hs hr :
      IsGaugeOrthogonal e A (vectorField P π A))
    (isGaugeOrthogonal_starCurvature P hA)
    (fun a => ((isConnection_vectorField P π hA) a).1.continuous)
    (fun a => ((isConnection_starCurvature hA) a).1.continuous) (-1)
  rwa [show vectorField P π A + (-1 : ℝ) • starCurvature e A = P.gradient π A by
    rw [vectorField]; module] at h

end FarTopology.InstantonClosed
