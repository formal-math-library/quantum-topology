/-
The operators of the Chern-Simons functional in a rotated frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFrame
import Canon.Lemmas.Manifold.FrameComparison.Divergence

/-!
# The operators in a rotated frame

For two frames of one metric the components of forms carry gauge transformations, holonomies,
the `L²` inner product and the extended Hessian of one frame to those of the other.

## Main definitions

* `FarTopology.InstantonClosed.turnPair T u`: the matrices `T` on the 1-form part of a pair.

## Main results

* `FarTopology.InstantonClosed.IsRotation.extendedHessian_turnPair`: the extended Hessian.
* `FarTopology.InstantonClosed.holonomy_matForm`: the holonomy, in any two frames.
* `FarTopology.InstantonClosed.IsRotation.l2Inner_matForm`: the inner product.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Matrix MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*}

/-- A field of matrices applied to the 1-form part of a pair. -/
def turnPair (T : M → Matrix (Fin 3) (Fin 3) ℝ) (u : Pair M) : Pair M :=
  (u.1, matForm T u.2)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The covariant derivative of a function in a rotated frame. -/
theorem covDeriv_matForm (e e' : OrientedFrame o) (A : Form M) (γ : M → ℍ[ℝ]) :
    covDeriv e' (matForm (e.transition e') A) γ =
      matForm (e.transition e') (covDeriv e A γ) := by
  funext a x
  simp only [covDeriv, deriv_eq_sum_transition e e', matForm, Ring.lie_def, Finset.sum_mul,
    Finset.mul_sum, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_mul_assoc, mul_smul_comm]

/-- **Gauge transformations in another frame.** -/
theorem gaugeTransform_matForm (e e' : OrientedFrame o) (g : M → ℍ[ℝ]) (A : Form M) :
    gaugeTransform e' g (matForm (e.transition e') A) =
      matForm (e.transition e') (gaugeTransform e g A) := by
  funext a x
  simp only [gaugeTransform, deriv_eq_sum_transition e e', matForm, Finset.sum_mul, Finset.mul_sum,
    smul_add, Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm]

/-- **Irreducibility does not depend on the frame of a metric.** -/
theorem IsRotation.isIrreducible_matForm (h : IsRotation e e') (A : Form M) :
    IsIrreducible e' (matForm (e.transition e') A) ↔ IsIrreducible e A := by
  refine ⟨fun hi g hg hgA => hi g hg (by rw [gaugeTransform_matForm, hgA]),
    fun hi g hg hgA => hi g hg ?_⟩
  rw [← h.matForm_symm (gaugeTransform e g A), ← gaugeTransform_matForm, hgA, h.matForm_symm]

/-- The value of a connection form on a velocity does not depend on the frame. -/
theorem alongCurve_matForm (e e' : OrientedFrame o) (A : Form M) (c : ℝ → M) (τ : ℝ) :
    alongCurve e' (matForm (e.transition e') A) c τ = alongCurve e A c τ := by
  have hv : ∀ (b : Fin 3) (v : TangentSpace (𝓡 3) (c τ)),
      e.isFrame.coeff b (c τ) v =
        ∑ a, e'.isFrame.coeff a (c τ) v * e.transition e' (c τ) a b := by
    intro b v
    have hs : v = ∑ a, e'.isFrame.coeff a (c τ) v • e'.toFun a (c τ) := by
      have h := (e'.isFrame.toBasisAt (mem_univ (c τ))).sum_repr v
      simp only [e'.isFrame.toBasisAt_coe] at h
      simp only [IsLocalFrameOn.coeff, dif_pos (mem_univ (c τ)), Module.Basis.coord_apply]
      exact h.symm
    conv_lhs => rw [hs]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  simp only [alongCurve, matForm, hv, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- **The holonomy does not depend on the frame.** -/
theorem holonomy_matForm (e e' : OrientedFrame o) (A : Form M) (c : ℝ → M) :
    holonomy e' (matForm (e.transition e') A) c = holonomy e A c := by
  have ht : IsTransport e' (matForm (e.transition e') A) c = IsTransport e A c := by
    funext u
    simp only [IsTransport, alongCurve_matForm e e' A c]
  have key : ∀ R S : (ℝ → ℍ[ℝ]) → Prop, R = S →
      open Classical in (if h : ∃! w, ∃ u, R u ∧ u (2 * Real.pi) = w then h.choose else 1 : ℍ[ℝ]) =
        if h : ∃! w, ∃ u, S u ∧ u (2 * Real.pi) = w then h.choose else 1 := fun R S hRS => by
    subst hRS; rfl
  unfold holonomy
  exact key _ _ ht

/-- The cylinder functions do not depend on the frame. -/
theorem eval_matForm (e e' : OrientedFrame o) (D : CylinderData M) (A : Form M) :
    D.eval e' (matForm (e.transition e') A) = D.eval e A := by
  simp only [CylinderData.eval, holonomy_matForm e e']

/-- **The linearised curvature in a rotated frame.** -/
theorem IsRotation.starCovCurl_matForm (h : IsRotation e e') {A b : Form M}
    (hb : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b l)) :
    starCovCurl e' (matForm (e.transition e') A) (matForm (e.transition e') b) =
      matForm (e.transition e') (starCovCurl e A b) := by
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
  rw [sum_rotation_mul_rotation_smul (h x) _ (fun k => ?_) (fun k l => ?_) a]
  · rfl
  · simp [structureFunction_swap_self e k]
  · simp only [fun m => structureFunction_swap e k l m x, neg_smul, Finset.sum_neg_distrib]
    abel

/-- The volume ratio of a rotation is one. -/
theorem IsRotation.frameRatio_eq (h : IsRotation e e') (x : M) :
    Manifold.frameRatio e.isFrame e'.toFun x = 1 := by
  rw [Manifold.frameRatio, ← transition_eq_frameMatrix,
    (mem_specialOrthogonalGroup_iff.1 (h x)).2, abs_one, inv_one]

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The divergences of the fields of two frames of one metric. -/
theorem IsRotation.frameDivergence_eq (h : IsRotation e e') (b : Fin 3) (x : M) :
    Manifold.frameDivergence e.isFrame b x =
      ∑ a, (Manifold.frameDeriv e'.toFun a (fun y => e.transition e' y a b) x +
        Manifold.frameDivergence e'.isFrame a x * e.transition e' x a b) := by
  have hd := Manifold.frameRatio_mul_frameDivergence e'.isFrame e.isFrame b x
  have hT : ∀ y a, Manifold.frameMatrix e'.isFrame e.toFun y b a = e.transition e' y a b :=
    fun y a => by rw [← transition_eq_frameMatrix, h.transition_symm, transpose_apply]
  simpa only [h.symm.frameRatio_eq, one_mul, hT] using hd

/-- **The adjoint of the covariant derivative in a rotated frame.** -/
theorem IsRotation.covAdjoint_matForm (h : IsRotation e e') {A b : Form M}
    (hb : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b l)) :
    covAdjoint e' (matForm (e.transition e') A) (matForm (e.transition e') b) =
      covAdjoint e A b := by
  funext x
  have horth : ∀ k l, ∑ a, e.transition e' x a k * e.transition e' x a l =
      if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun (h.transpose_mul x) k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [covAdjoint, neg_inj, deriv_matForm e e' hb, lie_matForm]
  simp only [matForm, h.frameDivergence_eq, Finset.smul_sum, smul_smul, Finset.sum_add_distrib,
    add_smul, Finset.sum_smul]
  have h1 : ∀ X : Fin 3 → Fin 3 → ℍ[ℝ],
      ∑ a, ∑ l, ∑ k, (e.transition e' x a k * e.transition e' x a l) • X k l = ∑ l, X l l := by
    intro X
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, horth, ite_smul]
  rw [Finset.sum_comm (γ := Fin 3) (f := fun a l =>
      Manifold.frameDeriv e'.toFun a (fun y => e.transition e' y a l) x • b l x),
    Finset.sum_comm (γ := Fin 3) (f := fun a l =>
      (Manifold.frameDivergence e'.isFrame a x * e.transition e' x a l) • b l x)]
  rw [show ∑ a, ∑ l, ∑ k, (e.transition e' x a l * e.transition e' x a k) • e.deriv k (b l) x =
      ∑ l, e.deriv l (b l) x by simpa [mul_comm] using h1 fun k l => e.deriv k (b l) x,
    show ∑ a, ∑ k, ∑ l, (e.transition e' x a k * e.transition e' x a l) • ⁅A k x, b l x⁆ =
      ∑ l, ⁅A l x, b l x⁆ by
      rw [← h1 fun k l => ⁅A k x, b l x⁆]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  abel

/-- **The extended Hessian in a rotated frame.** -/
theorem IsRotation.extendedHessian_turnPair (h : IsRotation e e') {A : Form M} {u : Pair M}
    (hu : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 l)) :
    extendedHessian e' (matForm (e.transition e') A) (turnPair (e.transition e') u) =
      turnPair (e.transition e') (extendedHessian e A u) := by
  refine Prod.ext (h.covAdjoint_matForm hu) ?_
  funext a x
  simp only [extendedHessian, turnPair, covDeriv_matForm e e', h.starCovCurl_matForm hu, matForm,
    smul_add, Finset.sum_add_distrib]

omit [T2Space M] in
/-- Frames of one metric have one volume. -/
theorem IsRotation.frameVolume_eq (h : IsRotation e e') :
    Manifold.frameVolume e'.toFun = Manifold.frameVolume e.toFun := by
  rw [Manifold.frameVolume_eq_withDensity_frameRatio e.isFrame e'.isFrame]
  simp only [h.frameRatio_eq, ENNReal.ofReal_one]
  exact withDensity_one

omit [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise inner product of forms does not depend on the frame of a metric. -/
theorem IsRotation.sum_inner_matForm (h : IsRotation e e') (ν b : Form M) (x : M) :
    ∑ a, ⟪matForm (e.transition e') ν a x, matForm (e.transition e') b a x⟫ =
      ∑ a, ⟪ν a x, b a x⟫ := by
  have horth : ∀ k l, ∑ a, e.transition e' x a k * e.transition e' x a l =
      if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun (h.transpose_mul x) k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have key : ∀ U : Fin 3 → Fin 3 → ℝ, (∀ k l, ∑ a, U a k * U a l = if k = l then 1 else 0) →
      ∑ a, ⟪∑ k, U a k • ν k x, ∑ l, U a l • b l x⟫ = ∑ k, ⟪ν k x, b k x⟫ := by
    intro U hU
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hU]
  exact key (fun a k => e.transition e' x a k) horth

omit [T2Space M] in
/-- **The `L²` inner product in a rotated frame.** -/
theorem IsRotation.l2Inner_matForm (h : IsRotation e e') (ν b : Form M) :
    l2Inner e' (matForm (e.transition e') ν) (matForm (e.transition e') b) = l2Inner e ν b := by
  simp only [l2Inner, h.frameVolume_eq, h.sum_inner_matForm]

end FarTopology.InstantonClosed
