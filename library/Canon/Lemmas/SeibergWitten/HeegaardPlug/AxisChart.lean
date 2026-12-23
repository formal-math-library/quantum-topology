/-
The linearised equation along the axis of a field on three-space.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# The surface of an axis

Let a field on three-space run along an axis. The product of the axis and the line is a holomorphic
curve for the left multiplication by the field. We compute its linearised equation in a complex
frame of the planes across the axis.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.exists_isComplexChart_axis`: the linearised equation.
-/

open Complex Manifold Set SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The part of a vector across the axis. -/
def crossPart : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  ofRealCLM.comp (EuclideanSpace.proj 1) + I • ofRealCLM.comp (EuclideanSpace.proj 2)

theorem crossPart_apply (p : EuclideanSpace ℝ (Fin 3)) : crossPart p = ⟨p 1, p 2⟩ := by
  simp [crossPart, Complex.ext_iff]

theorem crossPart_spacePoint (x : ℝ) : crossPart (spacePoint (x, 0)) = 0 := by
  simp [crossPart_apply, spacePoint, Complex.ext_iff]

/-- The vectors across the axis. -/
def crossVector : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  isBoundedLinearMap_spacePoint.toContinuousLinearMap.comp
    ((I • ofRealCLM.comp reCLM).prod imCLM)

theorem crossVector_apply (z : ℂ) : crossVector z = spacePoint (z.re * I, z.im) := by
  change spacePoint (I * z.re, z.im) = _
  rw [mul_comm]

theorem crossPart_crossVector (z : ℂ) : crossPart (crossVector z) = z := by
  simp [crossVector_apply, crossPart_apply, spacePoint]

/-- A vector is the sum of its parts along the axis and across it. -/
theorem spacePoint_add_crossVector (u : EuclideanSpace ℝ (Fin 3)) :
    spacePoint (u 0, 0) + crossVector (crossPart u) = u := by
  rw [crossVector_apply, crossPart_apply]
  ext k
  fin_cases k <;> simp [spacePoint]

/-- Coordinates near the axis: the curve `γ` on it, and the frame `E` of the planes across it. -/
def axisMap (γ : ℝ → ℝ) (E : ℝ → ℂ →L[ℝ] ℂ) (x : ℂ × ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (x.1.im, spacePoint (γ x.1.re, 0) + crossVector (E x.1.re x.2))

section

variable {γ : ℝ → ℝ} {E : ℝ → ℂ →L[ℝ] ℂ}

theorem contDiff_axisMap (hγ : ContDiff ℝ ∞ γ) (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ (axisMap γ E) :=
  have h1 : ContDiff ℝ ∞ fun x : ℂ × ℂ => x.1.re := reCLM.contDiff.comp contDiff_fst
  (imCLM.contDiff.comp contDiff_fst).prodMk ((isBoundedLinearMap_spacePoint.contDiff.comp
    ((ofRealCLM.contDiff.comp (hγ.comp h1)).prodMk contDiff_const)).add
      (crossVector.contDiff.comp ((hE.comp h1).clm_apply contDiff_snd)))

/-- The differential of the coordinates near the axis. -/
theorem fderiv_axisMap (hγ : ContDiff ℝ ∞ γ) (hE : ContDiff ℝ ∞ E) (x a : ℂ × ℂ) :
    fderiv ℝ (axisMap γ E) x a = (a.1.im, spacePoint ((deriv γ x.1.re * a.1.re : ℝ), 0) +
      crossVector (E x.1.re a.2 + a.1.re • deriv E x.1.re x.2)) := by
  have h0 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := x)
  have h1 := reCLM.hasFDerivAt.comp x h0
  have h2 := (hγ.differentiable (by simp) x.1.re).hasDerivAt.comp_hasFDerivAt x h1
  have h3 := ((hE.differentiable (by simp) x.1.re).hasFDerivAt.comp x h1).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := x))
  have h4 := (imCLM.hasFDerivAt.comp x h0).prodMk
    ((isBoundedLinearMap_spacePoint.hasFDerivAt.comp x ((ofRealCLM.hasFDerivAt.comp x h2).prodMk
      (hasFDerivAt_const 0 x))).add (crossVector.hasFDerivAt.comp x h3))
  refine (congrArg (· a) h4.fderiv).trans ?_
  simp [fderiv_eq_smul_deriv]
  rfl

/-- The differential in the sense of manifolds. -/
theorem mfderiv_axisMap (hγ : ContDiff ℝ ∞ γ) (hE : ContDiff ℝ ∞ E) (x a : ℂ × ℂ) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (axisMap γ E) x a :
      ℝ × EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (axisMap γ E) x a := by
  have h1 := (contDiff_axisMap hγ hE).fst.differentiable (by simp) x
  have h2 := (contDiff_axisMap hγ hE).snd.differentiable (by simp) x
  refine (congrArg (· a) (mfderiv_prodMk h1.mdifferentiableAt h2.mdifferentiableAt)).trans ?_
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  exact congrArg (· a) (h1.fderiv_prodMk h2).symm

end

namespace ExactField

variable {N : ExactField (Manifold.Orientation.euclidean 3)} {σ t : ℝ} {γ m c : ℝ → ℝ}
  {E : ℝ → ℂ →L[ℝ] ℂ}

/-- The almost complex structure of an exact field on three-space is smooth. -/
theorem contDiff_leftMul (N : ExactField (Manifold.Orientation.euclidean 3)) :
    ContDiff ℝ ∞ fun p => leftMul N.isFrame N.field p := by
  rw [← contDiffOn_univ]
  refine ((EmbeddedContact.Flat.contDiffOn_chartStructure_leftMul N.isFrame N.contMDiff
    (0 : EuclideanSpace ℝ (Fin 3))).mono (by simp [chartAt_self_eq])).congr fun p _ => ?_
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [EmbeddedContact.chartStructure, EmbeddedContact.lineChange,
    tangentCoordChange_modelSpace_eq_id]
  rfl

/-- An exact field on three-space as a map. -/
def spaceField (N : ExactField (Manifold.Orientation.euclidean 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  N.vector (N.field p) p

theorem contDiff_spaceField (N : ExactField (Manifold.Orientation.euclidean 3)) :
    ContDiff ℝ ∞ N.spaceField :=
  contMDiff_vectorSpace_iff_contDiff.1 N.contMDiff_vector

/-- The derivative of an exact field in the directions across the axis. -/
theorem hasDerivAt_spaceField (N : ExactField (Manifold.Orientation.euclidean 3))
    (p : EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    HasDerivAt (fun s : ℝ => N.spaceField (p + s • crossVector z))
      (fderiv ℝ N.spaceField p (crossVector z)) 0 :=
  have h1 : HasDerivAt (fun s : ℝ => p + s • crossVector z) (crossVector z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (crossVector z)).const_add p
  (N.contDiff_spaceField.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
    (by simp)

/-- The field and the time are a complex line. -/
theorem leftMul_spaceField (N : ExactField (Manifold.Orientation.euclidean 3))
    (p : EuclideanSpace ℝ (Fin 3)) : leftMul N.isFrame N.field p (0, N.spaceField p) =
      (-(N.field p ⬝ᵥ N.field p), 0) := by
  refine (N.leftMul_eq p _).trans ?_
  simp only [spaceField, coord_vector, cross_self, zero_smul, add_zero]
  simp [vector]
  rfl

/-- The almost complex structure of the unit field. -/
theorem leftMul_unit (N : ExactField (Manifold.Orientation.euclidean 3)) (σ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    leftMul N.isFrame (fun p => (σ / √(N.field p ⬝ᵥ N.field p)) • N.field p) p =
      (σ / √(N.field p ⬝ᵥ N.field p)) • leftMul N.isFrame N.field p := by
  refine ContinuousLinearMap.ext fun w => ?_
  let B := (N.isFrame.toBasisAt (mem_univ p)).equivFun
  let r := σ / √(N.field p ⬝ᵥ N.field p)
  refine Prod.ext (show -(r • N.field p ⬝ᵥ B w.2) = r * -(N.field p ⬝ᵥ B w.2) by simp)
    (show B.symm (w.1 • r • N.field p + (r • N.field p) ⨯₃ B w.2) =
      r • B.symm (w.1 • N.field p + N.field p ⨯₃ B w.2) from ?_)
  rw [← map_smul, smul_add, map_smul, smul_comm w.1]
  rfl

/-- The almost complex structure of the unit field is smooth, where the field is not zero. -/
theorem contDiffOn_leftMul_unit (N : ExactField (Manifold.Orientation.euclidean 3)) (σ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ p ∈ U, N.field p ≠ 0) : ContDiffOn ℝ ∞ (fun p =>
      leftMul N.isFrame (fun p => (σ / √(N.field p ⬝ᵥ N.field p)) • N.field p) p) U := by
  have h1 : ContDiff ℝ ∞ N.field := contMDiff_iff_contDiff.1 N.contMDiff
  have h2 : ContDiff ℝ ∞ fun p => N.field p ⬝ᵥ N.field p :=
    ContDiff.sum fun k _ => (contDiff_pi.1 h1 k).mul (contDiff_pi.1 h1 k)
  have h3 (p) (hp : p ∈ U) : N.field p ⬝ᵥ N.field p ≠ 0 := fun h =>
    hU p hp (dotProduct_self_eq_zero.1 h)
  have h4 : ContDiffOn ℝ ∞ (fun p => σ / √(N.field p ⬝ᵥ N.field p)) U :=
    contDiffOn_const.div (h2.contDiffOn.sqrt h3) fun p hp => (Real.sqrt_pos.2
      ((h3 p hp).symm.lt_of_le (Finset.sum_nonneg fun k _ => mul_self_nonneg _))).ne'
  simp only [leftMul_unit]
  exact h4.smul N.contDiff_leftMul.contDiffOn

/-- The almost complex structure on the plane across the axis. -/
def crossMul (N : ExactField (Manifold.Orientation.euclidean 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    ℂ →L[ℝ] ℂ :=
  crossPart.comp ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
    ((leftMul N.isFrame N.field p).comp
      ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp crossVector)))

/-- The derivative of the field on the plane across the axis. -/
def crossDeriv (N : ExactField (Manifold.Orientation.euclidean 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    ℂ →L[ℝ] ℂ :=
  crossPart.comp ((fderiv ℝ N.spaceField p).comp crossVector)

/-- The almost complex structure across the field. -/
theorem crossPart_leftMul {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0)
    (hX : N.spaceField p = spacePoint (r, 0)) (u : EuclideanSpace ℝ (Fin 3)) :
    crossPart (leftMul N.isFrame N.field p (0, u)).2 = N.crossMul p (crossPart u) := by
  have h1 : ((0 : ℝ), u) = (u 0 / r) • (0, N.spaceField p) + (0, crossVector (crossPart u)) := by
    refine Prod.ext (by simp) ((spacePoint_add_crossVector u).symm.trans
      (congrArg (· + crossVector (crossPart u)) ?_))
    rw [hX]
    ext k
    fin_cases k <;> simp [spacePoint, hr]
  rw [h1, map_add, map_smul, leftMul_spaceField, Prod.snd_add, map_add, Prod.smul_snd, smul_zero,
    map_zero, zero_add]
  rfl

/-- The curve `γ` on the axis runs along the field `N`, which has length one there. In the complex
frame `E` of the planes across the axis the derivative of the flow has the coefficients `m` and
`c`. -/
structure IsAxisFrame (N : ExactField (Manifold.Orientation.euclidean 3)) (σ : ℝ) (γ : ℝ → ℝ)
    (E : ℝ → ℂ →L[ℝ] ℂ) (m c : ℝ → ℝ) (t : ℝ) : Prop where
  pos : 0 < γ t
  deriv_pos : 0 < deriv γ t
  dotProduct_self : N.field (spacePoint (γ t, 0)) ⬝ᵥ N.field (spacePoint (γ t, 0)) = 1
  spaceField_apply : N.spaceField (spacePoint (γ t, 0)) = spacePoint ((deriv γ t : ℝ), 0)
  injective : Function.Injective (E t)
  crossMul_apply (y : ℂ) : N.crossMul (spacePoint (γ t, 0)) (E t y) = σ * E t (I * y)
  crossDeriv_apply (y : ℂ) : N.crossDeriv (spacePoint (γ t, 0)) (E t y) =
    deriv E t y - E t (2 * c t * y.im - m t * conj y)

/-- The derivative of a structure applied to a vector field that is equal to `X` at the point, if it
takes `X` to the time. -/
private theorem hasDerivAt_structure {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : P → ℝ × P →L[ℝ] ℝ × P} {X : P → P} (h0 : ∀ p, (T p (0, X p)).2 = 0) {p u : ℝ → P}
    {p' u' : P} {s : ℝ} (hp : HasDerivAt p p' s) (hu : HasDerivAt u u' s) (h : u s = X (p s))
    (hT : DifferentiableAt ℝ T (p s)) (hX : DifferentiableAt ℝ X (p s)) :
    HasDerivAt (fun s => (T (p s) (0, u s)).2) (T (p s) (0, u' - fderiv ℝ X (p s) p')).2 s := by
  have h1 := (hasDerivAt_const s (0 : ℝ)).prodMk (hu.sub (hX.hasFDerivAt.comp_hasDerivAt s hp))
  have h2 : HasDerivAt (fun s => T (p s) (0, u s - X (p s))) _ s :=
    (hT.hasFDerivAt.comp_hasDerivAt s hp).clm_apply h1
  refine (((ContinuousLinearMap.snd ℝ ℝ P).hasFDerivAt.comp_hasDerivAt s h2).congr_deriv
    ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp [h, Prod.mk_zero_zero]
  · have h3 : ((0 : ℝ), u s) = (0, u s - X (p s)) + (0, X (p s)) := by simp
    beta_reduce
    rw [h3, map_add, Prod.snd_add, h0, add_zero]
    rfl

/-- The derivative of the almost complex structure across the axis. -/
private theorem IsAxisFrame.hasDerivAt {z : ℂ} (A : N.IsAxisFrame σ γ E m c z.re)
    (hN : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < p 0 → N.field p ≠ 0) (hσ : σ * σ = 1)
    (hγ : ContDiff ℝ ∞ γ) (hE : ContDiff ℝ ∞ E) (y : ℂ) : HasDerivAt (fun s : ℝ => crossPart
      (leftMul N.isFrame (fun p => (σ / √(N.field p ⬝ᵥ N.field p)) • N.field p)
        (axisMap γ E (z, s • y)).2 (0, (fderiv ℝ (axisMap γ E) (z, s • y) (1, 0)).2)).2)
      (E z.re (I * (2 * c z.re * y.im - m z.re * conj y))) 0 := by
  have h0 (L : ℂ →L[ℝ] ℂ) (a : EuclideanSpace ℝ (Fin 3)) :
      HasDerivAt (fun s : ℝ => a + crossVector (L (s • y))) (crossVector (L y)) 0 :=
    ((crossVector.comp L).hasFDerivAt.comp_hasDerivAt 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const y)).const_add a
  have h1 (s : ℝ) : (fderiv ℝ (axisMap γ E) (z, s • y) (1, 0)).2 =
      spacePoint ((deriv γ z.re : ℝ), 0) + crossVector (deriv E z.re (s • y)) := by
    simp [fderiv_axisMap hγ hE]
  simp only [h1]
  have h2 := hasDerivAt_structure (T := fun p => leftMul N.isFrame
    (fun p => (σ / √(N.field p ⬝ᵥ N.field p)) • N.field p) p) (X := N.spaceField) (fun p => ?_)
      (h0 (E z.re) (spacePoint (γ z.re, 0))) (h0 (deriv E z.re)
        (spacePoint ((deriv γ z.re : ℝ), 0))) ?_ ?_
        (N.contDiff_spaceField.differentiable (by simp) _)
  · refine (crossPart.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv ?_
    simp only [zero_smul, map_zero, add_zero]
    rw [leftMul_unit, A.dotProduct_self, Real.sqrt_one, div_one, smul_apply, Prod.smul_snd,
      map_smul, crossPart_leftMul A.deriv_pos.ne' A.spaceField_apply, map_sub,
      crossPart_crossVector]
    have h3 : crossPart (fderiv ℝ N.spaceField (spacePoint (γ z.re, 0))
        (crossVector (E z.re y))) = _ :=
      A.crossDeriv_apply y
    rw [h3, sub_sub_cancel, A.crossMul_apply, real_smul, ← mul_assoc, ← ofReal_mul, hσ, ofReal_one,
      one_mul]
  · rw [leftMul_unit, smul_apply, leftMul_spaceField, Prod.smul_snd, smul_zero]
  · simpa using A.spaceField_apply.symm
  · refine ((N.contDiffOn_leftMul_unit σ hN).differentiableOn (by simp)).differentiableAt
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mem_nhds ?_)
    simpa [spacePoint] using A.pos

/-- The coordinates near the axis are a local diffeomorphism. -/
theorem IsAxisFrame.isInvertible_fderiv {x : ℂ × ℂ} (A : N.IsAxisFrame σ γ E m c x.1.re)
    (hγ : ContDiff ℝ ∞ γ) (hE : ContDiff ℝ ∞ E) : (fderiv ℝ (axisMap γ E) x).IsInvertible := by
  have h1 : Function.Injective (fderiv ℝ (axisMap γ E) x) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    rw [fderiv_axisMap hγ hE] at ha
    have h2 := congrArg (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.2 0, crossPart q.2)) ha
    have h3 : a.1.re = 0 := by
      simpa [spacePoint, crossVector_apply, A.deriv_pos.ne'] using congrArg Prod.fst h2
    have h4 : E x.1.re a.2 = 0 := by
      have h4 := congrArg Prod.snd h2
      simp only [map_add, crossPart_spacePoint, crossPart_crossVector] at h4
      simpa [h3] using h4
    exact Prod.ext (Complex.ext h3 (congrArg Prod.fst ha))
      ((injective_iff_map_eq_zero _).1 A.injective _ h4)
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (axisMap γ E) x).toLinearMap) (by simp)).1 h1
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (axisMap γ E) x).toLinearMap
    ⟨h1, h2⟩).toContinuousLinearEquiv, rfl⟩

/-- **The linearised equation along the axis** of a field on three-space. -/
theorem exists_isComplexChart_axis
    (hN : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < p 0 → N.field p ≠ 0) (hσ : |σ| = 1)
    (hγ : ContDiff ℝ ∞ γ) (hE : ContDiff ℝ ∞ E) {V : Set ℂ} (hV : IsOpen V)
    (h : ∀ z ∈ V, N.IsAxisFrame σ γ E m c z.re) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, IsComplexChart N.isFrame
      (fun _ p => (σ / √(N.field p ⬝ᵥ N.field p)) • N.field p) {x | x.1 ∈ V ∧ ‖x.2‖ < ε}
        (axisMap γ E) J ∧ ∀ z ∈ V, ∀ y : ℂ, curveLead J z y = I * y ∧ curveTurn J z y = σ * y ∧
          curveTerm J z y = c z.re * (y - conj y) - m z.re * I * conj y := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hG := contDiff_axisMap hγ hE
  set G := axisMap γ E with hGd
  have hDi (x : ℂ × ℂ) (hx : x.1 ∈ V) : (fderiv ℝ G x).IsInvertible :=
    (h x.1 hx).isInvertible_fderiv hγ hE
  let v (p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
    (σ / √(N.field p ⬝ᵥ N.field p)) • N.field p
  let J (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (fderiv ℝ G x).inverse.comp ((leftMul N.isFrame v (G x).2).comp (fderiv ℝ G x))
  have hDJ {x : ℂ × ℂ} (hx : x.1 ∈ V) (a : ℂ × ℂ) :
      fderiv ℝ G x (J x a) = leftMul N.isFrame v (G x).2 (fderiv ℝ G x a) :=
    (hDi x hx).self_apply_inverse _
  have hO : IsOpen {x : ℂ × ℂ | x.1 ∈ V ∧ ‖x.2‖ < ε} := (hV.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right le_rfl
  have hJs : ContDiffOn ℝ ∞ J {x | x.1 ∈ V ∧ ‖x.2‖ < ε} := by
    refine ContDiffOn.clm_comp (fun x hx => ?_) (((N.contDiffOn_leftMul_unit σ hN).comp
      hG.snd.contDiffOn fun x hx => ?_).clm_comp hG'.contDiffOn)
    · exact (hDi x hx.1).contDiffAt_map_inverse.comp_contDiffWithinAt x hG'.contDiffWithinAt
    · change 0 < (G x).2 0
      simpa [hGd, axisMap, spacePoint, crossVector_apply] using (h x.1 hx.1).pos
  refine ⟨J, ⟨hO, (hG.fst.contMDiff.prodMk hG.snd.contMDiff).contMDiffOn, hJs, fun x hx a => ?_⟩,
    fun z hz y => ?_⟩
  · rw [hGd, mfderiv_axisMap hγ hE, mfderiv_axisMap hγ hE, ← hGd, hDJ hx.1]
  -- the structure at a point of the axis
  have A := h z hz
  set p₀ := spacePoint (γ z.re, 0) with hp₀
  have hJ {a a' : ℂ × ℂ} (ha : σ • leftMul N.isFrame N.field p₀ (fderiv ℝ G (z, 0) a) =
      fderiv ℝ G (z, 0) a') : J (z, 0) a = a' := by
    refine (hDi (z, 0) hz).inverse_apply_eq.2 ?_
    have h1 : (G (z, 0)).2 = p₀ := by simp [hGd, axisMap, hp₀]
    have h2 : leftMul N.isFrame v p₀ = σ • leftMul N.isFrame N.field p₀ :=
      (N.leftMul_unit σ p₀).trans (by rw [A.dotProduct_self, Real.sqrt_one, div_one])
    rw [← ha, ← smul_apply, ← h2, ← h1]
    rfl
  have h1 : J (z, 0) (1, 0) = (-σ * I, 0) := by
    refine hJ ?_
    have h1 : fderiv ℝ G (z, 0) (1, 0) = (0, N.spaceField p₀) := by
      rw [fderiv_axisMap hγ hE, A.spaceField_apply]
      simp
    have h2 : spacePoint (0, 0) = 0 := isBoundedLinearMap_spacePoint.map_zero
    rw [h1, fderiv_axisMap hγ hE, leftMul_spaceField, A.dotProduct_self]
    simp [h2]
  have h2 : (J (z, 0) (0, y)).2 = I * y := by
    set u := leftMul N.isFrame N.field p₀ (0, crossVector (E z.re y)) with hu
    refine congrArg Prod.snd (hJ (a' := (⟨σ * u.2 0 / deriv γ z.re, σ * u.1⟩, I * y)) ?_)
    have h3 : fderiv ℝ G (z, 0) (0, y) = (0, crossVector (E z.re y)) := by
      have h3 : spacePoint (0, 0) = 0 := isBoundedLinearMap_spacePoint.map_zero
      simp [hGd, fderiv_axisMap hγ hE, h3]
    have h4 : crossPart u.2 = σ * E z.re (I * y) := A.crossMul_apply y
    have h5 : E z.re (I * y) = σ • crossPart u.2 := by
      rw [h4, real_smul, ← mul_assoc, ← ofReal_mul, hσ2, ofReal_one, one_mul]
    rw [h3, ← hu, fderiv_axisMap hγ hE]
    refine Prod.ext rfl ?_
    simp only [map_zero, smul_zero, add_zero, h5, map_smul]
    nth_rw 1 [Prod.smul_snd, ← spacePoint_add_crossVector u.2, smul_add]
    refine congrArg (· + σ • crossVector (crossPart u.2)) ?_
    rw [mul_div_cancel₀ _ A.deriv_pos.ne']
    exact (isBoundedLinearMap_spacePoint.map_smul σ _).symm.trans (congrArg spacePoint (by simp))
  have h3 : (fderiv ℝ J (z, 0) (0, y) (1, 0)).2 =
      I * (2 * c z.re * y.im - m z.re * conj y) := by
    have hl : HasDerivAt (fun s : ℝ => s • y) y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
    have h3 := (((hJs.differentiableOn (by simp)).differentiableAt (hO.mem_nhds
      (show (z, (0 : ℂ)) ∈ _ from ⟨hz, by simpa⟩))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const 0 z).prodMk hl) (by simp)).clm_apply
          (hasDerivAt_const 0 ((1 : ℂ), (0 : ℂ)))
    have h4 := ((E z.re).hasFDerivAt.comp_hasDerivAt 0 h3.snd).add
      ((reCLM.hasFDerivAt.comp_hasDerivAt 0 h3.fst).smul
        ((deriv E z.re).hasFDerivAt.comp_hasDerivAt 0 hl))
    refine A.injective (Eq.trans ?_ ((h4.congr_of_eventuallyEq (.of_forall fun s => ?_)).unique
      (A.hasDerivAt hN hσ2 hγ hE y)))
    · simp [h1]
    · have h5 : ((0 : ℝ), (fderiv ℝ G (z, s • y) (1, 0)).2) = fderiv ℝ G (z, s • y) (1, 0) :=
        Prod.ext ((congrArg Prod.fst (fderiv_axisMap hγ hE _ _)).trans one_im).symm rfl
      refine (congrArg (fun w => crossPart (leftMul N.isFrame v (G (z, s • y)).2 w).2) h5).trans ?_
      rw [← hDJ hz, fderiv_axisMap hγ hE, map_add, crossPart_spacePoint, crossPart_crossVector,
        zero_add]
      rfl
  refine ⟨?_, ?_, (h3.trans ?_)⟩
  · change (J (z, 0) (0, y)).2 - (J (z, 0) (1, 0)).1.re • y = I * y
    rw [h1, h2]
    simp
  · change -(J (z, 0) (1, 0)).1.im • y = σ * y
    rw [h1]
    simp
  · refine Complex.ext ?_ ?_ <;> simp
    ring

end ExactField

end SeibergWitten.HeegaardPlug
