/-
Tests for the calculus in a frame of vector fields.
-/
import Canon.Manifold.FrameCalculus
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Mathlib.Tactic

/-!
# Tests for the calculus in a frame

The structure functions are the coefficients of the brackets of the frame fields, the Levi-Civita
coefficients are the only torsion-free and metric ones, the divergence is the trace of the
covariant derivative; all of them are computed for a constant frame, for the frame
`∂/∂x, exp x ∂/∂y` of the plane, which is orthonormal for a metric of constant curvature `-1`, and
for the frame of left-invariant fields of the three-sphere, the group of unit quaternions.
On every manifold the structure functions of a smooth frame are smooth, and they satisfy the
Jacobi identity.
On every manifold without boundary the structure functions of a smooth frame are the coefficients
of the commutators of the derivatives along the frame fields:
`e i (e j f) - e j (e i f) = ∑ k, c i j k • e k f` for every smooth function `f`.
The structure functions `c'` of a second smooth frame `e' i = ∑ k, A i k • e k` are given by
those of the first and the derivatives of the matrix `A`:
`∑ m, c' i j m * A m n = ∑ k l, A i k * A j l * c k l n + e' i (A j n) - e' j (A i n)`.
On every Hausdorff, σ-compact manifold without boundary the sums `∑ j, c j i j` of structure
functions are the divergences of the frame fields for the volume of the frame, in the sense of
the divergence theorem: minus the derivative along a frame field minus its divergence is the
formal adjoint of the derivative.  The divergences of the fields of a second smooth frame are
given, in terms of the first, by the formula for the divergence of a vector field with respect
to a volume with a density; when the two frames are orthonormal for the same metric, this is the
divergence of a combination `∑ j, a j • e j`, namely `∑ j, (e j (a j) + a j * div (e j))`.
-/

namespace Manifold

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- The structure functions are the coefficients of the bracket of two frame fields in the
frame. -/
theorem sum_structureFunction_smul [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (i j : ι) (x : M) :
    ∑ k, structureFunction he i j k x • e k x = VectorField.mlieBracket I (e i) (e j) x :=
  (he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j)) (mem_univ x)).symm

/-- The coefficients of the bracket are determined by the bracket: if `[e i, e j]` is a given
combination of the frame at `x`, its coefficients are the structure functions. -/
theorem structureFunction_eq_of_bracket_eq [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (i j : ι) (x : M)
    (a : ι → ℝ) (h : VectorField.mlieBracket I (e i) (e j) x = ∑ k, a k • e k x) (k : ι) :
    structureFunction he i j k x = a k := by
  unfold structureFunction
  rw [h, he.coeff_sum_smul (mem_univ x)]

/-- The structure functions are antisymmetric in the first two indices. -/
theorem structureFunction_antisymm (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    structureFunction he i j k x = -structureFunction he j i k x := by
  unfold structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

/-- The bracket of a frame field with itself vanishes. -/
theorem structureFunction_self (he : IsLocalFrameOn I E ∞ e univ) (i k : ι) (x : M) :
    structureFunction he i i k x = 0 := by
  have := structureFunction_antisymm he i i k x
  linarith

/-- The Levi-Civita coefficients are torsion-free: `∇_{e i} e j - ∇_{e j} e i = [e i, e j]`. -/
theorem frameLeviCivitaCoeff_sub_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    frameLeviCivitaCoeff he i j k x - frameLeviCivitaCoeff he j i k x =
      structureFunction he i j k x := by
  unfold frameLeviCivitaCoeff
  rw [structureFunction_antisymm he j i k x, structureFunction_antisymm he i k j x,
    structureFunction_antisymm he k j i x]
  ring

/-- The Levi-Civita coefficients are metric: `g (∇_{e i} e j, e k) + g (e j, ∇_{e i} e k) = 0`
for the metric `g` in which the frame is orthonormal. -/
theorem frameLeviCivitaCoeff_add_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    frameLeviCivitaCoeff he i j k x + frameLeviCivitaCoeff he i k j x = 0 := by
  unfold frameLeviCivitaCoeff
  rw [structureFunction_antisymm he i k j x, structureFunction_antisymm he k j i x,
    structureFunction_antisymm he j i k x]
  ring

/-- The Levi-Civita coefficients are the only coefficients that are torsion-free and metric. -/
theorem eq_frameLeviCivitaCoeff_of_torsionFree_of_metric (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (Γ : ι → ι → ι → ℝ) (h₁ : ∀ i j k, Γ i j k - Γ j i k = structureFunction he i j k x)
    (h₂ : ∀ i j k, Γ i j k + Γ i k j = 0) (i j k : ι) :
    Γ i j k = frameLeviCivitaCoeff he i j k x := by
  unfold frameLeviCivitaCoeff
  have a := h₁ i j k
  have b := h₁ j k i
  have c := h₁ k i j
  have d := h₂ i j k
  have f := h₂ j k i
  have g := h₂ k i j
  linarith

/-- The divergence of a frame field is the trace of its covariant derivative. -/
theorem frameDivergence_eq_sum_frameLeviCivitaCoeff [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) (x : M) : frameDivergence he i x = ∑ j, frameLeviCivitaCoeff he j i j x := by
  unfold frameDivergence frameLeviCivitaCoeff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [structureFunction_self he j i x, structureFunction_antisymm he i j j x]
  ring

end General

section Examples

/-- The coordinate frame of `Fin 3 → ℝ` has vanishing structure functions. -/
theorem structureFunction_stdFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_stdFrame i j k x = 0 :=
  structureFunction_eq_of_bracket_eq isLocalFrameOn_stdFrame i j x (fun _ => 0)
    (by simp [mlieBracket_stdFrame]) k

/-- The coordinate fields are divergence free. -/
theorem frameDivergence_stdFrame (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_stdFrame i x = 0 := by
  simp [frameDivergence, structureFunction_stdFrame]

/-- The coordinate fields are parallel for the flat metric. -/
theorem frameLeviCivitaCoeff_stdFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    frameLeviCivitaCoeff isLocalFrameOn_stdFrame i j k x = 0 := by
  simp [frameLeviCivitaCoeff, structureFunction_stdFrame]

/-- The structure functions of the frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`: the only
nonzero bracket is `[e 0, e 1] = e 1`. -/
theorem structureFunction_expFrame (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_expFrame i j k x =
      if k = 1 then (if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0) else 0 := by
  have h01 : ∀ k, structureFunction isLocalFrameOn_expFrame 0 1 k x = if k = 1 then 1 else 0 :=
    structureFunction_eq_of_bracket_eq isLocalFrameOn_expFrame 0 1 x (fun k => if k = 1 then 1 else 0)
      (by simp [mlieBracket_expFrame_zero_one])
  have h02 : ∀ k, structureFunction isLocalFrameOn_expFrame 0 2 k x = 0 :=
    structureFunction_eq_of_bracket_eq isLocalFrameOn_expFrame 0 2 x (fun _ => 0)
      (by simp [mlieBracket_expFrame_zero_two])
  have h12 : ∀ k, structureFunction isLocalFrameOn_expFrame 1 2 k x = 0 :=
    structureFunction_eq_of_bracket_eq isLocalFrameOn_expFrame 1 2 x (fun _ => 0)
      (by simp [mlieBracket_expFrame_one_two])
  fin_cases i <;> fin_cases j
  · simp [structureFunction_self]
  · simpa using h01 k
  · simpa using h02 k
  · rw [structureFunction_antisymm]
    by_cases hk : k = 1 <;> simp [h01, hk]
  · simp [structureFunction_self]
  · simpa using h12 k
  · rw [structureFunction_antisymm]
    simp [h02 k]
  · rw [structureFunction_antisymm]
    simp [h12 k]
  · simp [structureFunction_self]

/-- A value: the coefficient of `e 1` in `[e 0, e 1]` is `1`. -/
theorem structureFunction_expFrame_zero_one_one (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_expFrame 0 1 1 x = 1 := by
  simp [structureFunction_expFrame]

/-- The divergence of `∂/∂(x 0)` for the volume `exp (-x 0) dx` of the frame is `-1`. -/
theorem frameDivergence_expFrame_zero (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_expFrame 0 x = -1 := by
  simp [frameDivergence, structureFunction_expFrame]

/-- The other two fields of the frame are divergence free. -/
theorem frameDivergence_expFrame_succ (i : Fin 2) (x : Fin 3 → ℝ) :
    frameDivergence isLocalFrameOn_expFrame i.succ x = 0 := by
  fin_cases i <;> simp [frameDivergence, structureFunction_expFrame]

/-- A value: `∇_{e 1} e 1 = e 0` for the metric of the frame, as in the hyperbolic plane. -/
theorem frameLeviCivitaCoeff_expFrame_one_one_zero (x : Fin 3 → ℝ) :
    frameLeviCivitaCoeff isLocalFrameOn_expFrame 1 1 0 x = 1 := by
  simp [frameLeviCivitaCoeff, structureFunction_expFrame]

/-- A value: `∇_{e 1} e 0 = -e 1` for the metric of the frame. -/
theorem frameLeviCivitaCoeff_expFrame_one_zero_one (x : Fin 3 → ℝ) :
    frameLeviCivitaCoeff isLocalFrameOn_expFrame 1 0 1 x = -1 := by
  simp [frameLeviCivitaCoeff, structureFunction_expFrame]
  norm_num

/-- The frame is parallel along `e 0` and along `e 2`. -/
theorem frameLeviCivitaCoeff_expFrame_of_ne_one (i j k : Fin 3) (hi : i ≠ 1) (x : Fin 3 → ℝ) :
    frameLeviCivitaCoeff isLocalFrameOn_expFrame i j k x = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [frameLeviCivitaCoeff, structureFunction_expFrame]

end Examples

section FrameDeriv

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (i : ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The derivative of a constant function along a frame field vanishes. -/
theorem frameDeriv_const (c : V) (x : M) : frameDeriv e i (fun _ => c) x = 0 := by
  simp [frameDeriv]
  rfl

/-- The derivative along a frame field is additive. -/
theorem frameDeriv_add {f g : M → V} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g x) :
    frameDeriv e i (fun y => f y + g y) x = frameDeriv e i f x + frameDeriv e i g x := by
  have h := (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv
  simp only [frameDeriv]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x)) h

/-- The derivative along a frame field commutes with continuous linear maps. -/
theorem frameDeriv_clm_comp (L : V →L[ℝ] W) {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    frameDeriv e i (fun y => L (f y)) x = L (frameDeriv e i f x) := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.mpr L.hasFDerivAt).comp x hf.hasMFDerivAt).mfderiv
  simp only [frameDeriv]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] W => L (e i x)) h

/-- The Leibniz rule for products in a normed algebra, such as the quaternions. -/
theorem frameDeriv_mul {p q : M → A} {x : M} (hp : MDifferentiableAt I 𝓘(ℝ, A) p x)
    (hq : MDifferentiableAt I 𝓘(ℝ, A) q x) :
    frameDeriv e i (fun y => p y * q y) x =
      p x * frameDeriv e i q x + frameDeriv e i p x * q x := by
  have h := (hp.hasMFDerivAt.mul' hq.hasMFDerivAt).mfderiv
  simp only [frameDeriv]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] A => L (e i x)) h

/-- The Leibniz rule for a continuous bilinear map applied to two functions. -/
theorem frameDeriv_bilin {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : V →L[ℝ] W →L[ℝ] Z) {f : M → V} {g : M → W} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (hg : MDifferentiableAt I 𝓘(ℝ, W) g x) :
    frameDeriv e i (fun y => B (f y) (g y)) x =
      B (f x) (frameDeriv e i g x) + B (frameDeriv e i f x) (g x) := by
  have hfg : HasMFDerivAt I 𝓘(ℝ, V × W) (fun y => (f y, g y)) x
      ((mfderiv I 𝓘(ℝ, V) f x).prod (mfderiv I 𝓘(ℝ, W) g x)) :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have hB := B.isBoundedBilinearMap.hasFDerivAt (f x, g x)
  have h := ((hasMFDerivAt_iff_hasFDerivAt.mpr hB).comp x hfg).mfderiv
  simp only [frameDeriv]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] Z => L (e i x)) h

/-- The Leibniz rule for a real function times a vector valued function. -/
theorem frameDeriv_smul {f : M → ℝ} {g : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ, V) g x) :
    frameDeriv e i (fun y => f y • g y) x =
      f x • frameDeriv e i g x + frameDeriv e i f x • g x :=
  frameDeriv_bilin e i (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

end Rules

/-- On `Fin 3 → ℝ` the derivative along a field of `Manifold.expFrame` is the multiple of the
partial derivative. -/
theorem frameDeriv_expFrame (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    frameDeriv expFrame i f x =
      (if i = 1 then Real.exp (x 0) else 1) * fderiv ℝ f x (Pi.single i 1) := by
  rw [frameDeriv, mfderiv_eq_fderiv, expFrame, diagFrame_apply]
  exact map_smul _ _ _

/-- The bracket of two fields differentiates functions as the commutator, first field first:
for the coordinate function `y 1`, `e 0 (e 1 f) - e 1 (e 0 f)` is the combination of the
derivatives `e k f` with the structure functions of `e 0, e 1` as coefficients. -/
theorem frameDeriv_comm_expFrame (x : Fin 3 → ℝ) :
    frameDeriv expFrame 0 (frameDeriv expFrame 1 fun y => y 1) x -
        frameDeriv expFrame 1 (frameDeriv expFrame 0 fun y => y 1) x =
      ∑ k, structureFunction isLocalFrameOn_expFrame 0 1 k x *
        frameDeriv expFrame k (fun y => y 1) x := by
  have hc : ∀ (j k : Fin 3) (y : Fin 3 → ℝ),
      fderiv ℝ (fun z : Fin 3 → ℝ => z j) y (Pi.single k 1) = if j = k then 1 else 0 := by
    intro j k y
    rw [(hasFDerivAt_apply j y).fderiv]
    simp [Pi.single_apply]
  have h1 : (frameDeriv expFrame 1 fun y : Fin 3 → ℝ => y 1) = fun y => Real.exp (y 0) := by
    funext y
    rw [frameDeriv_expFrame, hc]
    simp
  have h0 : (frameDeriv expFrame 0 fun y : Fin 3 → ℝ => y 1) = fun _ => 0 := by
    funext y
    rw [frameDeriv_expFrame, hc]
    simp
  have he : fderiv ℝ (fun y : Fin 3 → ℝ => Real.exp (y 0)) x (Pi.single 0 1) = Real.exp (x 0) := by
    rw [((hasFDerivAt_apply 0 x).exp).fderiv]
    simp
  rw [h1, h0, frameDeriv_const, frameDeriv_expFrame, he]
  simp [structureFunction_expFrame, frameDeriv_expFrame, hc]

end FrameDeriv

section Commutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The structure functions are the coefficients of the commutators.**  For every smooth frame
on a manifold without boundary and every smooth function `f`, with values in any normed space,
`e i (e j f) - e j (e i f) = ∑ k, c i j k • e k f`.  So the bracket of Mathlib differentiates
functions as the commutator, the first field first, and `Manifold.structureFunction he i j k` is
the coefficient of `e k` in the bracket of `e i` and `e j`, with the upper index of the usual
notation in the last place. -/
theorem frameDeriv_frameDeriv_sub_eq_sum_structureFunction (he : IsLocalFrameOn I E ∞ e univ)
    (i j : ι) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (x : M) :
    frameDeriv e i (frameDeriv e j f) x - frameDeriv e j (frameDeriv e i f) x =
      ∑ k, structureFunction he i j k x • frameDeriv e k f x :=
  frameDeriv_frameDeriv_sub he i j hf x

omit [BoundarylessManifold I M] in
/-- **The structure functions in another frame.**  Let `e` and `e'` be two smooth frames, with
`e' i = ∑ k, A i k • e k` for the functions `A i k = he.coeff k (e' i)`.  The structure functions
`c'` of `e'` are given by the structure functions `c` of `e` and the derivatives of `A`:
`∑ m, c' i j m * A m n = ∑ k l, A i k * A j l * c k l n + e' i (A j n) - e' j (A i n)`, the
expansion of the bracket `[∑ k, A i k • e k, ∑ l, A j l • e l]`.  For a constant matrix `A` the
structure functions change as a tensor; in general they do not. -/
theorem sum_structureFunction_mul_coeff_of_frames {e' : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (i j n : ι) (x : M) :
    ∑ m, structureFunction he' i j m x * he.coeff n x (e' m x) =
      ∑ k, ∑ l, he.coeff k x (e' i x) * he.coeff l x (e' j x) * structureFunction he k l n x
        + frameDeriv e' i (fun y => he.coeff n y (e' j y)) x
        - frameDeriv e' j (fun y => he.coeff n y (e' i y)) x :=
  sum_structureFunction_mul_frameMatrix he he' i j n x

end Commutator

section Sphere

/-- **The three-sphere.**  The fields `e 0, e 1, e 2` with the values `p i, p j, p k` at the unit
quaternion `p` are orthonormal for the round metric, and `[e 0, e 1] = 2 e 2`, `[e 1, e 2] = 2 e 0`,
`[e 2, e 0] = 2 e 1`: the structure functions are constant and not zero. -/
theorem structureFunction_quatFrame_add_one (i k : Fin 3) (p : RoundThree) :
    structureFunction isLocalFrameOn_quatFrame i (i + 1) k p = if k = i + 2 then 2 else 0 := by
  rw [structureFunction_quatFrame]
  fin_cases i <;> fin_cases k <;> simp [epsVec]

/-- For the round metric of the three-sphere `∇_{e i} e (i + 1) = e (i + 2)`: the covariant
derivative is half the bracket, as on every group with a metric invariant on both sides. -/
theorem frameLeviCivitaCoeff_quatFrame_add_one (i k : Fin 3) (p : RoundThree) :
    frameLeviCivitaCoeff isLocalFrameOn_quatFrame i (i + 1) k p = if k = i + 2 then 1 else 0 := by
  rw [frameLeviCivitaCoeff_quatFrame]
  fin_cases i <;> fin_cases k <;> simp [epsVec]

end Sphere

section Jacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The structure functions of a smooth frame are smooth. -/
theorem contMDiff_structureFunction_of_isLocalFrameOn (he : IsLocalFrameOn I E ∞ e univ)
    (i j k : ι) : ContMDiff I 𝓘(ℝ) ∞ (structureFunction he i j k) := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := ‹IsManifold I ∞ M›
  exact contMDiff_frame_coeff_apply he (ContDiff.mlieBracket_vectorField (I := I) (m := ⊤)
    (n := ⊤) (U := e i) (V := e j) (contMDiffOn_univ.1 (he.contMDiffOn i))
    (contMDiffOn_univ.1 (he.contMDiffOn j)) (by simp)) k

/-- **The Jacobi identity.**  For every smooth frame the functions
`e i (c j k n) + ∑ m, c j k m * c i m n`, which are the coefficients of the fields
`[e i, [e j, e k]]`, have sum zero over the cyclic permutations of `i, j, k`.  When the structure
functions are constant, they are the structure constants of a Lie algebra. -/
theorem jacobi_structureFunction (he : IsLocalFrameOn I E ∞ e univ) (i j k n : ι) (x : M) :
    (frameDeriv e i (structureFunction he j k n) x +
        ∑ m, structureFunction he j k m x * structureFunction he i m n x) +
      (frameDeriv e j (structureFunction he k i n) x +
        ∑ m, structureFunction he k i m x * structureFunction he j m n x) +
      (frameDeriv e k (structureFunction he i j n) x +
        ∑ m, structureFunction he i j m x * structureFunction he k m n x) = 0 := by
  classical
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have : IsManifold I (minSmoothness ℝ 3) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have hE : ∀ l, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, e l y⟩ : TangentBundle I M)) x :=
    fun l => (he.contMDiffOn l).contMDiffAt Filter.univ_mem
  have key : ∀ a b c : ι, he.coeff n x
      (VectorField.mlieBracket I (e a) (VectorField.mlieBracket I (e b) (e c)) x) =
      frameDeriv e a (structureFunction he b c n) x +
        ∑ m, structureFunction he b c m x * structureFunction he a m n x := by
    intro a b c
    have hb : VectorField.mlieBracket I (e b) (e c) =
        fun y => ∑ m, structureFunction he b c m y • e m y :=
      funext fun y => (sum_structureFunction_smul he b c y).symm
    rw [hb, mlieBracket_sum_fun_smul_right Finset.univ (e a)
      (g := fun m y => structureFunction he b c m y)
      (fun m => (contMDiff_structureFunction_of_isLocalFrameOn he b c m x).mdifferentiableAt
        (by simp))
      (fun m => (hE m).mdifferentiableAt (by simp)), map_sum]
    simp only [map_add, map_smul, he.coeff_self (mem_univ x), smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hd : frameDeriv e j (structureFunction he i k n) x =
      -frameDeriv e j (structureFunction he k i n) x := by
    rw [show structureFunction he i k n = -structureFunction he k i n from
      funext (structureFunction_antisymm he i k n), frameDeriv, mfderiv_neg]
    rfl
  have h := congrArg (he.coeff n x) (VectorField.leibniz_identity_mlieBracket_apply (I := I)
    ((hE i).of_le h2) ((hE j).of_le h2) ((hE k).of_le h2))
  rw [VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket I (e i) (e j)), map_add,
    map_neg, key, key, key, hd] at h
  simp only [structureFunction_antisymm he i k, neg_mul, Finset.sum_neg_distrib] at h
  linarith

end Jacobi

section Divergence

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The trace of the structure functions is a divergence.**  On every Hausdorff, σ-compact
manifold without boundary and for every smooth frame, the sum over `j` of the structure functions
`c j i j` is the divergence of the frame field `e i` for the Riemannian volume of the metric
which makes the frame orthonormal: the integral of `e i w + (∑ j, c j i j) * w` vanishes for
every continuously differentiable real function `w` with compact support.  The integral sees
the order of the indices and the sign of the structure functions. -/
theorem integral_frameDeriv_add_sum_structureFunction_mul (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) 1 w) (hc : HasCompactSupport w) :
    ∫ x, (frameDeriv e i w x + (∑ j, structureFunction he j i j x) * w x) ∂frameVolume e = 0 :=
  integral_frameDeriv_add_frameDivergence_smul he i hw hc

/-- **Integration by parts.**  On every Hausdorff, σ-compact manifold without boundary and for
every smooth frame, the formal adjoint of the derivative along the frame field `e i`, for the
volume of the frame, is `-(e i + div (e i))` with the divergence `Manifold.frameDivergence`: for
a smooth function `w` with compact support and a continuously differentiable function `v`, the
integral of `w * e i v` is minus the integral of `(e i w + div (e i) * w) * v`. -/
theorem integral_mul_frameDeriv_eq_neg_integral_frameDivergence (he : IsLocalFrameOn I E ∞ e univ)
    (i : ι) {w v : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hc : HasCompactSupport w)
    (hv : ContMDiff I 𝓘(ℝ) 1 v) :
    ∫ x, w x * frameDeriv e i v x ∂frameVolume e =
      -∫ x, (frameDeriv e i w x + frameDivergence he i x * w x) * v x ∂frameVolume e :=
  (isWeakFrameDeriv_frameDeriv he i hv w hw hc).2.2

/-- **The divergence in another frame.**  Let `e` and `e'` be two smooth frames on a Hausdorff,
σ-compact manifold without boundary, with `e' i = ∑ j, A i j • e j` for the functions
`A i j = he.coeff j (e' i)`, and let `ρ = 1 / |det A|` be the density of the volume of `e'` with
respect to the volume of `e`.  Then the divergences of the two frames are related by
`ρ * div' (e' i) = ∑ j, (e j (ρ * A i j) + div (e j) * (ρ * A i j))`: this is the divergence of
the vector field `e' i` with respect to the volume of density `ρ`, computed in the frame `e`.
So `Manifold.frameDivergence` is the divergence for the volume of the frame, whatever the
frame. -/
theorem frameDivergence_of_frames [DecidableEq ι] {e' : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {ρ : M → ℝ}
    (hρ : ∀ x, ρ x = |(Matrix.of fun i j => he.coeff j x (e' i x)).det|⁻¹) (i : ι) (x : M) :
    ρ x * frameDivergence he' i x =
      ∑ j, (frameDeriv e j (fun y => ρ y * he.coeff j y (e' i y)) x +
        frameDivergence he j x * (ρ x * he.coeff j x (e' i x))) := by
  obtain rfl : ρ = frameRatio he e' := funext hρ
  exact frameRatio_mul_frameDivergence he he' i x

/-- The divergence of a frame field only depends on the field and on the metric: if the smooth
frames `e` and `e'` are orthonormal for the same metric, so that the matrix of `e'` in `e` has
determinant `1` or `-1` at every point, then the divergence of `e' i = ∑ j, a j • e j` for `e'`
is the divergence of this vector field computed in `e`, that is
`∑ j, (e j (a j) + div (e j) * a j)`. -/
theorem frameDivergence_of_frames_of_abs_det_eq_one [DecidableEq ι]
    {e' : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hdet : ∀ x, |(Matrix.of fun i j => he.coeff j x (e' i x)).det| = 1) (i : ι) (x : M) :
    frameDivergence he' i x =
      ∑ j, (frameDeriv e j (fun y => he.coeff j y (e' i y)) x +
        frameDivergence he j x * he.coeff j x (e' i x)) := by
  have h := frameDivergence_of_frames he he' (ρ := fun _ => 1)
    (fun x => by rw [hdet x, inv_one]) i x
  simpa only [one_mul] using h

end Divergence

end Manifold
