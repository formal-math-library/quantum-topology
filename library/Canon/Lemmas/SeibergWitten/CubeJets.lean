/-
Two-forms with given components in a frame, jets of differentiable functions on the flat cube and
the curvature of a gauge field there.
-/
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.CubeFrame
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Manifold.SobolevJets
import Canon.SeibergWitten.Dirac
import Mathlib.Tactic

/-!
# Two-forms in a frame and jets on the flat cube

* `SeibergWitten.exists_twoForm`: on a three-manifold with a frame `e`, every triple of functions
  is the triple of components `η (e (k+1), e (k+2))` of a two-form `η`.
* `Manifold.frameSobolevJets_snd_ae_eq_cubeFrame`: an element of the Sobolev space `L²_1` of the
  flat cube whose function is continuously differentiable carries the classical derivatives along
  the frame.
* `SeibergWitten.curvature_cubeFrame_two`: on the flat cube, for the spin-c structure of the third
  frame field, the curvature of `A₀ + i a` is the exterior derivative of `a`.
* `SeibergWitten.frameDeriv_cubeFrame_arctan`: the derivatives along the frame of the one-form
  `θ₀ dθ₁` of the flat cube, where `θ₀ = arctan (x 0)`; its exterior derivative is `dθ₀ ∧ dθ₁`.

None of these depends on the Seiberg-Witten equations.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

namespace SeibergWitten

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] in
/-- Every vector field is the Hodge star of a two-form: for a frame `e` and real functions
`b k` there is a two-form `η` with `η (e (k+1), e (k+2)) = b k`, indices modulo three. -/
theorem exists_twoForm (he : IsLocalFrameOn I E ∞ e univ) [FiniteDimensional ℝ E]
    (b : M → Fin 3 → ℝ) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ x k, η x ![e (k + 1) x, e (k + 2) x] = b x k := by
  let α : (x : M) → Fin 3 → E →L[ℝ] ℝ := fun x m =>
    LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff m x)
  let β : (x : M) → Fin 3 → E [⋀^Fin 2]→L[ℝ] ℝ := fun x m =>
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ ℝ (Fin 1)).flip
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (α x (m + 2))) ∘L
          ContinuousLinearMap.mul ℝ ℝ ∘L
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm
          (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (α x (m + 1))))
  have hβ : ∀ (x : M) (m : Fin 3) (v w : E),
      β x m ![v, w] = α x (m + 1) v * α x (m + 2) w - α x (m + 1) w * α x (m + 2) v := by
    intro x m v w
    exact (ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one _ _ _ v w).trans
      (by simp)
  have hα : ∀ (x : M) (m i : Fin 3), α x m (e i x) = if i = m then 1 else 0 := by
    intro x m i
    exact he.coeff_self (mem_univ x) m i
  have key : ∀ (x : M) (v w : E), (∑ m, b x m • β x m) ![v, w] =
      ∑ m, b x m * (α x (m + 1) v * α x (m + 2) w - α x (m + 1) w * α x (m + 2) v) := by
    intro x v w
    rw [ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply, hβ, smul_eq_mul]
  refine ⟨fun x => show E [⋀^Fin 2]→L[ℝ] ℝ from ∑ m, b x m • β x m, fun x k => ?_⟩
  refine (key x (e (k + 1) x) (e (k + 2) x)).trans ?_
  simp only [hα, Fin.sum_univ_three]
  fin_cases k <;> simp

end Frame

end SeibergWitten

namespace Manifold

/-- An element of the Sobolev space `L²_1` of the flat cube whose function is almost everywhere
a continuously differentiable function `f` carries the classical derivatives of `f` along the
frame: weak derivatives are unique. -/
theorem frameSobolevJets_snd_ae_eq_cubeFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (J : ↥(frameSobolevJets V isLocalFrameOn_cubeFrame)) {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ 1 f) (h : ∀ᵐ x ∂frameVolume cubeFrame, (J.1 x).1 = f x) :
    ∀ᵐ x ∂frameVolume cubeFrame, ∀ i, (J.1 x).2 i = frameDeriv cubeFrame i f x := by
  refine ae_all_iff.mpr fun i => ?_
  exact ((J.2 i).congr h (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_cubeFrame hf i)

end Manifold

namespace SeibergWitten

/-- The direction of the third field of the flat cube is the third basis vector. -/
theorem direction_cubeFrame_two_apply (x : Fin 3 → ℝ) :
    direction isLocalFrameOn_cubeFrame (cubeFrame 2) x = Pi.single 2 1 := by
  have hc : ∀ i : Fin 3,
      isLocalFrameOn_cubeFrame.coeff i x (cubeFrame 2 x) = if 2 = i then 1 else 0 :=
    fun i => isLocalFrameOn_cubeFrame.coeff_self (mem_univ x) i 2
  funext i
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : (2 : Fin 3) = i
  · subst h
    simp
  · have h' : i ≠ 2 := fun h' => h h'.symm
    simp [h, h']

/-- On the flat cube, for the spin-c structure of the third frame field, the curvature of the
gauge field `A₀ + i a` is the exterior derivative of `a`: the fields of the frame commute and the
base connection is flat. -/
theorem curvature_cubeFrame_two (x : Fin 3 → ℝ) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (i j : Fin 3) :
    curvature isLocalFrameOn_cubeFrame (cubeFrame 2) x a da i j = da i j - da j i := by
  have hd : direction isLocalFrameOn_cubeFrame (cubeFrame 2) = fun _ => Pi.single 2 1 :=
    funext direction_cubeFrame_two_apply
  have h0 : ∀ i, frameDeriv cubeFrame i (fun _ : Fin 3 → ℝ => (Pi.single 2 1 : Fin 3 → ℝ)) x =
      0 := by
    intro i
    rw [frameDeriv_cubeFrame]
    simp
  simp [curvature, hd, h0, structureFunction_cubeFrame]

/-- The pair of the zero spinor and the one-form `θ₀ dθ₁` of the flat cube, `θ₀ = arctan (x 0)`,
is continuously differentiable. -/
theorem contDiff_cubeFrame_arctan :
    ContDiff ℝ 1 fun x : Fin 3 → ℝ =>
      ((0 : ℍ[ℝ]), (![0, Real.arctan (x 0), 0] : Fin 3 → ℝ)) := by
  refine contDiff_const.prodMk (contDiff_pi.mpr fun j => ?_)
  fin_cases j
  · exact contDiff_const
  · exact (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0)).of_le le_top
  · exact contDiff_const

/-- The derivatives along the frame of the flat cube of the pair of the zero spinor and the
one-form `θ₀ dθ₁`, `θ₀ = arctan (x 0)`: only the derivative of the second component along the
first field does not vanish, and it is `1`. -/
theorem frameDeriv_cubeFrame_arctan (i : Fin 3) (x : Fin 3 → ℝ) :
    frameDeriv cubeFrame i (fun y : Fin 3 → ℝ =>
      ((0 : ℍ[ℝ]), (![0, Real.arctan (y 0), 0] : Fin 3 → ℝ))) x =
      (0, ![0, if i = 0 then 1 else 0, 0]) := by
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.arctan (y 0))
      ((1 / (1 + x 0 ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.arctan) (f := fun y : Fin 3 → ℝ => y 0) x
      (Real.hasDerivAt_arctan (x 0)) (hasFDerivAt_apply 0 x)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => (![0, Real.arctan (y 0), 0] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![0,
        (1 / (1 + x 0 ^ 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0,
        0]) x := by
    refine hasFDerivAt_pi.mpr fun j => ?_
    fin_cases j
    · exact hasFDerivAt_const (0 : ℝ) x
    · exact h1
    · exact hasFDerivAt_const (0 : ℝ) x
  have h3 := (hasFDerivAt_const (0 : ℍ[ℝ]) x).prodMk h2
  rw [frameDeriv_cubeFrame, h3.fderiv]
  have hx : (1 + x 0 ^ 2) ≠ 0 := by positivity
  refine Prod.ext (by simp) (funext fun j => ?_)
  fin_cases j
  · simp
  · by_cases hi : i = 0
    · subst hi
      simp
      field_simp
    · simp [hi, Ne.symm hi]
  · simp

end SeibergWitten
