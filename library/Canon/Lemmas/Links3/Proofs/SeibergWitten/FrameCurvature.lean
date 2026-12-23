/-
The curvature of quaternion valued connections in a frame of a three-manifold.
-/
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.SeibergWitten.Compactness.DiracSquare

/-!
# The curvature of quaternion valued connections in a frame

On a manifold with a frame a connection with values in an algebra is given by its values on the
fields of the frame.  `SeibergWitten.leftCurvature` and `SeibergWitten.rightCurvature` compute from
such values the curvature of a quaternion valued connection on a three-manifold, for quaternions
acting on the left and on the right; the first is given twice the values of the connection.  Both
are the curvature of the connection, which takes its values in the quaternions for the action on
the left, and in the opposite algebra for the action on the right.

## Main statements

* `Published3.Links.FrameCurvature.leftCurvature_eq_curvature`
* `Published3.Links.FrameCurvature.rightCurvature_eq_curvature`
* `Published3.Links.FrameCurvature.existsUnique_connection`: smooth values on the frame are those of
  one connection.
-/

open Set Quaternion Manifold MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FrameCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

section General

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A connection is determined by its values on a frame. -/
theorem apply_eq_sum (he : IsLocalFrameOn I E ∞ e univ) (Ω : AlgebraValuedConnection I M A) (x : M)
    (v : TangentSpace I x) : Ω x ![v] = ∑ k, he.coeff k x v • Ω x ![e k x] := by
  let L : E →L[ℝ] A := (ContinuousAlternatingMap.ofSubsingleton ℝ E A (0 : Fin 1)).symm
    (show E [⋀^Fin 1]→L[ℝ] A from Ω x)
  have hL : ∀ w : TangentSpace I x, Ω x ![w] = L w := fun w =>
    congrArg (Ω x) (funext fun i => by fin_cases i; rfl)
  have h : L v = L (∑ k, he.coeff k x v • (show E from e k x)) :=
    congrArg L (he.coeff_sum_eq (fun _ => v) (mem_univ x))
  simp only [hL, h, map_sum]
  exact Finset.sum_congr rfl fun k _ => L.map_smul _ (show E from e k x)

/-- Smooth values on the fields of a frame are the values of exactly one connection. -/
theorem existsUnique_connection (he : IsLocalFrameOn I E ∞ e univ) {a : ι → M → A}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, A) ∞ (a i)) :
    ∃! Ω : AlgebraValuedConnection I M A, ∀ i x, Ω x ![e i x] = a i x := by
  let Ω₀ : AlgebraValuedConnection I M A := ⟨ofFrame he a,
    (contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).2 (isSmoothForm_ofFrame he ha)⟩
  have h₀ : ∀ i x, Ω₀ x ![e i x] = a i x := fun i x => ofFrame_apply_frame he a i x
  refine ⟨Ω₀, h₀, fun Ω hΩ => ?_⟩
  have h : Ω.toFun = Ω₀.toFun := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv]
    refine (apply_eq_sum he Ω x (v 0)).trans (Eq.trans ?_ (apply_eq_sum he Ω₀ x (v 0)).symm)
    simp only [hΩ, h₀]
  cases Ω
  congr

/-- The curvature of a connection on two fields of a frame. -/
theorem curvature_apply_frame (he : IsLocalFrameOn I E ∞ e univ) (Ω : AlgebraValuedConnection I M A)
    (i j : ι) (x : M) :
    Ω.curvature x ![e i x, e j x] =
      frameDeriv e i (fun y => Ω y ![e j y]) x - frameDeriv e j (fun y => Ω y ![e i y]) x -
          ∑ k, structureFunction he i j k x • Ω x ![e k x] +
        (Ω x ![e i x] * Ω x ![e j x] - Ω x ![e j x] * Ω x ![e i x]) := by
  have hs : IsSmoothForm I Ω.toFun :=
    (contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).1 Ω.smooth'
  have h := extDeriv_apply_vectorFields hs (fun k => contMDiffOn_univ.1 (he.contMDiffOn k)) i j x
  rw [Ω.curvature_apply_fderivWithin x]
  refine congrArg (· + _) (((extDeriv_apply_eq_fderivWithin hs x _ _).symm.trans h).trans
    (congrArg _ (apply_eq_sum he Ω x _)))

end General

variable {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Action on the left.**  The numbers of `SeibergWitten.leftCurvature` for `S` are the curvature
of the quaternion valued connection with the values `(1/2) S i` on the fields `e i` of the frame. -/
theorem leftCurvature_eq_curvature (he : IsLocalFrameOn I E ∞ e univ) {S : Fin 3 → M → ℍ[ℝ]}
    (Ω : AlgebraValuedConnection I M ℍ[ℝ]) (hΩ : ∀ i x, Ω x ![e i x] = (1 / 2 : ℝ) • S i x)
    (k : Fin 3) (x : M) :
    SeibergWitten.leftCurvature (fun i j m => structureFunction he i j m x) (fun i => S i x)
      (fun i j => frameDeriv e i (S j) x) k = Ω.curvature x ![e (k + 1) x, e (k + 2) x] := by
  have hS : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => Ω y ![e i y] := fun i =>
    ((contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).1 Ω.smooth').contMDiff_apply_vectorField
      (contMDiffOn_univ.1 (he.contMDiffOn i))
  have h2 : ∀ i y, S i y = ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]) (Ω y ![e i y]) := fun i y => by
    rw [hΩ]
    simp
  have hd : ∀ i j, frameDeriv e i (S j) x = (2 : ℝ) • frameDeriv e i (fun y => Ω y ![e j y]) x :=
    fun i j => (congrArg (frameDeriv e i · x) (funext (h2 j))).trans
      (frameDeriv_clm_apply e i _ ((hS j x).mdifferentiableAt (by simp)))
  rw [curvature_apply_frame he]
  simp only [SeibergWitten.leftCurvature, hd, h2]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_mul_assoc, mul_smul_comm,
    Fin.sum_univ_three]
  module

/-- **Action on the right.**  The numbers of `SeibergWitten.rightCurvature` for `P` are the
curvature of the connection with values in the opposite algebra that has the values `P i` on the
fields `e i` of the frame. -/
theorem rightCurvature_eq_curvature (he : IsLocalFrameOn I E ∞ e univ) {P : Fin 3 → M → ℍ[ℝ]}
    (Ω : AlgebraValuedConnection I M ℍ[ℝ]ᵐᵒᵖ) (hΩ : ∀ i x, Ω x ![e i x] = op (P i x))
    (k : Fin 3) (x : M) :
    op (SeibergWitten.rightCurvature (fun i j m => structureFunction he i j m x) (fun i => P i x)
      (fun i j => frameDeriv e i (P j) x) k) = Ω.curvature x ![e (k + 1) x, e (k + 2) x] := by
  have hP : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]ᵐᵒᵖ) ∞ fun y => Ω y ![e i y] := fun i =>
    ((contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).1 Ω.smooth').contMDiff_apply_vectorField
      (contMDiffOn_univ.1 (he.contMDiffOn i))
  let L : ℍ[ℝ]ᵐᵒᵖ →L[ℝ] ℍ[ℝ] := (opContinuousLinearEquiv ℝ (M := ℍ[ℝ])).symm
  have h2 : ∀ i y, P i y = L (Ω y ![e i y]) := fun i y => by
    rw [hΩ]
    rfl
  have hd : ∀ i j, frameDeriv e i (P j) x = unop (frameDeriv e i (fun y => Ω y ![e j y]) x) :=
    fun i j => (congrArg (frameDeriv e i · x) (funext (h2 j))).trans
      (frameDeriv_clm_apply e i L ((hP j x).mdifferentiableAt (by simp)))
  rw [curvature_apply_frame he]
  simp only [SeibergWitten.rightCurvature, hd, hΩ, op_add, op_sub, op_mul, op_unop, Finset.op_sum,
    op_smul]

end Published3.Links.FrameCurvature
