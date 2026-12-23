/-
Two-forms with given components in a frame, and reducible Seiberg-Witten configurations.
-/
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.TorusFrame.Basic
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.SeibergWitten.DirectionFrame
import Canon.Lemmas.SeibergWitten.FrameForm.Core.Basic
import Canon.Manifold.SobolevJets
import Canon.SeibergWitten.Monopole
import Mathlib.Algebra.Order.Star.Real

/-!
# Two-forms with given components in a frame

* `Manifold.frameSobolevJetsMap`: the map of the Sobolev spaces `L²_1` of jets induced by a
  continuous linear map `L` of the values: it applies `L` to the function and to its weak
  derivatives.
* `Manifold.wedgeLinear`: the alternating two-form `α ∧ β` of two linear forms `α` and `β` on a
  normed space: its value on `u, w` is `α u * β w - α w * β u`.
* `Manifold.frameTwoForm`: the two-form on `M` with the components `c` in the frame `e`: with `θ`
  the coframe dual to `e`, it is the sum over `i` of `c i • θ (i + 1) ∧ θ (i + 2)`, indices modulo
  three.
* `Manifold.memFrameL2Sobolev_frameTwoForm`: if the components `c i` are of class `L²_k`, so are the
  values of the form `Manifold.frameTwoForm he c` on all pairs of frame fields.
* `SeibergWitten.norm_imQ_single`: the imaginary quaternion of a vector of the standard basis has
  norm one.
-/

open scoped Manifold ContDiff
open Set Quaternion MeasureTheory Manifold

noncomputable section

namespace Manifold

section Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']

/-- The map of the Sobolev spaces `L²_1` of jets induced by a continuous linear map `L` of the
values: it applies `L` to the function and to its weak derivatives. -/
def frameSobolevJetsMap (he : IsLocalFrameOn I E ∞ e univ) (L : V →L[ℝ] V') :
    ↥(frameSobolevJets V he) →ₗ[ℝ] ↥(frameSobolevJets V' he) :=
  LinearMap.codRestrict (frameSobolevJets V' he)
    ((ContinuousLinearMap.compLpₗ 2 (frameVolume e)
      (L.prodMap (ContinuousLinearMap.pi fun i => L ∘L ContinuousLinearMap.proj i))).comp
        (frameSobolevJets V he).subtype)
    (fun J i => by
      have h := ContinuousLinearMap.coeFn_compLp
        (L.prodMap (ContinuousLinearMap.pi fun i : ι => L ∘L ContinuousLinearMap.proj i)) J.1
      refine ((J.2 i).clm_comp L).congr ?_ ?_
      · filter_upwards [h] with x hx
        exact (congrArg Prod.fst hx).symm
      · filter_upwards [h] with x hx
        exact (congrFun (congrArg Prod.snd hx) i).symm)

end Sobolev

section FrameForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The alternating two-form `α ∧ β` of two linear forms `α` and `β` on a normed space: its
value on `u, w` is `α u * β w - α w * β u`. -/
def wedgeLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α β : E →L[ℝ] ℝ) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ ℝ (Fin 1)).flip
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) β) ∘L
      ContinuousLinearMap.mul ℝ ℝ ∘L
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm
        (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) α))

omit [FiniteDimensional ℝ E] in
/-- The value of the wedge of two linear forms on two vectors. -/
theorem wedgeLinear_apply (α β : E →L[ℝ] ℝ) (u w : E) :
    wedgeLinear α β ![u, w] = α u * β w - α w * β u := by
  unfold wedgeLinear
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one]
  simp

/-- The two-form on `M` with the components `c` in the frame `e`: with `θ` the coframe dual to
`e`, it is the sum over `i` of `c i • θ (i + 1) ∧ θ (i + 2)`, indices modulo three.  So its
value on the frame fields `e (i + 1), e (i + 2)` is the function `c i`, and `c` are the
components of its Hodge dual one-form for the metric making the frame orthonormal. -/
def frameTwoForm (he : IsLocalFrameOn I E ∞ e univ) (c : M → Fin 3 → ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin 2]→L[ℝ] ℝ from
    ∑ i : Fin 3, c x i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))

/-- The values of `Manifold.frameTwoForm he c` on all pairs of frame fields. -/
theorem frameTwoForm_apply (he : IsLocalFrameOn I E ∞ e univ) (c : M → Fin 3 → ℝ) (x : M)
    (j k : Fin 3) :
    frameTwoForm he c x ![e j x, e k x] =
      ∑ i : Fin 3, c x i * ((if j = i + 1 then 1 else 0) * (if k = i + 2 then 1 else 0)
        - (if k = i + 1 then 1 else 0) * (if j = i + 2 then 1 else 0)) := by
  have hc : ∀ i l, he.coeff i x (e l x) = if l = i then 1 else 0 :=
    fun i l => he.coeff_self (mem_univ x) i l
  change (∑ i : Fin 3, c x i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x)))
        ![(show E from e j x), (show E from e k x)] = _
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousAlternatingMap.smul_apply, wedgeLinear_apply, smul_eq_mul]
  change c x i * (he.coeff (i + 1) x (e j x) * he.coeff (i + 2) x (e k x)
    - he.coeff (i + 1) x (e k x) * he.coeff (i + 2) x (e j x)) = _
  rw [hc, hc, hc, hc]

/-- The component `c i` of `Manifold.frameTwoForm he c` is its value on `e (i + 1), e (i + 2)`. -/
theorem frameTwoForm_apply_succ (he : IsLocalFrameOn I E ∞ e univ) (c : M → Fin 3 → ℝ) (x : M)
    (i : Fin 3) : frameTwoForm he c x ![e (i + 1) x, e (i + 2) x] = c x i := by
  rw [frameTwoForm_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

end FrameForm

section FrameFormSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- If the components `c i` are of class `L²_k`, so are the values of the form
`Manifold.frameTwoForm he c` on all pairs of frame fields. -/
theorem memFrameL2Sobolev_frameTwoForm (he : IsLocalFrameOn I E ∞ e univ) {k : ℕ}
    {c : M → Fin 3 → ℝ} (hc : ∀ i, MemFrameL2Sobolev he k fun x => c x i) (j l : Fin 3) :
    MemFrameL2Sobolev he k fun x => frameTwoForm he c x ![e j x, e l x] := by
  have key : (fun x => frameTwoForm he c x ![e j x, e l x]) = fun x =>
      ((if j = 0 + 1 then 1 else 0) * (if l = 0 + 2 then 1 else 0)
        - (if l = 0 + 1 then 1 else 0) * (if j = 0 + 2 then 1 else 0) : ℝ) • c x 0 +
      ((if j = 1 + 1 then 1 else 0) * (if l = 1 + 2 then 1 else 0)
        - (if l = 1 + 1 then 1 else 0) * (if j = 1 + 2 then 1 else 0) : ℝ) • c x 1 +
      ((if j = 2 + 1 then 1 else 0) * (if l = 2 + 2 then 1 else 0)
        - (if l = 2 + 1 then 1 else 0) * (if j = 2 + 2 then 1 else 0) : ℝ) • c x 2 := by
    funext x
    rw [frameTwoForm_apply, Fin.sum_univ_three]
    simp only [smul_eq_mul]
    ring
  rw [key]
  exact (((hc 0).const_smul _).add ((hc 1).const_smul _)).add ((hc 2).const_smul _)

end FrameFormSobolev

end Manifold

namespace SeibergWitten

section NoMonopole

/-- The imaginary quaternion of a vector of the standard basis has norm one. -/
theorem norm_imQ_single (k : Fin 3) : ‖imQ (Pi.single k 1)‖ = 1 := by
  have h : ‖imQ (Pi.single k 1)‖ * ‖imQ (Pi.single k 1)‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    fin_cases k <;> simp [imQ]
  nlinarith [norm_nonneg (imQ (Pi.single k 1))]

end NoMonopole

end SeibergWitten
