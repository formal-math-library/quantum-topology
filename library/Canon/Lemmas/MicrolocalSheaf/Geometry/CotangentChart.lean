/-
Coordinates on the cotangent bundle given by a smooth chart.
-/
import Canon.MicrolocalSheaf.HamiltonianIsotopy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Coordinates on the cotangent bundle

A smooth chart `e` of `M` with values in an inner product space `E` gives coordinates `(y, η)` on
the covectors over its source: `y` is the value of the chart and `η` represents the covector
pulled back by the inverse chart.

## Main statements

* `MicrolocalSheaf.contMDiffAt_cotangentCoord`, `MicrolocalSheaf.contMDiffAt_cotangentCoordInv`:
  the coordinates and their inverse are smooth.
* `MicrolocalSheaf.exists_isChartOntoModel`: charts onto the model space cover `M`.
* `MicrolocalSheaf.inner_mfderiv_cotangentCoord`: in coordinates the Liouville form is `η · dy`.
-/

open Filter Topology Set Bundle
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A chart of `M` that is smooth together with its inverse and takes every value. -/
structure IsChartOntoModel (e : OpenPartialHomeomorph M E) : Prop where
  /-- The chart is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source
  /-- The inverse chart is smooth. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target
  /-- Every point of `E` is a value. -/
  target_eq : e.target = univ

/-- A covector as a functional on the model space. -/
def covector (q : Manifold.CotangentBundle 𝓘(ℝ, E) M) : E →L[ℝ] ℝ := q.2

/-- The differential of a chart as a map of the model space. -/
def chartDeriv (e : OpenPartialHomeomorph M E) (x : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x

/-- The differential of the inverse of a chart as a map of the model space. -/
def chartSymmDeriv (e : OpenPartialHomeomorph M E) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y

/-- The coordinates `(y, η)` of a covector over the source of a chart. -/
def cotangentCoord (e : OpenPartialHomeomorph M E) (q : Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    E × E :=
  (e q.proj, (InnerProductSpace.toDual ℝ E).symm ((covector q).comp (chartSymmDeriv e (e q.proj))))

/-- The covector with given coordinates. -/
def cotangentCoordInv (e : OpenPartialHomeomorph M E) (v : E × E) :
    Manifold.CotangentBundle 𝓘(ℝ, E) M :=
  ⟨e.symm v.1, ((InnerProductSpace.toDual ℝ E v.2 : E →L[ℝ] ℝ).comp
    (chartDeriv e (e.symm v.1)) : E →L[ℝ] ℝ)⟩

@[simp] theorem cotangentCoord_fst (e : OpenPartialHomeomorph M E)
    (q : Manifold.CotangentBundle 𝓘(ℝ, E) M) : (cotangentCoord e q).1 = e q.proj := rfl

@[simp] theorem cotangentCoordInv_proj (e : OpenPartialHomeomorph M E) (v : E × E) :
    (cotangentCoordInv e v).proj = e.symm v.1 := rfl

/-- The pairing with the second coordinate. -/
theorem inner_cotangentCoord_snd (e : OpenPartialHomeomorph M E)
    (q : Manifold.CotangentBundle 𝓘(ℝ, E) M) (b : E) :
    ⟪(cotangentCoord e q).2, b⟫ = covector q (chartSymmDeriv e (e q.proj) b) := by
  simp [cotangentCoord]

/-- The covector with given coordinates as a functional. -/
theorem covector_cotangentCoordInv (e : OpenPartialHomeomorph M E) (v : E × E) (b : E) :
    covector (cotangentCoordInv e v) b = ⟪v.2, chartDeriv e (e.symm v.1) b⟫ := rfl

/-- Scaling a covector scales the second coordinate. -/
theorem cotangentCoord_smul (e : OpenPartialHomeomorph M E) (c : ℝ)
    (q : Manifold.CotangentBundle 𝓘(ℝ, E) M) :
    cotangentCoord e (⟨q.proj, c • q.2⟩ : Manifold.CotangentBundle 𝓘(ℝ, E) M) =
      ((cotangentCoord e q).1, c • (cotangentCoord e q).2) := by
  refine Prod.ext rfl (ext_inner_right ℝ fun b => ?_)
  rw [inner_cotangentCoord_snd, real_inner_smul_left, inner_cotangentCoord_snd]
  rfl

/-- Scaling the second coordinate scales the covector. -/
theorem cotangentCoordInv_smul (e : OpenPartialHomeomorph M E) (c : ℝ) (v : E × E) :
    cotangentCoordInv e (v.1, c • v.2) =
      ⟨(cotangentCoordInv e v).proj, c • (cotangentCoordInv e v).2⟩ := by
  simp only [cotangentCoordInv, map_smul]
  rfl

namespace IsChartOntoModel

variable {e : OpenPartialHomeomorph M E} (he : IsChartOntoModel e)
include he

omit [FiniteDimensional ℝ E] in
/-- The chart and its inverse are differentiable. -/
theorem mdifferentiable : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
  ⟨he.smooth.mdifferentiableOn (by simp), he.smooth_symm.mdifferentiableOn (by simp)⟩

omit [FiniteDimensional ℝ E] in
/-- A point of `E` is in the target. -/
theorem mem_target (y : E) : y ∈ e.target := he.target_eq ▸ mem_univ y

omit [FiniteDimensional ℝ E] in
/-- The inverse chart has values in the source. -/
theorem symm_mem_source (y : E) : e.symm y ∈ e.source := e.map_target (he.mem_target y)

omit [FiniteDimensional ℝ E] in
/-- The inverse chart is smooth. -/
theorem contMDiff_symm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm :=
  contMDiffOn_univ.1 (he.target_eq ▸ he.smooth_symm)

omit [FiniteDimensional ℝ E] in
/-- The differential of the inverse chart undoes that of the chart. -/
theorem chartSymmDeriv_chartDeriv {x : M} (hx : x ∈ e.source) (b : E) :
    chartSymmDeriv e (e x) (chartDeriv e x b) = b :=
  DFunLike.congr_fun (he.mdifferentiable.symm_comp_deriv hx) b

omit [FiniteDimensional ℝ E] in
/-- The differential of the chart undoes that of the inverse chart. -/
theorem chartDeriv_chartSymmDeriv (y : E) (b : E) :
    chartDeriv e (e.symm y) (chartSymmDeriv e y b) = b :=
  DFunLike.congr_fun (he.mdifferentiable.comp_symm_deriv (he.mem_target y)) b

/-- The coordinates of the covector with given coordinates. -/
theorem cotangentCoord_cotangentCoordInv (v : E × E) :
    cotangentCoord e (cotangentCoordInv e v) = v := by
  refine Prod.ext (e.right_inv (he.mem_target v.1)) (ext_inner_right ℝ fun b => ?_)
  rw [inner_cotangentCoord_snd, cotangentCoordInv_proj, e.right_inv (he.mem_target v.1),
    covector_cotangentCoordInv, he.chartDeriv_chartSymmDeriv]

/-- A covector over the source is the covector with its coordinates. -/
theorem cotangentCoordInv_cotangentCoord {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q.proj ∈ e.source) : cotangentCoordInv e (cotangentCoord e q) = q := by
  have hx : e.symm (e q.proj) = q.proj := e.left_inv hq
  refine TotalSpace.ext hx (heq_of_eq (ContinuousLinearMap.ext fun b : E => ?_))
  change covector (cotangentCoordInv e (cotangentCoord e q)) b = covector q b
  rw [covector_cotangentCoordInv, cotangentCoord_fst, hx, inner_cotangentCoord_snd,
    he.chartSymmDeriv_chartDeriv hq]

/-- The second coordinate vanishes only at the zero covector. -/
theorem cotangentCoord_snd_ne_zero {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q.proj ∈ e.source) (h0 : q.2 ≠ 0) : (cotangentCoord e q).2 ≠ 0 := fun h => h0 <| by
  refine ContinuousLinearMap.ext fun b : E => ?_
  change covector q b = 0
  have h1 := inner_cotangentCoord_snd e q (chartDeriv e q.proj b)
  rwa [h, inner_zero_left, he.chartSymmDeriv_chartDeriv hq, eq_comm] at h1

/-- A covector with non-zero second coordinate is not zero. -/
theorem cotangentCoordInv_snd_ne_zero {v : E × E} (hv : v.2 ≠ 0) :
    (cotangentCoordInv e v).2 ≠ 0 := fun h => hv <| by
  refine ext_inner_right ℝ fun b => ?_
  rw [inner_zero_left, ← congrArg Prod.snd (he.cotangentCoord_cotangentCoordInv v),
    inner_cotangentCoord_snd]
  exact DFunLike.congr_fun h _

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The coordinates are smooth over the source. -/
theorem contMDiffAt_cotangentCoord {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q.proj ∈ e.source) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × E) ∞ (cotangentCoord e) q := by
  have hp : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞
      (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M => e r.proj) q :=
    (he.smooth.contMDiffAt (e.open_source.mem_nhds hq)).comp q (contMDiffAt_proj _)
  refine hp.prodMk_space ?_
  set b := stdOrthonormalBasis ℝ E
  have hsum : (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M => (cotangentCoord e r).2) =
      fun r => ∑ i, covector r (chartSymmDeriv e (e r.proj) (b i)) • b i := funext fun r => by
    conv_lhs => rw [← b.sum_repr' (cotangentCoord e r).2]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm, inner_cotangentCoord_snd]
  change ContMDiffAt _ _ ∞ (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M => (cotangentCoord e r).2) q
  rw [hsum]
  refine ContMDiffAt.sum fun i _ => ?_
  refine ContMDiffAt.smul (I := 𝓘(ℝ, ℝ)) (f := fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M =>
    covector r (chartSymmDeriv e (e r.proj) (b i))) (g := fun _ => b i) ?_ contMDiffAt_const
  -- the pairing of the covector with a smooth vector field of the chart
  have hv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y : E => (⟨y, b i⟩ : TangentBundle 𝓘(ℝ, E) E)) (e q.proj) := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simp [contMDiffAt_const]
  have hT : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y : E => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (⟨y, b i⟩ : TangentBundle 𝓘(ℝ, E) E))
        (e q.proj) :=
    (he.contMDiff_symm.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp _ hv
  have hX := hT.comp q hp
  have hX' : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E).tangent ∞
      (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M =>
        (TotalSpace.mk' E r.proj
          (chartSymmDeriv e (e r.proj) (b i)) :
            TangentBundle 𝓘(ℝ, E) M)) q := by
    refine hX.congr_of_eventuallyEq ?_
    filter_upwards [(e.open_source.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hq]
      with r hr
    simp only [Function.comp_apply, tangentMap]
    refine TotalSpace.ext (e.left_inv hr).symm ?_
    exact HEq.rfl
  have hphi : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun r : Manifold.CotangentBundle 𝓘(ℝ, E) M =>
        TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] Bundle.Trivial M ℝ x) r.proj r.2) q :=
    contMDiffAt_id
  exact (contMDiffAt_totalSpace.1 (hphi.clm_bundle_apply hX')).2

/-- The covector depends smoothly on its coordinates. -/
theorem contMDiffAt_cotangentCoordInv (v : E × E) :
    ContMDiffAt 𝓘(ℝ, E × E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (cotangentCoordInv e) v := by
  have hs : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun w : E × E => e.symm w.1) v :=
    he.contMDiff_symm.contMDiffAt.comp v contDiff_fst.contMDiff.contMDiffAt
  refine (contMDiffAt_hom_bundle _).2 ⟨hs, ?_⟩
  set x₀ := e.symm v.1
  have hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) id e (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e) x₀) x₀ :=
    (he.smooth.contMDiffAt (e.open_source.mem_nhds (he.symm_mem_source v.1))).mfderiv_const
      (by simp)
  have hη : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E →L[ℝ] ℝ) ∞
      (fun w : E × E => (InnerProductSpace.toDual ℝ E w.2 : E →L[ℝ] ℝ)) v :=
    ((InnerProductSpace.toDual ℝ E).contDiff.comp contDiff_snd).contMDiff.contMDiffAt
  refine (hη.clm_comp (hD.comp v hs)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  refine ContinuousLinearMap.ext fun b => ?_
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, cotangentCoordInv, x₀]
  rfl

/-- In coordinates the Liouville form is `η · dy`, along any differentiable map into the covectors
over the source. -/
theorem inner_mfderiv_cotangentCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {X : Type*} [TopologicalSpace X]
    [ChartedSpace G X] {g : X → Manifold.CotangentBundle 𝓘(ℝ, E) M} {x : X}
    (hg : MDifferentiableAt J (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) g x)
    (hx : (g x).proj ∈ e.source) (w : TangentSpace J x) :
    ⟪(cotangentCoord e (g x)).2,
        (mfderiv J 𝓘(ℝ, E) (fun r => (cotangentCoord e (g r)).1) x w : E)⟫ =
      ((g x).2 : E →L[ℝ] ℝ) (mfderiv J 𝓘(ℝ, E) (fun r => (g r).proj) x w) := by
  have hp : MDifferentiableAt J 𝓘(ℝ, E) (fun r => (g r).proj) x :=
    ((contMDiffAt_proj (n := 1) _).mdifferentiableAt one_ne_zero).comp x hg
  have h1 : mfderiv J 𝓘(ℝ, E) (fun r => (cotangentCoord e (g r)).1) x =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (g x).proj).comp (mfderiv J 𝓘(ℝ, E) (fun r => (g r).proj) x) :=
    mfderiv_comp x (he.mdifferentiable.mdifferentiableAt hx) hp
  rw [h1]
  exact (inner_cotangentCoord_snd e (g x) _).trans (congrArg (covector (g x))
    (he.chartSymmDeriv_chartDeriv hx _))

end IsChartOntoModel

omit [FiniteDimensional ℝ E] in
/-- Every point is in the source of a chart onto the model space. -/
theorem exists_isChartOntoModel [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) :
    ∃ e : OpenPartialHomeomorph M E, IsChartOntoModel e ∧ x ∈ e.source := by
  set c := chartAt E x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 c.open_target (c x) (mem_chart_target E x)
  set b := OpenPartialHomeomorph.univBall (c x) r with hb
  have hbt : b.target = Metric.ball (c x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hball : ∀ y, b y ∈ c.target := fun y => hsub (hbt ▸ b.map_source (hbs ▸ mem_univ y))
  refine ⟨c.trans b.symm, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    refine (ContMDiffAt.comp z ?_
      ((contMDiffOn_chart (n := ∞)).contMDiffAt (c.open_source.mem_nhds hz1))).contMDiffWithinAt
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := c x) (r := r)).contMDiffOn
      ).contMDiffAt (Metric.isOpen_ball.mem_nhds (hbt ▸ hz2))
  · intro y hy
    refine (ContMDiffAt.comp y ?_
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt).contMDiffWithinAt
    exact (contMDiffOn_chart_symm (n := ∞)).contMDiffAt (c.open_target.mem_nhds (hball y))
  · exact eq_univ_of_forall fun y => ⟨show y ∈ b.source by simp [hbs], hball y⟩
  · exact ⟨mem_chart_source E x,
      show c x ∈ b.target by rw [hbt]; exact Metric.mem_ball_self hr⟩

end MicrolocalSheaf
