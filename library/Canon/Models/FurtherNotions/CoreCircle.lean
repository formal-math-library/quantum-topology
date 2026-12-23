/-
The core circle in the boundary of the product of a circle and a ball.
-/
import Canon.Lemmas.FurtherTheory.Lasagna.LinkClass
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherNotions.BoundaryTangent
import Canon.Manifold.Models.ClosedBall

/-!
# The core circle of `S¹ × B³`

The circle `S¹ × {p}` over a point `p` of the boundary sphere, framed by a constant vector tangent
to the sphere, is a framed link in the boundary of `S¹ × B³`.  It generates the first homology of
`S¹ × B³`, so no lasagna filling has it as boundary link.

## Main results

* `FurtherNotions.CoreCircle.core`: the framed link.
* `FurtherNotions.CoreCircle.isEmpty_filling`: it has no filling.
-/

open scoped Manifold ContDiff
open Module Metric AlgebraicTopology Set Lasagna

noncomputable section

namespace FurtherNotions.CoreCircle

/-- The manifold `S¹ × B³`. -/
abbrev Solid : Type := Circle × Manifold.ClosedBall 3

/-- The model of `S¹ × B³`. -/
abbrev model : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 3)) := (𝓡 1).prod (𝓡∂ 3)

/-- A great circle of the boundary sphere, as a curve in space. -/
def greatFun (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    Real.sin s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)

theorem norm_greatFun (s : ℝ) : ‖greatFun s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp [greatFun]

theorem contDiff_greatFun : ContDiff ℝ ∞ greatFun :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- A great circle of the boundary sphere of the ball. -/
def great (s : ℝ) : Manifold.ClosedBall 3 := .mk (greatFun s) (norm_greatFun s).le

theorem contMDiff_great : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ great :=
  Manifold.ClosedBall.contMDiff_mk contDiff_greatFun.contMDiff fun s => (norm_greatFun s).le

theorem great_mem_boundary (s : ℝ) : great s ∈ (𝓡∂ 3).boundary (Manifold.ClosedBall 3) := by
  rw [Manifold.ClosedBall.boundary_eq]
  exact norm_greatFun s

/-- The velocity of the great circle at its first point. -/
def tangent : TangentSpace (𝓡∂ 3) (great 0) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) great 0 (1 : ℝ)

theorem tangent_ne_zero : tangent ≠ 0 := fun h => by
  have h1 := mfderiv_comp_apply (0 : ℝ)
    ((Manifold.ClosedBall.contMDiff_val (n := 3)).mdifferentiable (by simp) (great 0))
    (contMDiff_great.mdifferentiable (by simp) 0) (1 : ℝ)
  rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) great 0 (1 : ℝ) = 0 from h, map_zero,
    show (Manifold.ClosedBall.val ∘ great : ℝ → EuclideanSpace ℝ (Fin 3)) = greatFun from rfl,
    mfderiv_eq_fderiv] at h1
  have h2 := ((Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    ((Real.hasDerivAt_sin 0).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  rw [show fderiv ℝ greatFun 0 = _ from h2.hasFDerivAt.fderiv] at h1
  have h3 : -Real.sin 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.cos 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 3)) :=
    (one_smul ℝ _).symm.trans h1
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h3

/-- The core circle, as a curve. -/
def curve (t : ℝ) : Solid := (Circle.exp t, great 0)

theorem contMDiff_curve : ContMDiff 𝓘(ℝ, ℝ) model ∞ curve :=
  contMDiff_circleExp.prodMk contMDiff_const

theorem curve_mem_boundary (t : ℝ) : curve t ∈ model.boundary Solid := by
  rw [ModelWithCorners.boundary_of_boundaryless_left]
  exact ⟨trivial, great_mem_boundary 0⟩

/-- The velocity of the core circle. -/
theorem mfderiv_curve (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) model curve t (1 : ℝ) =
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ), (0 : TangentSpace (𝓡∂ 3) (great 0))) := by
  have h := mfderiv_prodMk (x := t)
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) t)
    ((contMDiff_const (c := great 0) (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (n := ∞)).mdifferentiable
      (by simp) t)
  rw [mfderiv_const] at h
  exact congrArg (fun L => L (1 : ℝ)) h

/-- The curve that moves a point of the core circle along the boundary sphere. -/
theorem contMDiff_across (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) model ∞ fun s => ((Circle.exp t, great s) : Solid) :=
  contMDiff_const.prodMk contMDiff_great

/-- Its velocity. -/
theorem mfderiv_across (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) model (fun s => ((Circle.exp t, great s) : Solid)) 0 (1 : ℝ) =
      ((0 : TangentSpace (𝓡 1) (Circle.exp t)), tangent) := by
  have h := mfderiv_prodMk (x := (0 : ℝ))
    ((contMDiff_const (c := Circle.exp t) (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (n := ∞)).mdifferentiable
      (by simp) 0) (contMDiff_great.mdifferentiable (by simp) 0)
  rw [mfderiv_const] at h
  exact congrArg (fun L => L (1 : ℝ)) h

/-- The framing of the core circle: the constant field that is tangent to the boundary sphere. -/
def field (t : ℝ) : TangentBundle model Solid :=
  ⟨curve t, ((0 : TangentSpace (𝓡 1) (Circle.exp t)), tangent)⟩

/-- The framing is a smooth field along the core circle. -/
theorem contMDiff_field : ContMDiff 𝓘(ℝ, ℝ) model.tangent ∞ field := by
  let Φ : ℝ × ℝ → Solid := fun p => (Circle.exp p.1, great p.2)
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) model ∞ Φ :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      (contMDiff_great.comp contDiff_snd.contMDiff)
  let up : ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := fun t => ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩
  have hup : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ up := fun t =>
    Bundle.contMDiffAt_totalSpace.2 ⟨(contDiff_id.prodMk contDiff_const).contMDiff t,
      contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ))) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [up])⟩
  have hf : field = tangentMap 𝓘(ℝ, ℝ × ℝ) model Φ ∘ up := funext fun t => by
    have hd : HasFDerivAt (fun s : ℝ => (t, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
      hasFDerivAt_prodMk_right t 0
    have h := mfderiv_comp_apply (0 : ℝ) (hΦ.mdifferentiable (by simp) (t, 0))
      hd.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, hd.fderiv] at h
    exact congrArg (fun v : TangentSpace model (curve t) =>
      (⟨curve t, v⟩ : TangentBundle model Solid)) ((mfderiv_across t).symm.trans h)
  rw [hf]
  exact (hΦ.contMDiff_tangentMap (by simp)).comp hup

/-- The core circle as a link with one component. -/
def link : Knot.Link model Solid 1 where
  toFun _ := curve
  contMDiff' _ := contMDiff_curve
  periodic' _ t := by simp [curve]
  mfderiv_ne_zero' _ t h := Manifold.mfderiv_circleExp_ne_zero t (by
    have h1 := (mfderiv_curve t).symm.trans (congrArg (fun L => L (1 : ℝ)) h)
    ext
    exact congrArg Prod.fst h1)
  injective' i j s t h := ⟨Subsingleton.elim i j, by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    exact ⟨k, by rw [hk]; ring⟩⟩

/-- The core circle, framed along the boundary sphere. -/
def core : OrientedFramedLink model Solid where
  tangents := {v | ∃ (i : Fin 1) (t : ℝ), ∃ a : ℝ, 0 < a ∧
    v = ⟨link i t, a • mfderiv 𝓘(ℝ, ℝ) model (link i) t (1 : ℝ)⟩}
  framing := {v | ∃ (_ : Fin 1) (t : ℝ), v = field t}
  exists_parametrization' := ⟨1, link, fun _ => field, fun _ => contMDiff_field,
    fun _ t => congrArg (fun z : Circle =>
      (⟨(z, great 0), (0, tangent)⟩ : TangentBundle model Solid)) (Circle.periodic_exp t),
    fun _ _ => rfl,
    fun _ t c h => by
      have h1 : ((0 : TangentSpace (𝓡 1) (Circle.exp t)), tangent) =
          c • mfderiv 𝓘(ℝ, ℝ) model curve t (1 : ℝ) := eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2
      rw [mfderiv_curve] at h1
      exact tangent_ne_zero ((congrArg Prod.snd h1).trans (smul_zero c)),
    rfl, rfl⟩

/-- The points of the core circle. -/
theorem carrier_core : core.carrier = {x | x.2 = great 0} := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩
    rfl
  · intro h
    obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = x.1 := ⟨_, Circle.exp_arg x.1⟩
    exact ⟨_, ⟨0, t, 1, one_pos, rfl⟩, Prod.ext ht (h : x.2 = great 0).symm⟩

/-- The core circle and its framing are tangent to the boundary. -/
theorem core_subset : core.tangents ∪ core.framing ⊆
    (Manifold.tangentBundleWithBoundary model Solid).2 0 := by
  rintro v (⟨i, t, a, -, rfl⟩ | ⟨-, t, rfl⟩)
  · exact ⟨curve_mem_boundary t, Submodule.smul_mem _ a
      (FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless (I := 𝓘(ℝ, ℝ)) Filter.univ_mem
        contMDiff_curve.contMDiffOn (fun s _ => curve_mem_boundary s) (1 : ℝ))⟩
  · refine ⟨curve_mem_boundary t, ?_⟩
    have h := FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ))
      Filter.univ_mem (contMDiff_across t).contMDiffOn (fun s _ => by
        rw [ModelWithCorners.boundary_of_boundaryless_left]
        exact ⟨trivial, great_mem_boundary s⟩) (1 : ℝ)
    rw [mfderiv_across] at h
    exact h

/-- **No filling.**  The core circle is not null-homologous in `S¹ × B³`, so it bounds no surface
outside balls. -/
theorem isEmpty_filling (o : Manifold.Orientation model Solid) {ι : Type} [Finite ι]
    (L : ι → SphereLink) : IsEmpty (Filling o core L) := by
  refine ⟨fun F => ?_⟩
  let c : Fin 1 → C(Circle, core.carrier) := fun _ =>
    ⟨fun z => ⟨(z, great 0), carrier_core.symm.subset rfl⟩, by fun_prop⟩
  have h := F.sum_components_eq_zero (K := link) rfl (c := c) fun _ _ => rfl
  rw [Fin.sum_univ_one] at h
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ 1 _ (isCycle_singularChainLinearEquivFinsupp_symm _
    (singularChainBoundary_loopChain _))).1 h
  have hw' : singularChainBoundary Solid 2 (singularChainLinearEquivFinsupp ℤ Solid 2 w) =
      loopChain ((⟨Subtype.val, continuous_subtype_val⟩ : C(core.carrier, Solid)).comp (c 0)) := by
    apply (singularChainLinearEquivFinsupp ℤ _ 1).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
    exact hw
  refine sum_loopChain_ne_boundary (c := fun _ : Fin 1 => ContinuousMap.id Circle)
    (fun i j s t h => ⟨Subsingleton.elim i j, h⟩)
    (eq_univ_of_forall fun z => mem_iUnion.2 ⟨0, z, rfl⟩) 0
    (singularChainPush 2 ⟨Prod.fst, continuous_fst⟩
      (singularChainLinearEquivFinsupp ℤ Solid 2 w)) ?_
  rw [singularChainBoundary_singularChainPush, hw', Fin.sum_univ_one]
  exact lmapDomain_loopChain _ _

end FurtherNotions.CoreCircle

end
