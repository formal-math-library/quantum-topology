/-
Lemmas only: the coordinates of the pictures at a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.Walls.EllipticCircle
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Data
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Lifts

/-!
# The charts of a hyperbolic crossing

In the coordinates `(X, θ, h)`, with `(x₁, x₂, x₃) = (X + θ, X - θ, -h)`, the two boundary lines of
the branches at the parameter `g` are `X = ± θ` at the heights `0` and `g`, both run by increasing
`θ`.  The adapted charts give in these coordinates oriented balls in the Lagrangians, whose lifts
converge with their derivatives as the time tends to the crossing.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.modelEquiv`: the change of coordinates.
* `SkeinsOnBranes.HyperbolicData.chart`, `SkeinsOnBranes.HyperbolicData.coords`: the charts and
  their inverses.

## Main results

* `SkeinsOnBranes.HyperbolicData.isOrientedBall_chart`: the charts are oriented balls.
* `SkeinsOnBranes.HyperbolicData.tendsto_liftNear_chart`: their lifts converge with derivatives.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

namespace Hyperbolic

/-- The linear turn `(X, θ, h) ↦ (X + θ, X - θ, -h)` of space. -/
def modelTurn : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p 0 + p 1, p 0 - p 1, -p 2]
      invFun := fun p => WithLp.toLp 2 ![(p 0 + p 1) / 2, (p 0 - p 1) / 2, -p 2]
      map_add' := fun p q => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a p => by ext k; fin_cases k <;> simp <;> ring
      left_inv := fun p => by ext k; fin_cases k <;> simp
      right_inv := fun p => by ext k; fin_cases k <;> simp <;> ring }

/-- The turn keeps the orientation. -/
theorem det_modelTurn_pos : 0 < LinearMap.det (modelTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, modelTurn]

/-- The coordinates `(x₁, x₂, x₃)` of the point with coordinates `(X, θ, h)`. -/
def modelEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  modelTurn.trans (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ)

/-- The change of coordinates at a point. -/
theorem modelEquiv_apply (p : EuclideanSpace ℝ (Fin 3)) :
    modelEquiv p = ![p 0 + p 1, p 0 - p 1, -p 2] := rfl

/-- The change of coordinates carries the standard orientation to that of the frame. -/
theorem preserves_modelEquiv : (Orientation.euclidean 3).Preserves
    (Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation) modelEquiv := fun x =>
  (euclidean_preserves_coords _).comp
    ((Orientation.euclidean_preserves_continuousLinearEquiv_iff _).2 det_modelTurn_pos x)
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).differentiableAt.mdifferentiableAt
    modelTurn.differentiableAt.mdifferentiableAt

end Hyperbolic

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

section General

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M]
  {B : BraneFamily σ IM M} {S : WeightedScheme B}
  {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- The point of the Lagrangian of the time `t` with coordinates `(X, θ, h)`. -/
def chart (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : M :=
  B.lagrangianCoordInv (S.time (γ t)) (d.dom t) (d.coord t) (modelEquiv q)

/-- The coordinates `(X, θ, h)` of a point of the Lagrangian of the time `t`. -/
def coords (t : ℝ) (m : M) : EuclideanSpace ℝ (Fin 3) :=
  modelEquiv.symm (B.lagrangianCoord (S.time (γ t)) (d.coord t) m)

variable {d} {t : ℝ} (ht : t ∈ d.times)
include ht

/-- The chart has its values in the domain. -/
theorem map_chart_mem (q : EuclideanSpace ℝ (Fin 3)) :
    B.map (S.time (γ t)) (d.chart t q) ∈ d.dom t :=
  ((d.isAdaptedChart t ht).lagrangianCoordInv_spec _).1

/-- The coordinates invert the chart. -/
theorem coords_chart (q : EuclideanSpace ℝ (Fin 3)) : d.coords t (d.chart t q) = q := by
  rw [coords, chart, ((d.isAdaptedChart t ht).lagrangianCoordInv_spec _).2,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The chart inverts the coordinates in the domain. -/
theorem chart_coords {m : M} (hm : B.map (S.time (γ t)) m ∈ d.dom t) :
    d.chart t (d.coords t m) = m := by
  rw [coords, chart, ContinuousLinearEquiv.apply_symm_apply,
    (d.isAdaptedChart t ht).lagrangianCoordInv_apply hm]

/-- In the adapted chart the chart is the change of coordinates. -/
theorem coord_map_chart (q : EuclideanSpace ℝ (Fin 3)) :
    d.coord t (B.map (S.time (γ t)) (d.chart t q)) = realIncl (modelEquiv q) := by
  rw [(d.isAdaptedChart t ht).chart_map_eq (map_chart_mem ht q), chart,
    ((d.isAdaptedChart t ht).lagrangianCoordInv_spec _).2]

/-- A point of the Lagrangian in the domain with given adapted coordinates is a value of the
chart. -/
theorem eq_chart {m : M} (hm : B.map (S.time (γ t)) m ∈ d.dom t) {q : EuclideanSpace ℝ (Fin 3)}
    (h : d.coord t (B.map (S.time (γ t)) m) = realIncl (modelEquiv q)) : m = d.chart t q := by
  rw [← coord_map_chart ht q] at h
  exact B.injective_map _ ((d.isAdaptedChart t ht).2.1.injOn hm (map_chart_mem ht q) h)

/-- The chart is injective. -/
theorem injective_chart : Function.Injective (d.chart t) := fun p q h => by
  rw [← coords_chart ht p, h, coords_chart ht q]

omit [Nonempty M] in
/-- The coordinates are smooth in the domain. -/
theorem contMDiffAt_coords {m : M} (hm : B.map (S.time (γ t)) m ∈ d.dom t) :
    ContMDiffAt IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (d.coords t) m :=
  modelEquiv.symm.contDiff.contMDiff.contMDiffAt.comp m
    ((d.isAdaptedChart t ht).contMDiffAt_lagrangianCoord hm)

variable [BoundarylessManifold IM M]

/-- The chart is smooth. -/
theorem contMDiff_chart : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) IM ∞ (d.chart t) :=
  (d.isAdaptedChart t ht).contMDiff_lagrangianCoordInv.comp modelEquiv.contDiff.contMDiff

/-- **The charts are oriented balls.** -/
theorem isOrientedBall_chart : IsOrientedBall B.orientation (d.chart t) := by
  have hη := (d.isAdaptedChart t ht).contMDiff_lagrangianCoordInv
  refine ⟨contMDiff_chart ht, fun q => ?_, (injective_chart ht).injOn⟩
  refine Orientation.PreservesAt.comp ?_ (preserves_modelEquiv q)
    (hη.mdifferentiableAt (by simp)) modelEquiv.differentiableAt.mdifferentiableAt
  set v := modelEquiv q
  obtain ⟨hv, hvv⟩ := (d.isAdaptedChart t ht).lagrangianCoordInv_spec v
  refine Orientation.PreservesAt.of_comp_left
    ((d.isAdaptedChart t ht).preservesAt_map hv) ?_
    (((d.isAdaptedChart t ht).contMDiffAt_lagrangianCoord hv).mdifferentiableAt (by simp))
    (hη.mdifferentiableAt (by simp))
  rw [show (fun m' i => (d.coord t (B.map (S.time (γ t)) m') i).re) ∘
      B.lagrangianCoordInv (S.time (γ t)) (d.dom t) (d.coord t) = id from
    funext fun w => ((d.isAdaptedChart t ht).lagrangianCoordInv_spec w).2]
  refine Orientation.preservesAt_ofModel_of_det_pos _ ?_
  simp [fderiv_id, ContinuousLinearMap.det]

end HyperbolicData

/-- The charts converge in value. -/
theorem HyperbolicData.tendsto_chart [BoundarylessManifold IM M]
    (d : HyperbolicData S γ t₀ c) (hγ : Continuous γ) (q₀ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => d.chart z.1 z.2)
      (𝓝[d.times] t₀ ×ˢ 𝓝 q₀) (𝓝 (d.chart t₀ q₀)) :=
  (ChartFamily.tendsto_lagrangianCoordInv (τ := fun t => S.time (γ t)) d.isOpen_region
    d.mem_dom_iff d.continuousOn_coord d.isAdaptedChart
    (S.continuous_time.comp hγ).continuousWithinAt d.mem_times (modelEquiv q₀)).comp
    (tendsto_id.prodMap (modelEquiv.continuous.tendsto q₀))

end General

section SolidTorus

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- **The lifts of the charts converge with their derivatives.** -/
theorem HyperbolicData.tendsto_liftNear_chart (d : HyperbolicData S γ t₀ c) (hγ : Continuous γ)
    {p₀ : ℝ × ℂ} {q₀ : EuclideanSpace ℝ (Fin 3)}
    (h : SolidTorus.cover p₀ = d.chart t₀ q₀) :
    Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (liftNear p₀ (d.chart z.1 z.2),
        fderiv ℝ (fun q => liftNear p₀ (d.chart z.1 q)) z.2))
      (𝓝[d.times] t₀ ×ˢ 𝓝 q₀)
      (𝓝 (p₀, fderiv ℝ (fun q => liftNear p₀ (d.chart t₀ q)) q₀)) := by
  set τ : ℝ → ℝ := fun t => S.time (γ t) with hτ
  let g : ℝ → ℝ × ℂ → Fin 3 → ℝ := fun t p =>
    B.lagrangianCoord (τ t) (d.coord t) (SolidTorus.cover p)
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun t q => liftNear p₀ (d.chart t q)
  have hm₀ : B.map (τ t₀) (SolidTorus.cover p₀) ∈ d.dom t₀ :=
    h ▸ HyperbolicData.map_chart_mem d.mem_times q₀
  -- the coordinates upstairs converge with their derivatives
  have H₀ := ChartFamily.tendstoC1At_lagrangianCoord (τ := τ) d.isOpen_region d.mem_dom_iff
    d.continuousOn_coord d.isAdaptedChart (S.continuous_time.comp hγ).continuousWithinAt
    d.mem_times hm₀
  have hcov : MDifferentiable 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover :=
    SolidTorus.contMDiff_cover.mdifferentiable (by simp)
  have H : TendstoC1At 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Fin 3 → ℝ) (𝓝[d.times] t₀) g (g t₀) p₀ := by
    obtain ⟨⟨R, hR, hev⟩, hv⟩ := H₀
    refine ⟨⟨SolidTorus.cover ⁻¹' R,
      SolidTorus.contMDiff_cover.continuous.continuousAt.preimage_mem_nhds hR,
      hev.mono fun t ht p hp => (ht _ hp).comp p (hcov p)⟩, fun v hvp => ?_⟩
    have hc := (SolidTorus.contMDiff_cover.continuous_tangentMap (n := ∞) (by simp)).tendsto v
    have h1 := (hv (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover v)
      (congrArg SolidTorus.cover hvp)).comp (tendsto_id.prodMap hc)
    have e0 := tangentMap_comp_at (f := SolidTorus.cover) v
      ((((d.isAdaptedChart t₀ d.mem_times).contMDiffAt_lagrangianCoord
        (m := SolidTorus.cover v.proj) (hvp ▸ hm₀)).mdifferentiableAt (by simp))) (hcov v.proj)
    rw [← e0] at h1
    refine h1.congr' ?_
    have hmem : ∀ᶠ p : ℝ × TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) in 𝓝[d.times] t₀ ×ˢ 𝓝 v,
        MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ)
          (B.lagrangianCoord (τ p.1) (d.coord p.1)) (SolidTorus.cover p.2.proj) := by
      have hR' : ∀ᶠ w : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) in 𝓝 v,
          SolidTorus.cover w.proj ∈ R := by
        refine (SolidTorus.contMDiff_cover.continuous.comp
          (FiberBundle.continuous_proj (ℝ × ℂ) (TangentSpace 𝓘(ℝ, ℝ × ℂ)))).continuousAt
            |>.preimage_mem_nhds ?_
        simpa [hvp] using hR
      filter_upwards [hev.prod_mk hR'] with p hp
      exact hp.1 _ hp.2
    filter_upwards [hmem] with p hp
    exact (tangentMap_comp_at (f := SolidTorus.cover) p.2 hp (hcov p.2.proj)).symm
  have hfd := H.tendsto_fderivWithin
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, Function.id_comp, modelWithCornersSelf_coe, range_id, nhdsWithin_univ,
    fderivWithin_univ, hasFDerivWithinAt_univ, id_eq] at hfd
  obtain ⟨hgd, hgf⟩ := hfd
  -- the lifts
  have hval : Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => f z.1 z.2)
      (𝓝[d.times] t₀ ×ˢ 𝓝 q₀) (𝓝 p₀) :=
    (tendsto_liftNear p₀).comp (tendsto_const_nhds.prodMk_nhds (h ▸ d.tendsto_chart hγ q₀))
  have hin : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝[d.times] t₀ ×ˢ 𝓝 q₀,
      z.1 ∈ d.times ∧ DifferentiableAt ℝ (f z.1) z.2 := by
    filter_upwards [(eventually_mem_nhdsWithin (a := t₀) (s := d.times)).prod_inl (𝓝 q₀),
      ((tendsto_const_nhds (x := p₀)).prodMk_nhds (h ▸ d.tendsto_chart hγ q₀)).eventually
        (isOpen_nearPairs.mem_nhds (mem_nearPairs p₀))] with z hz hz'
    exact ⟨hz, ((contMDiffAt_liftNear contMDiffAt_const
      (HyperbolicData.contMDiff_chart hz).contMDiffAt hz').mdifferentiableAt
        (by simp)).differentiableAt⟩
  have hin₀ : DifferentiableAt ℝ (f t₀) q₀ :=
    ((contMDiffAt_liftNear contMDiffAt_const
      (HyperbolicData.contMDiff_chart d.mem_times).contMDiffAt (h ▸ mem_nearPairs p₀)
        ).mdifferentiableAt (by simp)).differentiableAt
  have hgf' : ∀ t ∈ d.times, g t ∘ f t = modelEquiv := fun t ht => funext fun q => by
    show B.lagrangianCoord _ _ (SolidTorus.cover (liftNear p₀ _)) = _
    rw [cover_liftNear]
    exact ((d.isAdaptedChart t ht).lagrangianCoordInv_spec _).2
  have hf₀ : f t₀ q₀ = p₀ := by simp only [f, ← h, liftNear_cover]
  have hgd₀ : DifferentiableAt ℝ (g t₀) p₀ :=
    (((d.isAdaptedChart t₀ d.mem_times).contMDiffAt_lagrangianCoord hm₀).mdifferentiableAt
      (by simp) |>.comp p₀ (hcov p₀)).differentiableAt
  have hcomp : (fderiv ℝ (g t₀) p₀).comp (fderiv ℝ (f t₀) q₀) =
      (modelEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ) := by
    have e := fderiv_comp q₀ (hf₀.symm ▸ hgd₀) hin₀
    rw [hgf' t₀ d.mem_times, modelEquiv.fderiv, hf₀] at e
    exact e.symm
  have hD : Function.Injective (fderiv ℝ (g t₀) p₀) := by
    have hs : Function.Surjective (fderiv ℝ (g t₀) p₀).toLinearMap := fun y =>
      ⟨fderiv ℝ (f t₀) q₀ (modelEquiv.symm y), by
        have := DFunLike.congr_fun hcomp (modelEquiv.symm y)
        simpa using this⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).2 hs
  refine hval.prodMk_nhds ?_
  refine tendsto_fderiv_of_comp (g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => g z.1)
    (f := fun z => f z.1) (x := fun z => z.2) hD ?_ (hin.mono fun z hz => hz.2) ?_ ?_
  · exact ((tendsto_fst.prodMk hval).eventually hgd).mono fun z hz => hz.differentiableAt
  · simpa only [Function.comp_def, mfderiv_eq_fderiv] using hgf.comp (tendsto_fst.prodMk hval)
  · rw [hcomp]
    refine tendsto_const_nhds.congr' (hin.mono fun z hz => ?_)
    simp only [hgf' z.1 hz.1, modelEquiv.fderiv]

end SolidTorus

end SkeinsOnBranes

end
