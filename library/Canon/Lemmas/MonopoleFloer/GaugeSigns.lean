/-
Gauge transformations act on the orientations of monopole Floer theory.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.CarriedSigns
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms

/-!
# Gauge transformations and signs

A gauge transformation constant in time carries the linearised equations with gauge fixing along a
path in the blow-up to those along its transform.  So it carries the framings that orient critical
points and trajectories along, and with them the signs.

## Main results

* `MonopoleFloer.pathOperator_gaugePath`: the equations.
* `MonopoleFloer.isFraming_gauge`, `MonopoleFloer.relSign_gauge`: the framings that orient critical
  points and trajectories, and their relative signs.
* `MonopoleFloer.spareSign_gauge`: the unknowns that they do not need.
* `MonopoleFloer.isGluingSign_gauge_iff`: **the signs**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open FurtherTheory (CarriesPath)
open Supplements (IsGluingSign)
open SeibergWitten (direction spinorSMul direction_sq_add_sq_add_sq spinorSMul_smul spinorSMul_add
  spinorSMul_spinorSMul contMDiff_direction)
open SingularInstanton (Border relSign)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0) (hq : IsTame he u q)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)

/-- The border `b` carried along by the gauge transformation `g`. -/
def gaugeBorder (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (g : Y → ℂ)
    (b : Border (ExtendedPath Y) (ExtendedPath Y)) : Border (ExtendedPath Y) (ExtendedPath Y) :=
  b.transport (gaugePath (e := e) he u g) (gaugePath (e := e) he u fun y => (g y)⁻¹)

/-- The action of a gauge transformation on extended variations. -/
private def turnExtended (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (g : Y → ℂ) : Extended Y →ₗ[ℝ] Extended Y where
  toFun x := (x.1, turnField he u g x.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext rfl (funext fun _ => spinorSMul_add _ _ _ _))
  map_smul' _ _ := Prod.ext rfl (Prod.ext rfl (funext fun _ => spinorSMul_smul _ _ _ _))

section Point

variable {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {x : Extended Y}
  (hx : IsSmoothExtended x)

include hu0 hg

include hu hq hc hx

/-- **The extended Hessian** is gauge equivariant. -/
private theorem extendedHessian_turn :
    extendedHessian he u q (c.gauge (e := e) he u g) (turnExtended he u g x) =
      turnExtended he u g (extendedHessian he u q c x) := by
  have h2 : IsSmoothField ((toTangent e c x.2).1, (toTangent e c x.2).2.2) :=
    ⟨hx.2.1, hx.2.2.sub (((∫ y, ⟪c.spinor y, x.2.2 y⟫ ∂frameVolume e) •
      ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2)⟩
  refine Prod.ext (gaugeFixing_turn hu0 hg c x.2) ?_
  simp only [extendedHessian, turnExtended, LinearMap.coe_mk, AddHom.coe_mk,
    toTangent_turn hu0 hg, hessian_gauge hu hu0 hq hg hc h2, blownGradient_gauge hu hu0 hq hg hc,
    ← turnTangent_gaugeDirection hu0, ← turnTangent_add]
  refine Prod.ext rfl (funext fun y => ?_)
  simp only [turnTangent, turnField, BlownUp.gauge, gaugeField, spinorSMul_add, spinorSMul_smul]

end Point

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hu0 in
/-- The complex structure is gauge equivariant. -/
private theorem extendedI_turnExtended (x : Extended Y) :
    extendedI he u (turnExtended he u g x) = turnExtended he u g (extendedI he u x) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
  have h0 := direction_sq_add_sq_add_sq he u (hu0 y)
  exact (spinorSMul_spinorSMul h0 _ _ _).trans ((congrArg (spinorSMul _ · _)
    (mul_comm _ _)).trans (spinorSMul_spinorSMul h0 _ _ _).symm)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hu hu0 in
private theorem isSmoothExtended_extendedI {x : Extended Y} (hx : IsSmoothExtended x) :
    IsSmoothExtended (extendedI he u x) := by
  have h (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => x.2.1 y k :=
    contMDiff_pi_space.1 hx.2.1 k
  refine ⟨(h 0).div_const 2, contMDiff_pi_space.2 fun k => ?_, contMDiff_spinorSMul
    (contMDiff_direction he u hu hu0) contMDiff_const hx.2.2⟩
  fin_cases k
  exacts [contMDiff_const.mul hx.1, h 2, (h 1).neg]

variable {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))

section Equivariance

include hu hu0 hq hg hγ

/-- **The linearised equations with gauge fixing** are gauge equivariant. -/
theorem pathOperator_gaugePath (s : ℝ → ℝ) {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y) :
    pathOperator he u q (fun t => (γ t).gauge (e := e) he u g) s
        (gaugePath (e := e) he u g v) =
      gaugePath (e := e) he u g (pathOperator he u q γ s v) := by
  funext t
  have ht : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hx : IsSmoothExtended (v t) := ⟨hv.1.comp ht, hv.2.1.1.comp ht, hv.2.1.2.comp ht⟩
  have h1 {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) (r : ℝ) :
      deformedHessian he u q r (c.gauge (e := e) he u g) (turnExtended he u g (v t)) =
        turnExtended he u g (deformedHessian he u q r c (v t)) := by
    rw [deformedHessian, extendedHessian_turn hu hu0 hq hg hc hx, extendedI_turnExtended hu0,
      extendedHessian_turn hu hu0 hq hg hc (isSmoothExtended_extendedI hu hu0 hx),
      extendedI_turnExtended hu0]
    simp only [← map_smul, ← map_add, ← map_sub, deformedHessian]
  have h2 : extendedTimeDeriv (gaugePath (e := e) he u g v) t =
      turnExtended he u g (extendedTimeDeriv v t) := by
    refine Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
    exact deriv_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      (norm_ne_zero_iff.1 (by simp [hg.2 y])) _ t
  exact (congrArg₂ (· + ·) h2 (h1 (hγ t) (s t))).trans (map_add _ _ _).symm

/-- **Gauge transformations carry framings along.** -/
theorem isFraming_gauge {s : ℝ → ℝ} {b : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hb : b.IsFraming (pathOperator he u q γ s) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)) : (gaugeBorder he u g b).IsFraming
        (pathOperator he u q (fun t => (γ t).gauge (e := e) he u g) s) (weightedPaths Y)
          (weightedPaths Y) (evalForms Y) := by
  obtain ⟨φ, h1, -⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  refine isFraming_gaugePath_of_iff (contMDiff_direction he u hu hu0) hu0 hg (fun v w => ?_) hb
  rw [pathOperator_gaugePath hu hu0 hq hg hγ s v.2, ← h1]
  exact φ.injective.eq_iff

/-- A gauge transformation carries the equations along a path to those along its transform. -/
private theorem exists_carriesPath_gauge : ∃ φ : ExtendedPath Y ≃ₗ[ℝ] ExtendedPath Y,
    (∀ b, gaugeBorder he u g b = b.transport φ φ.symm) ∧
      CarriesPath he u q he u q φ γ fun t => (γ t).gauge (e := e) he u g := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  refine ⟨φ, fun b => by simp only [gaugeBorder, ← h1, ← h2], fun v => ⟨fun hv => ?_, fun hv => ?_⟩,
    fun l => ⟨fun hl => ?_, fun hl => ?_⟩, fun c v => by rw [h1]; rfl, fun v => ?_,
    fun c s v hv => ?_⟩
  · rw [← φ.symm_apply_apply v, h2]
    exact gaugePath_mem_slowPaths hn hu0 (inv_mem_gaugeGroup hg) hv
  · exact h1 ▸ gaugePath_mem_slowPaths hn hu0 hg hv
  · have h3 := comp_gaugePath_mem_evalForms (he := he) hu0 hg hl
    simpa [← h1] using h3
  · exact h2 ▸ comp_gaugePath_mem_evalForms hu0 (inv_mem_gaugeGroup hg) hl
  · rw [h1]
    exact funext fun t => (extendedI_turnExtended hu0 (v t)).symm
  · rw [h1]
    exact (pathOperator_gaugePath hu hu0 hq hg (fun t => hγ (t + c)) s hv).symm

/-- **Gauge transformations carry relative signs along.** -/
theorem relSign_gauge (s : ℝ → ℝ) (f f' : Border (ExtendedPath Y) (ExtendedPath Y)) :
    relSign (pathOperator he u q (fun t => (γ t).gauge (e := e) he u g) s) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) (gaugeBorder he u g f) (gaugeBorder he u g f') =
      relSign (pathOperator he u q γ s) (weightedPaths Y) (weightedPaths Y) (evalForms Y) f f' := by
  obtain ⟨φ, h1, h2⟩ := exists_carriesPath_gauge hu hu0 hq hg hγ
  rw [h1, h1, h2.relSign_transport]

/-- **Gauge transformations carry along** the unknowns that framings do not need. -/
theorem spareSign_gauge (s : ℝ → ℝ) (b f : Border (ExtendedPath Y) (ExtendedPath Y)) :
    spareSign (pathOperator he u q (fun t => (γ t).gauge (e := e) he u g) s) (weightedPaths Y)
        (weightedPaths Y) (evalForms Y) (gaugeBorder he u g b) (gaugeBorder he u g f) =
      spareSign (pathOperator he u q γ s) (weightedPaths Y) (weightedPaths Y) (evalForms Y) b
        f := by
  obtain ⟨φ, h1, h2⟩ := exists_carriesPath_gauge hu hu0 hq hg hγ
  rw [h1, h1, h2.spareSign_transport]

/-- **Gauge transformations carry signs along.** -/
theorem isGluingSign_gauge_iff {b f g' : Border (ExtendedPath Y) (ExtendedPath Y)} {σ : ℤ} :
    IsGluingSign he u q (fun t => (γ t).gauge (e := e) he u g) (gaugeBorder he u g b)
        (gaugeBorder he u g f) (gaugeBorder he u g g') σ ↔
      IsGluingSign he u q γ b f g' σ := by
  obtain ⟨φ, h1, h2⟩ := exists_carriesPath_gauge hu hu0 hq hg hγ
  rw [h1, h1, h1, h2.isGluingSign_iff]

end Equivariance

end MonopoleFloer
