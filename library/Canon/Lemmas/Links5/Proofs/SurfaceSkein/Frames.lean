/-
Positive frames along maps to a thickened surface.
-/
import Canon.Bridge.Proofs.CGP.Graph.Frame
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Positive frames along maps to a thickened surface

Vectors along a map to `M × ℝ`, for an oriented surface `M`, form a positive frame at an open set of
parameters, and two independent smooth vectors are part of a smooth positive frame near every
parameter.

## Main results

* `Links5.SurfaceSkein.eventually_det3_pos`: being a positive frame is an open condition.
* `Links5.SurfaceSkein.exists_positive_near`: positive frames near a parameter.

This file contains auxiliary lemmas only.
-/

open Set Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Links5.SurfaceSkein

open RibbonGraphB (det3 cross3 IsOrientedAtlas liftPlane)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Vectors along a map to `M × ℝ` are smooth when their parts are. -/
theorem contMDiffAt_tangent_prod {γ : P → M × ℝ} {v : P → (ℝ × ℝ) × ℝ} {p : P}
    (h₁ : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q => (⟨(γ q).1, (v q).1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) p)
    (h₂ : ContDiffAt ℝ ∞ (fun q => (γ q).2) p) (h₃ : ContDiffAt ℝ ∞ (fun q => (v q).2) p) :
    ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
      (fun q => (⟨γ q, v q⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p := by
  have hline : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, ℝ).tangent ∞
      (fun q => (⟨(γ q).2, (v q).2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) p := by
    rw [contMDiffAt_totalSpace]
    refine ⟨h₂.contMDiffAt, ?_⟩
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    simpa [chartAt_self_eq] using h₃.contMDiffAt
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).contMDiffAt.comp p (h₁.prodMk hline)

/-- A vector at a point of a surface extends to a smooth vector field near the point. -/
theorem exists_field_apply_eq (x : M) (f : ℝ × ℝ) : ∃ V : M → ℝ × ℝ, V x = f ∧ ∀ᶠ y in 𝓝 x,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) y := by
  obtain ⟨s, hs, h⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
    (V := (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _)) (x₀ := x) f
  exact ⟨_, FiberBundle.extend_apply_self (F := ℝ × ℝ)
    (E := (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _)) f,
    (eventually_mem_nhds_iff.2 hs).mono fun y hy => h.contMDiffAt hy⟩

/-- A vector field near a point of a surface gives vectors along a map to `M × ℝ`. -/
theorem eventually_contMDiffAt_extension {γ : P → M × ℝ} {p : P}
    (hγ : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ γ q) {V : M → ℝ × ℝ}
    (hV : ∀ᶠ y in 𝓝 (γ p).1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) y) (h : ℝ) :
    ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
      (fun q => (⟨γ q, (V (γ q).1, h)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) q := by
  filter_upwards [hγ, (continuousAt_fst.comp hγ.self_of_nhds.continuousAt).eventually hV]
    with q hq hq'
  exact contMDiffAt_tangent_prod (hq'.comp q (contMDiffAt_fst.comp q hq))
    (contMDiffAt_snd.comp q hq).contDiffAt contDiffAt_const

end Smooth

variable [IsOrientedAtlas M]

section Open

variable {P : Type*} [TopologicalSpace P]

/-- **Being a positive frame is an open condition** on vectors along a map. -/
theorem eventually_det3_pos {γ : P → M × ℝ} {a b c : P → (ℝ × ℝ) × ℝ} {p₀ : P}
    (ha : ContinuousAt
      (fun p => (⟨γ p, a p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p₀)
    (hb : ContinuousAt
      (fun p => (⟨γ p, b p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p₀)
    (hc : ContinuousAt
      (fun p => (⟨γ p, c p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p₀)
    (h : 0 < det3 (triple (a p₀)) (triple (b p₀)) (triple (c p₀))) :
    ∀ᶠ p in 𝓝 p₀, 0 < det3 (triple (a p)) (triple (b p)) (triple (c p)) := by
  have hγ : ContinuousAt γ p₀ :=
    (FiberBundle.continuous_proj _ (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M := M × ℝ))
      |>.continuousAt).comp ha
  set τ := trivializationAt ((ℝ × ℝ) × ℝ) (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M := M × ℝ))
    (γ p₀) with hτ
  have hcoord : ∀ {v : P → (ℝ × ℝ) × ℝ}, ContinuousAt
      (fun p => (⟨γ p, v p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p₀ →
      ContinuousAt (fun p => triple (τ ⟨γ p, v p⟩).2) p₀ := fun {v} hv => by
    have h1 : ContinuousAt τ ⟨γ p₀, v p₀⟩ := τ.continuousAt (by
      rw [τ.mem_source]
      exact FiberBundle.mem_baseSet_trivializationAt' (γ p₀))
    exact triple.continuous.continuousAt.comp (h1.comp (f := fun p =>
      (⟨γ p, v p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) hv).snd
  have key : ∀ᶠ p in 𝓝 p₀, ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, 0 < L.det ∧ ∀ v : (ℝ × ℝ) × ℝ,
      triple (τ ⟨γ p, v⟩).2 = liftPlane L (triple v) := by
    filter_upwards [(continuous_fst.continuousAt.comp hγ).preimage_mem_nhds
      (chart_source_mem_nhds (ℝ × ℝ) (γ p₀).1)] with p hp
    exact ⟨_, RibbonGraphB.det_tangentCoordChange_self_pos rfl hp, fun v =>
      RibbonGraphB.tangentCoordChange_space (p := γ p) (q := γ p₀) (z := γ p)
        (mem_chart_source _ _) hp (triple v)⟩
  have hdet : ContinuousAt (fun p => det3 (triple (τ ⟨γ p, a p⟩).2) (triple (τ ⟨γ p, b p⟩).2)
      (triple (τ ⟨γ p, c p⟩).2)) p₀ := by
    have := hcoord ha
    have := hcoord hb
    have := hcoord hc
    unfold det3
    fun_prop
  obtain ⟨L, hL, hL'⟩ := key.self_of_nhds
  have h0 : 0 < det3 (triple (τ ⟨γ p₀, a p₀⟩).2) (triple (τ ⟨γ p₀, b p₀⟩).2)
      (triple (τ ⟨γ p₀, c p₀⟩).2) := by
    rw [hL', hL', hL', RibbonGraphB.det3_liftPlane]
    exact mul_pos hL h
  filter_upwards [key, hdet.eventually (lt_mem_nhds h0)] with p ⟨L, hL, hL'⟩ hp
  rw [hL', hL', hL', RibbonGraphB.det3_liftPlane] at hp
  exact pos_of_mul_pos_right hp hL.le

end Open

/-- **Two independent smooth vectors along a map are part of a smooth positive frame** near every
parameter. -/
theorem exists_positive_near {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : P → M × ℝ} {a c : P → (ℝ × ℝ) × ℝ} {p : P}
    (hγ : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ γ q)
    (ha : ContinuousAt
      (fun p => (⟨γ p, a p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p)
    (hc : ContinuousAt
      (fun p => (⟨γ p, c p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) p)
    (h : LinearIndependent ℝ ![triple (a p), triple (c p)]) :
    ∃ v : P → (ℝ × ℝ) × ℝ,
      (∀ᶠ q in 𝓝 p, 0 < det3 (triple (a q)) (triple (v q)) (triple (c q))) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, P) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
        (fun q => (⟨γ q, v q⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) q := by
  set n := triple.symm (cross3 (triple (c p)) (triple (a p))) with hn
  obtain ⟨V, hVp, hV⟩ := exists_field_apply_eq (γ p).1 n.1
  have hs := eventually_contMDiffAt_extension hγ hV n.2
  refine ⟨fun q => (V (γ q).1, n.2), eventually_det3_pos ha hs.self_of_nhds.continuousAt hc ?_, hs⟩
  rw [hVp, Prod.mk.eta, hn, triple.apply_symm_apply]
  exact RibbonGraphB.det3_cross3_middle_pos h

end Links5.SurfaceSkein

end
