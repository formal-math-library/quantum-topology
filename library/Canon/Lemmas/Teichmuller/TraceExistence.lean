/-
Hyperbolic structures with given shear coordinates for which closed curves have traces.
-/
import Canon.Lemmas.Links2.Hyperbolic.TangentLift
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherNotions.ClassicalTrace.Components
import Canon.Lemmas.QuantumTrace.Components.Smooth
import Canon.Lemmas.Surface.NormalRealisation.Exists
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.Lemmas.Teichmuller.SmoothDevelopment
import Canon.Lemmas.Teichmuller.UniversalCover
import Canon.Teichmuller.ClassicalTrace

/-!
# Traces of closed curves for given shear coordinates

Let a smooth oriented surface without boundary have a smooth ideal triangulation.  For all positive
numbers on the edges and every smooth immersed closed curve, the component of the surface that
contains the curve has a hyperbolic structure with these numbers as shear coordinates, for which the
holonomy along the curve has a canonical lift to `SL(2, ℝ)`.

## Main statements

* `Teichmuller.exists_isTraceAlong`: for a hyperbolic structure that is compatible with the smooth
  structure of the surface, every smooth immersed closed curve has a trace.
* `Teichmuller.exists_smooth_isShearCoordinates`: a connected surface has a compatible hyperbolic
  structure with given shear coordinates.
* `Teichmuller.exists_isShearOnComponent_isTraceAlong`: the structure on the component of a closed
  curve, and the trace of the curve.
-/

open UpperHalfPlane Topology Surface Set Filter
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace Teichmuller

attribute [local instance] isManifold_real

universe u

section Trace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type*} [TopologicalSpace X] {π : X → S} {dev : X → ℍ}

/-- Let the local inverses of a developing map, followed by the projection, be local diffeomorphisms
to the surface.  Then the holonomy along every smooth immersed closed curve that meets the image of
the projection has a canonical lift to `SL(2, ℝ)`, and the curve has a trace. -/
theorem exists_isTraceAlong (hdev : IsDevelopment π dev)
    (hψ : ∀ a, ∃ ψ : ℍ → S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (dev a) ∧
      ∀ᶠ b in 𝓝 a, ψ (dev b) = π b)
    {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0) {a : X} (ha : π a = γ 0) :
    ∃ v, IsClassicalTrace.IsTraceAlong π dev γ v := by
  obtain ⟨κ, ⟨-, hκ⟩, -⟩ := hdev.1.existsUnique_continuousMap_lifts ⟨γ, hγ.continuous⟩ 0 a ha
  have hc : ∀ t, π (κ t) = γ t := congrFun hκ
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t => dev (κ t) := fun t => by
    obtain ⟨ψ, hψs, hψπ⟩ := hψ (κ t)
    refine (hψs.contMDiffAt_comp_iff_left
      (f := fun t => dev (κ t)) (hdev.2.1.comp κ.continuous).continuousAt).1 ?_
    refine hγ.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [κ.continuous.continuousAt.eventually hψπ] with u hu
    exact hu.trans (hc u)
  have hs' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t => (dev (κ t) : ℂ) :=
    isLocalDiffeomorph_coe.contMDiff.comp hs
  have hreg : ∀ t, deriv (fun s => (dev (κ s) : ℂ)) t ≠ 0 := fun t h0 => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => dev (κ t)) t :=
      hs.mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => dev (κ t)) t = 0 := by
      refine ContinuousLinearMap.ext fun v =>
        ((isLocalDiffeomorph_coe (dev (κ t))).bijective_mfderiv (by simp)).1 ?_
      rw [← mfderiv_comp_apply t
        ((isLocalDiffeomorph_coe (dev (κ t))).contMDiffAt.mdifferentiableAt (by simp)) hd,
        mfderiv_eq_fderiv]
      refine Eq.trans ?_ (map_zero _).symm
      refine (DFunLike.congr_fun (f := fderiv ℝ (fun s => (dev (κ s) : ℂ)) t) (g := 0) ?_ v)
      rw [← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
    obtain ⟨ψ, hψs, hψπ⟩ := hψ (κ t)
    have he : γ =ᶠ[𝓝 t] ψ ∘ fun t => dev (κ t) := by
      filter_upwards [κ.continuous.continuousAt.eventually hψπ] with u hu
      exact ((hu.trans (hc u)).symm)
    refine himm t ?_
    rw [he.mfderiv_eq, mfderiv_comp t (hψs.contMDiffAt.mdifferentiableAt (by simp)) hd, h1]
    exact ContinuousLinearMap.comp_zero _
  obtain ⟨M, hM⟩ := exists_isTangentLift (hs'.contDiff.of_le (by simp)) hreg
  exact ⟨_, M, ⟨hdev, hper, κ, κ.continuous, hc, hs'.contDiff.of_le (by simp), hreg, hM⟩, rfl⟩

end Trace

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] {F E : Type*}
  {o : Manifold.Orientation (𝓡∂ 2) S} {T : IdealTriangulation S F E}

/-- A connected surface without boundary, with a smooth ideal triangulation and a positive number on
every edge, has a hyperbolic structure on its universal covering space with these numbers as shear
coordinates, whose local inverses of the developing map, followed by the projection, are local
diffeomorphisms. -/
theorem exists_smooth_isShearCoordinates [ConnectedSpace S] (hT : T.IsSmooth (𝓡∂ 2) o)
    {x : E → ℝ} (hx : ∀ e, 0 < x e) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ),
      IsDevelopment π dev ∧ IsShearCoordinates T π dev x ∧
      ∀ a, ∃ ψ : ℍ → S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (dev a) ∧
        ∀ᶠ b in 𝓝 a, ψ (dev b) = π b := by
  have := T.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨X, _, _, π, hπ, e, he⟩ := exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
    (G := (FundamentalGroup S s₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup S s₀)).toMonoidHom
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) S)
  have : SimplyConnectedSpace X := hπ.simplyConnectedSpace_of_bijective e
    (he ▸ (MulEquiv.opOp (FundamentalGroup S s₀)).bijective)
  have := T.locallyPathConnectedSpace_of_isCoveringMap hπ.isCoveringMap
  obtain ⟨X₀, _, π₀, dev₀, hdev₀, hsurj₀, h1, h2, hψ⟩ := exists_smooth_developedFaces hT hx
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  obtain ⟨e₀, he₀⟩ := hsurj₀ (π a₀)
  obtain ⟨q, ⟨-, hq⟩, -⟩ := hdev₀.1.existsUnique_continuousMap_lifts
    ⟨π, hπ.toIsQuotientMap.continuous⟩ a₀ e₀ he₀
  refine ⟨X, inferInstance, π, _, hdev₀.comp_continuousMap hπ q fun c => congrFun hq c,
    isShearCoordinates_comp_of_developedFaces hπ.isCoveringMap hπ.toIsQuotientMap.surjective
      hdev₀.2.1 hdev₀.2.2.1 hx (fun e he => absurd he (T.not_isBoundaryEdge_of_boundaryless e))
      h1 h2 q fun c => congrFun hq c, fun a => ?_⟩
  obtain ⟨ψ, hψs, hψπ⟩ := hψ (q a)
  refine ⟨ψ, hψs, ?_⟩
  filter_upwards [q.continuous.continuousAt.eventually hψπ] with b hb
  exact hb.trans (congrFun hq b)

/-- **Every closed curve has a trace for given shear coordinates.**  Let a smooth surface without
boundary have a smooth ideal triangulation, let `x` attach a positive number to every edge and let
`γ` be a smooth immersed closed curve.  Some hyperbolic structure on the component of `γ` has the
shear coordinates `x`, and `γ` has a trace for it. -/
theorem exists_isShearOnComponent_isTraceAlong [Fintype F] [Fintype E] (hT : T.IsSmooth (𝓡∂ 2) o)
    {x : E → ℝ} (hx : ∀ e, 0 < x e) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hper : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ) (v : ℝ),
      IsClassicalTrace.IsShearOnComponent T π dev x ∧
        IsClassicalTrace.IsTraceAlong π dev γ v := by
  have := T.locallyPathConnectedSpace
  let V : TopologicalSpace.Opens S := ⟨connectedComponent (γ 0), isOpen_connectedComponent⟩
  have hV : IsClopen (V : Set S) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have : ConnectedSpace V := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨X, _, π, dev, hdev, hsh, hψ⟩ := exists_smooth_isShearCoordinates
    (hT.of_isRestriction (T.isRestriction_restrictClopen hV)) (x := fun e => x e) fun e => hx e
  have hj : IsOpenEmbedding (Subtype.val : V → S) := V.isOpenEmbedding'
  have hdev' : IsDevelopment (Subtype.val ∘ π) dev :=
    FurtherNotions.ClassicalTrace.isDevelopment_comp hj (by simpa using hV.1) hdev
  obtain ⟨a, ha⟩ := hsh.1.2.2 ⟨γ 0, mem_connectedComponent⟩
  obtain ⟨v, hv⟩ := exists_isTraceAlong hdev' (fun a => by
    obtain ⟨ψ, hψs, hψπ⟩ := hψ a
    exact ⟨Subtype.val ∘ ψ, hψs.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val V _),
      hψπ.mono fun b hb => congrArg Subtype.val hb⟩) hγ hper himm (a := a) (congrArg Subtype.val ha)
  exact ⟨X, inferInstance, _, dev, v, ⟨hx, V, hV, fun a => (π a).2, hsh⟩, hv⟩

end Teichmuller
