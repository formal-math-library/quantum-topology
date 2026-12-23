/-
A smooth model of a band between two connected fibres.
-/
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Component
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition

/-!
# A smooth model of a band

A compact topological 3-manifold, orientable or not, is homeomorphic to a smooth one over the
half-space.  A connected band between regular fibres of a map to the circle of an irreducible
3-manifold is irreducible, if the fibres over its ends are connected, inject on fundamental groups
into the manifold and are not spheres: an end in a ball would be a closed surface with trivial
fundamental group.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_halfSpaceModel`
* `Circle.isIrreducible_band`
-/

open Set Topology Metric Real Function
open scoped unitInterval Manifold ContDiff

/-- A compact 3-manifold with boundary is homeomorphic to a smooth manifold over the half-space. -/
theorem Canon.IsTopologicalManifoldWithBoundary.exists_halfSpaceModel {W : Type*}
    [TopologicalSpace W] [CompactSpace W] (hW : Canon.IsTopologicalManifoldWithBoundary 3 W) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X),
      Nonempty (W ≃ₜ X) := by
  obtain ⟨P, _, _, _, _, _, h, hh, -, e, -⟩ := KneserMilnor.exists_compactSideModel hW
  obtain ⟨cs, hX, -⟩ := hh.exists_sideManifold
  exact ⟨{x // 0 ≤ h x}, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 hh.isCompact, cs, hX, ⟨e⟩⟩

namespace Circle

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {F : C(M, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
  (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)

include hF hab hb hreg in
/-- **A band between connected fibres of an irreducible manifold is irreducible**, if they inject
on fundamental groups into the manifold and none is a sphere. -/
theorem isIrreducible_band (hM : Manifold3.IsIrreducible M)
    (hW : IsConnected (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)))
    (hconn : ∀ c, c = a ∨ c = b → IsPreconnected (F ⁻¹' {Circle.exp (2 * π * c)}))
    (hinj : ∀ c, c = a ∨ c = b → ∀ x : ↥(F ⁻¹' {Circle.exp (2 * π * c)}),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), M)) x))
    (hsph : ∀ c, c = a ∨ c = b →
      IsEmpty (↥(F ⁻¹' {Circle.exp (2 * π * c)}) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Manifold3.IsIrreducible ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) := by
  obtain ⟨⟨y, hy⟩, hWp⟩ := hW
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  have hcy : connectedComponentIn W y = W := hWp.connectedComponentIn hy
  have hEW : ∀ c, c = a ∨ c = b →
      connectedComponentIn W y ∩ F ⁻¹' {Circle.exp (2 * π * c)} =
        F ⁻¹' {Circle.exp (2 * π * c)} := fun c hc => by
    rw [hcy]
    exact inter_eq_right.2 fun x hx =>
      ⟨c, by rcases hc with rfl | rfl <;> constructor <;> linarith, hx.symm⟩
  have h := isIrreducible_component_of_not_subset_ball hF hab hb hreg hy hM
    (fun c hc => (hEW c hc).symm ▸ hconn c hc) fun c hc f hf z hz hsub => ?_
  · rw [hcy] at h
    exact h.toManifold3
  rw [hEW c hc] at hz hsub
  have hS := isSmoothTwoSidedSurface_fibre hF _ (hreg c hc)
  set E := F ⁻¹' {Circle.exp (2 * π * c)}
  have hM3 : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have := hM3.secondCountable
  have hE2 := hS.isTopologicalManifoldWithBoundary
  -- the end misses the boundary
  have hint : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} ⊆ Canon.manifoldInterior 3 M := by
    classical
    let F' : EuclideanSpace ℝ (Fin 3) → M := fun v =>
      if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, hv⟩ else z
    have hF' : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F' p = f p := fun p =>
      dif_pos p.2
    have hc' : ContinuousOn F' (ball 0 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact hf.continuous.congr fun p => (hF' p).symm
    refine fun w ⟨p, hp, hpw⟩ => (Canon.isOpen_image_and_subset_manifoldInterior hM3 isOpen_ball
      hc' fun v hv u hu h => ?_).2 ⟨p, mem_ball_zero_iff.2 hp, (hF' p).trans hpw⟩
    rw [hF' ⟨v, ball_subset_closedBall hv⟩, hF' ⟨u, ball_subset_closedBall hu⟩] at h
    exact congrArg Subtype.val (hf.injective h)
  have hEb : Canon.manifoldBoundary 2 ↥E = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
    (hS.mem_boundary_iff x).1 hx (hint (hsub x.2))
  have : SimplyConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    inferInstance
  have : SimplyConnectedSpace (range f) :=
    hf.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : CompactSpace ↥E := isCompact_iff_compactSpace.1 hS.1.isCompact
  have : ConnectedSpace ↥E := isConnected_iff_connectedSpace.1 ⟨⟨z, hz⟩, hconn c hc⟩
  have := hE2.locallyPathConnectedSpace
  have : PathConnectedSpace ↥E := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := subsingleton_fundamentalGroup_of_subset (hsub.trans (image_subset_range _ _)) ⟨z, hz⟩
    (hinj c hc ⟨z, hz⟩)
  have hhom : Canon.homTwoCard ↥E = 1 := by
    rw [Canon.homTwoCard_eq (⟨z, hz⟩ : ↥E), Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun φ ψ => MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one, map_one]⟩, ⟨1⟩⟩
  obtain ⟨e⟩ := Canon.nonempty_homeomorph_sphere_of_homTwoCard_eq_one hE2 hEb hhom
  exact (hsph c hc).false e

end Circle
