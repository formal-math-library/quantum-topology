/-
Witnesses of sufficient largeness: discs, copies of the boundary and closed surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.SufficientlyLarge
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Injective

/-!
# Witnesses of sufficient largeness

The three sources of incompressible surfaces of the criterion, read as witnesses: a disc whose rim
is essential in the boundary, a component of a parallel copy of a π₁-injective boundary, and a
component of a surface without boundary.

## Main results

* `Manifold3.isWitness_range_of_disc`, `Manifold3.exists_isWitness_of_pi1Injective_boundary`,
  `Manifold3.isWitness_connectedComponentIn`.
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- A disc of the other part of the library with two sides and rim essential in the boundary is not isotopic
into the boundary. -/
theorem not_isIsotopicIntoBoundary_range (hM : TopManifold.IsTopologicalManifold 3 M)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hφ : IsEmbedding φ)
    (hbd : ∀ p, hφ.toHomeomorph p ∈ TopManifold.boundary 2 (range φ) ↔
      ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.manifoldBoundary 3 M))
    (hR : ∀ z, (R z : M) = φ ⟨z, sphere_subset_closedBall z.2⟩) (hRn : ¬ R.Nullhomotopic) :
    ¬ IsIsotopicIntoBoundary (range φ) := by
  intro h
  let e := Complex.closedBallHomeomorphEuclidean
  let r : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun u => ⟨e (Circle.toClosedBall u), mem_sphere_zero_iff_norm.2 <| by
      rw [Complex.norm_closedBallHomeomorphEuclidean]
      exact Circle.norm_coe u⟩, by fun_prop⟩
  let r' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun z => ⟨(e.symm ⟨z, sphere_subset_closedBall z.2⟩ : ℂ), mem_sphere_zero_iff_norm.2 <| by
      rw [← Complex.norm_closedBallHomeomorphEuclidean, e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 z.2⟩, by fun_prop⟩
  have hrr : r.comp r' = ContinuousMap.id _ := ContinuousMap.ext fun z => Subtype.ext <| by
    show (e (e.symm ⟨z, sphere_subset_closedBall z.2⟩) : EuclideanSpace ℝ (Fin 2)) = z
    rw [e.apply_symm_apply]
  let j : C(Canon.manifoldBoundary 3 M, TopManifold.boundary 3 M) :=
    ⟨inclusion hM.boundary_eq_other.ge, continuous_inclusion _⟩
  have hn := h.nullhomotopic (B := TopManifold.boundary 3 M) rfl
    ⟨fun z => hφ.toHomeomorph (e z), by fun_prop⟩
    (fun u => (hbd _).2 <| by
      rw [Complex.norm_closedBallHomeomorphEuclidean]
      exact Circle.norm_coe u)
    (j.comp (R.comp r)) (fun u => hR (r u))
  refine hRn ?_
  have h' := (hn.comp_left r').comp_right
    (⟨inclusion hM.boundary_eq_other.le, continuous_inclusion _⟩ :
      C(TopManifold.boundary 3 M, Canon.manifoldBoundary 3 M))
  convert h' using 1
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  show (R z : M) = R (r (r' z))
  rw [show r (r' z) = z from DFunLike.congr_fun hrr z]

/-- A two-sided disc whose rim is essential in the boundary witnesses sufficient largeness. -/
theorem isWitness_range_of_disc (hM : TopManifold.IsTopologicalManifold 3 M)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M} (hφ : IsEmbedding φ)
    (h2 : Canon.IsTwoSided (range φ))
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.manifoldBoundary 3 M))
    (hR : ∀ z, (R z : M) = φ ⟨z, sphere_subset_closedBall z.2⟩) (hRn : ¬ R.Nullhomotopic) :
    IsSufficientlyLarge.IsWitness (range φ) := by
  have := hM.t2Space
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  set D := range φ
  let e : B ≃ₜ D := hφ.toHomeomorph
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace B := (convex_closedBall
    (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := e.symm.contractibleSpace
  have hK : IsCompact D := isCompact_range hφ.continuous
  have hc : IsConnected D := isConnected_range hφ.continuous
  have hsurf : Canon.IsTopologicalManifoldWithBoundary 2 D :=
    Canon.isTopologicalManifoldWithBoundary_closedBall.of_homeomorph e
  have hbd : ∀ p : B, e p ∈ Canon.manifoldBoundary 2 D ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun p => by
      rw [← Canon.image_manifoldBoundary e, e.injective.mem_set_image]
      exact Canon.mem_manifoldBoundary_closedBall_iff
  have hiso := not_isIsotopicIntoBoundary_range hM hφ
    (fun p => by rw [TopManifold.boundary_eq_other_of_other hsurf]; exact hbd p) R hR hRn
  have hne : (Canon.manifoldBoundary 2 D).Nonempty :=
    ⟨e ⟨EuclideanSpace.single 0 1, by simp [B]⟩, (hbd _).2 (by simp)⟩
  have hnoclosed : ∀ {Y : Type} [TopologicalSpace Y],
      Canon.manifoldBoundary 2 Y = ∅ → IsEmpty (D ≃ₜ Y) :=
    fun {Y} _ hY => ⟨fun f => hne.ne_empty (by
      rw [← Canon.image_manifoldBoundary f.symm, hY, image_empty])⟩
  have hcomp := fun x hx => Canon.connectedComponentIn_eq_self hc.isPreconnected (x := x) hx
  have hprop : Canon.IsProperlyEmbeddedSurface D :=
    ⟨hK.isClosed, hsurf, h2.isLocallyBicollared.image_manifoldBoundary_eq hsurf,
      h2.isLocallyBicollared⟩
  refine IsSufficientlyLarge.isWitness_of_other hM hK hc h2
    ⟨hprop, Canon.IsPi1Injective.of_simplyConnected, fun x hx => ?_, fun x hx => ?_,
      fun x hx _ hp => hiso ?_⟩ ⟨hprop, fun a b ha hb α _ _ => ?_⟩ fun _ => hiso
  · rw [hcomp x hx]
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact hnoclosed
      (Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace)
  · rw [hcomp x hx]
    exact hnoclosed (Canon.manifoldBoundary_eq_empty_iff.2
      Canon.RealProjectivePlane.isClosedTopologicalManifold.interior_eq_univ)
  · rw [hcomp x hx] at hp
    exact hp.isIsotopicIntoBoundary hM hsurf
  · obtain ⟨p, rfl⟩ := e.surjective a
    obtain ⟨q, rfl⟩ := e.surjective b
    rw [hbd] at ha hb
    have hsph := isPathConnected_sphere (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
    obtain ⟨w, hw⟩ := hsph.joinedIn p (mem_sphere_zero_iff_norm.2 ha) q
      (mem_sphere_zero_iff_norm.2 hb)
    let w' : Path p q :=
      { toFun := fun t => ⟨w t, sphere_subset_closedBall (hw t)⟩
        source' := Subtype.ext w.source
        target' := Subtype.ext w.target }
    exact ⟨w'.map e.continuous, fun t => (hbd _).2 (mem_sphere_zero_iff_norm.1 (hw t)),
      SimplyConnectedSpace.paths_homotopic _ _⟩

/-- A component of a compact two-sided surface without boundary that is injective on fundamental
groups, and neither a sphere nor a projective plane, witnesses sufficient largeness. -/
theorem isWitness_connectedComponentIn (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hK : IsCompact S) (h2 : Canon.IsTwoSided S)
    (hS : Canon.IsTopologicalManifoldWithBoundary 2 S) (hbd : Canon.manifoldBoundary 2 S = ∅)
    (hinj : Canon.IsPi1Injective S) {x : M} (hx : x ∈ S)
    (hsph : IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hplane : IsEmpty (connectedComponentIn S x ≃ₜ Canon.RealProjectivePlane)) :
    IsSufficientlyLarge.IsWitness (connectedComponentIn S x) := by
  have := hM.t2Space
  set C := connectedComponentIn S x
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have := hS.locallyPathConnectedSpace
  have hopen : IsOpen (Subtype.val ⁻¹' C : Set S) := by
    show IsOpen (Subtype.val ⁻¹' connectedComponentIn S x : Set S)
    rw [connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  have hi : IsOpenEmbedding (inclusion hCS) := ⟨.inclusion _, by rwa [range_inclusion]⟩
  have hC := hS.of_isOpenEmbedding hi
  have hCbd : Canon.manifoldBoundary 2 C = ∅ := eq_empty_of_forall_notMem fun y hy =>
    (hbd.subset ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hi y).2 hy)).elim
  have h2C := h2.of_isOpen_preimage hCS hopen
  have hCK : IsCompact C := by
    have := hK.isClosed.isClosedMap_subtype_val _ (isClosed_connectedComponent (x := (⟨x, hx⟩ : S)))
    rw [← connectedComponentIn_eq_image hx] at this
    exact hK.of_isClosed_subset this hCS
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hx
  have hprop : Canon.IsProperlyEmbeddedSurface C :=
    ⟨hCK.isClosed, hC, h2C.isLocallyBicollared.image_manifoldBoundary_eq hC,
      h2C.isLocallyBicollared⟩
  have hcomp := fun y hy => Canon.connectedComponentIn_eq_self hCc.isPreconnected (x := y) hy
  have hnodisc : IsEmpty (C ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun f => (hCbd.subset (show f.symm ⟨EuclideanSpace.single 0 1, by simp⟩ ∈ _ from
      (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff f.toOpenPartialHomeomorph
        (mem_univ _)).2 (Canon.mem_manifoldBoundary_closedBall_iff.2 (by simp)))).elim⟩
  refine IsSufficientlyLarge.isWitness_of_other hM hCK hCc h2C
    ⟨hprop, hinj.connectedComponentIn x, fun y hy => ?_, fun y hy => ?_, fun y hy hd _ => ?_⟩
    (Canon.IsBoundaryIncompressible.of_manifoldBoundary_eq_empty hprop hCbd)
    fun ⟨f⟩ _ => hnodisc.false (f.trans Complex.closedBallHomeomorphEuclidean)
  · rw [hcomp y hy]
    exact hsph
  · rw [hcomp y hy]
    exact hplane
  · rw [hcomp y hy] at hd
    exact hnodisc.false hd.some

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- A manifold with non-empty π₁-injective boundary without spheres has a witness, a component of
a parallel copy of the boundary. -/
theorem exists_isWitness_of_pi1Injective_boundary (hor : Canon.IsOrientableManifold 3 X)
    (hb : (Canon.manifoldBoundary 3 X).Nonempty)
    (hsphere : ∀ x ∈ Canon.manifoldBoundary 3 X,
      IsEmpty (connectedComponentIn (Canon.manifoldBoundary 3 X) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 X)) :
    ∃ S : Set X, IsSufficientlyLarge.IsWitness S := by
  have := hor.1.t2Space
  obtain ⟨push, hemb, hid, h2, hprop, hbd, -, -⟩ := Canon.exists_push (M := X)
  obtain ⟨a, ha⟩ := hb
  let T := Canon.manifoldBoundary 3 X
  let e := hemb.homeomorphImage T
  have hcomp : connectedComponentIn (push '' T) (push a) = push '' connectedComponentIn T a := by
    have h : e '' connectedComponent ⟨a, ha⟩ = connectedComponent (e ⟨a, ha⟩) := by
      rw [← connectedComponentIn_univ, ← connectedComponentIn_univ,
        e.image_connectedComponentIn (mem_univ _), image_univ, e.range_coe]
    rw [connectedComponentIn_eq_image (show push a ∈ push '' T from ⟨a, ha, rfl⟩),
      connectedComponentIn_eq_image ha, image_image,
      show (⟨push a, _⟩ : ↥(push '' T)) = e ⟨a, ha⟩ from rfl, ← h, image_image]
    rfl
  refine ⟨_, isWitness_connectedComponentIn (TopManifold.IsTopologicalManifold.ofOther hor.1)
    (Canon.isClosed_manifoldBoundary.isCompact.image push.continuous) h2 hprop.isSurface hbd
    (hinj.image_of_homotopic hemb hid) (x := push a) ⟨a, ha, rfl⟩ ?_ ?_⟩
  · rw [hcomp]
    exact ⟨fun f => (hsphere a ha).false ((hemb.homeomorphImage _).trans f)⟩
  · have := hprop.isSurface.locallyPathConnectedSpace
    have hCS : connectedComponentIn (push '' T) (push a) ⊆ push '' T :=
      connectedComponentIn_subset _ _
    have hopen : IsOpen (Subtype.val ⁻¹' connectedComponentIn (push '' T) (push a) :
        Set ↥(push '' T)) := by
      rw [connectedComponentIn_eq_image (show push a ∈ push '' T from ⟨a, ha, rfl⟩),
        preimage_image_eq _ Subtype.val_injective]
      exact isOpen_connectedComponent
    exact (h2.of_isOpen_preimage hCS hopen).isEmpty_homeomorph_projectivePlane
      (hprop.isSurface.of_isOpenEmbedding (f := inclusion hCS)
        ⟨.inclusion hCS, by rwa [range_inclusion hCS]⟩) hor

end Manifold3
