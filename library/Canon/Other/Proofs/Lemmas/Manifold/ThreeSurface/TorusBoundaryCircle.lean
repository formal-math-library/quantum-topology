import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Mathlib.Topology.TietzeExtension

/-!
# Boundary curves of surfaces in irreducible manifolds with torus boundary

A simple closed curve of the torus with trivial class bounds a disc. With the theorem on boundary
circles this shows that on a torus boundary an incompressible surface, no component of which is
boundary parallel, meets the boundary in essential curves only.

## Main results

* `boundsDiscIn_univ_range_of_curveClass_eq_one`: a null-homotopic curve bounds a disc.
* `IsSmoothTwoSidedSurface.curveClass_ne_one`: the curves of the surface in the boundary are
  essential.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

/-- A simple closed curve of trivial class on a space homeomorphic to the torus bounds an embedded
disc there. -/
theorem boundsDiscIn_univ_range_of_curveClass_eq_one {T : Type*} [TopologicalSpace T]
    (φ : T ≃ₜ Torus) (c : C(Circle, T)) (hc : Function.Injective c) (h1 : curveClass c = 1) :
    BoundsDiscIn univ (range c) := by
  have hnull : IsNullHomologousCurve c := by
    show Additive.ofMul (Abelianization.of (curveClass c)) = 0
    exact congrArg Additive.ofMul ((congrArg Abelianization.of h1).trans (map_one _))
  obtain ⟨l₁, hl₁⟩ := exists_lift_of_isNullHomologousCurve hnull
    (ContinuousMap.fst.comp (φ : C(T, Torus)))
  obtain ⟨l₂, hl₂⟩ := exists_lift_of_isNullHomologousCurve hnull
    (ContinuousMap.snd.comp (φ : C(T, Torus)))
  have hi : IsClosedEmbedding circleToDisc :=
    continuous_circleToDisc.isClosedEmbedding injective_circleToDisc
  obtain ⟨L₁, hL₁⟩ := l₁.exists_extension' hi
  obtain ⟨L₂, hL₂⟩ := l₂.exists_extension' hi
  let f : C(planeDisc, Circle × Circle) :=
    ⟨fun p => (Circle.exp (L₁ p), Circle.exp (L₂ p)), by fun_prop⟩
  have hf : f ∘ circleToDisc = φ ∘ c := funext fun u => Prod.ext
    ((congrArg Circle.exp (congrFun hL₁ u)).trans (hl₁ u))
    ((congrArg Circle.exp (congrFun hL₂ u)).trans (hl₂ u))
  have hinj : InjOn f {p | ‖p.1‖ = 1} := by
    rw [← range_circleToDisc]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ h
    refine congrArg circleToDisc (hc (φ.injective ?_))
    have hu := congrFun hf u
    have hv := congrFun hf v
    exact hu.symm.trans (h.trans hv)
  obtain ⟨F, hF, -, hFr⟩ := boundsDiscIn_univ_torus f hinj
  refine ⟨φ.symm ∘ F, φ.symm.isEmbedding.comp hF, subset_univ _, ?_⟩
  rw [image_comp, hFr, ← range_circleToDisc, ← range_comp f, hf, range_comp φ,
    image_image]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A circle embedded in the trace of a smooth two-sided surface on the boundary is a whole
component of the trace. -/
theorem IsSmoothTwoSidedSurface.range_eq_connectedComponentIn (hS : IsSmoothTwoSidedSurface S)
    (c : C(Circle, manifoldBoundary 3 M)) (hc : Function.Injective c)
    (hcS : ∀ u, (c u : M) ∈ S) :
    range c = connectedComponentIn (Subtype.val ⁻¹' S) (c 1) := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  have hK : HasArcs K := hS.isProperlyEmbeddedSurface.hasArcs_preimage_boundary
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let c' : Circle → K := fun u => ⟨c u, hcS u⟩
  have hc' : Continuous c' := c.continuous.subtype_mk _
  have hopen : IsOpen (range c') := by
    have : range c' = ⋃ a : ℝ, (c' ∘ Circle.exp) '' Ioo a (a + 2 * Real.pi) := by
      refine Subset.antisymm ?_ (iUnion_subset fun a => by
        rintro _ ⟨t, -, rfl⟩; exact mem_range_self _)
      rintro _ ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact mem_iUnion.2 ⟨t - Real.pi, t, ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩, rfl⟩
    rw [this]
    refine isOpen_iUnion fun a => hK.isOpen_image isOpen_Ioo
      (hc'.comp Circle.exp.continuous).continuousOn fun s hs t ht h => ?_
    have h' : c (Circle.exp s) = c (Circle.exp t) := congrArg Subtype.val h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hc h')
    have hm0 : m = 0 := by
      have h2 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
        constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, Real.pi_pos]
      have h3 : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
      omega
    simpa [hm0] using hm
  have hclopen : IsClopen (range c') := ⟨(isCompact_range hc').isClosed, hopen⟩
  have hsub := hclopen.connectedComponent_subset (mem_range_self (1 : Circle))
  have hrange : range c = Subtype.val '' range c' := by rw [← range_comp]; rfl
  rw [connectedComponentIn_eq_image (show c 1 ∈ K from hcS 1), hrange]
  refine congrArg (image Subtype.val) (Subset.antisymm ?_ hsub)
  exact (isPreconnected_range hc').subset_connectedComponent (mem_range_self (1 : Circle))

/-- In an irreducible manifold with torus boundary, the boundary curves of an incompressible
surface, no component of which is boundary parallel, are essential. -/
theorem IsSmoothTwoSidedSurface.curveClass_ne_one (hS : IsSmoothTwoSidedSurface S)
    (hcomp : ¬ IsCompressibleSurface S)
    (hpar : ∀ x ∈ S, ¬ IsBoundaryParallel (connectedComponentIn S x))
    (hM : IsIrreducible M) (hT : Nonempty (manifoldBoundary 3 M ≃ₜ Torus))
    (c : C(Circle, manifoldBoundary 3 M)) (hc : Function.Injective c)
    (hcS : ∀ u, (c u : M) ∈ S) : curveClass c ≠ 1 := by
  obtain ⟨φ⟩ := hT
  have hcl := hS.1
  obtain ⟨-, U, f, hU, hf, hSf, hreg⟩ := id hS
  obtain ⟨κ, ρ, τ, W, hκ, -⟩ :=
    IsSmoothTwoSidedSurface.exists_boundaryCollar hcl hU hf hSf hreg
  have hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) :=
    isTopologicalManifoldWithBoundary_torus.of_homeomorph φ.symm
  intro h1
  have hdisc := boundsDiscIn_univ_range_of_curveClass_eq_one φ c hc h1
  rw [hS.range_eq_connectedComponentIn c hc hcS] at hdisc
  exact hS.not_boundsDiscIn_boundary hcomp hpar hM hsur hκ (hcS 1) hdisc

end Canon
