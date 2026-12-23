/-
Smooth bounded injective surfaces as witnesses of the compressing-disc form of Haken.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Manifold3.TopologicalHaken

/-!
# Smooth bounded surfaces as witnesses

A connected smooth two-sided surface with boundary in a compact orientable manifold that is
injective on fundamental groups is a witness of the compressing-disc form of Haken, unless it is a
disc whose rim bounds a disc in the boundary: if a disc moves into the boundary, its rim is
null-homotopic there.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isWitness_of_smooth`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

omit [CompactSpace M] in
/-- A smooth disc whose rim bounds no disc in the boundary is not isotopic into the boundary. -/
theorem not_isIsotopicIntoBoundary (hS : IsSmoothTwoSidedSurface S)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (φ : S ≃ₜ closedBall (0 : ℂ) 1)
    (hdisc : ¬ BoundsDiscIn (manifoldBoundary 3 M) (S ∩ manifoldBoundary 3 M)) :
    ¬ Manifold3.IsIsotopicIntoBoundary S := by
  intro hiso
  have := hM.secondCountable
  refine hdisc ?_
  have hB : TopManifold.boundary 3 M = manifoldBoundary 3 M :=
    TopManifold.boundary_eq_other_of_chartedSpace
  let G : C(closedBall (0 : ℂ) 1, S) := φ.symm
  have him : φ.symm '' TopManifold.boundary 2 (closedBall (0 : ℂ) 1) =
      TopManifold.boundary 2 S := TopManifold.image_boundary φ.symm
  rw [TopManifold.boundary_complexClosedBall] at him
  have hrim : ∀ u : Circle, G (Circle.toClosedBall u) ∈ TopManifold.boundary 2 S := fun u =>
    him.le ⟨_, Circle.norm_coe u, rfl⟩
  let γ : C(Circle, manifoldBoundary 3 M) := ⟨fun u => ⟨G (Circle.toClosedBall u),
      (hS.mem_boundary_iff _).1 (TopManifold.boundary_subset_other (hrim u))⟩,
    (continuous_subtype_val.comp (G.continuous.comp Circle.toClosedBall.continuous)).subtype_mk _⟩
  obtain ⟨f, hf, hfB, hfγ⟩ :=
    Chartwise.exists_disc_of_nullhomotopic γ (hiso.nullhomotopic hB G hrim γ fun _ => rfl)
  let F : ℂ → manifoldBoundary 3 M := fun z =>
    ⟨f (Chartwise.discRetraction z), hfB (Chartwise.discRetraction_mem z)⟩
  have hF : Continuous F := (hf.comp_continuous Chartwise.continuous_discRetraction
    Chartwise.discRetraction_mem).subtype_mk _
  have hFγ : ∀ u : Circle, F u = γ u := fun u => Subtype.ext <| by
    show f (Chartwise.discRetraction u) = _
    rw [Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hfγ]
  have hinj : InjOn F (sphere 0 1) := fun z hz w hw h => by
    have h' := ((hFγ ⟨z, hz⟩).symm.trans h).trans (hFγ ⟨w, hw⟩)
    exact congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
      (φ.symm.injective (a₁ := Circle.toClosedBall ⟨z, hz⟩) (a₂ := Circle.toClosedBall ⟨w, hw⟩)
        (Subtype.ext (congrArg (fun p : manifoldBoundary 3 M => (p : M)) h')))
  obtain ⟨d, hd, -, hdrim⟩ := boundsDiscIn_univ_of_injOn_sphere
    (hB ▸ (TopManifold.IsTopologicalManifold.ofOther hM).isTopologicalManifold_boundary.toOther)
    hF.continuousOn hinj
  refine ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd, range_subset_iff.2 fun p => (d p).2, ?_⟩
  rw [image_comp, hdrim, image_image, ← hS.boundary_eq,
    ← TopManifold.boundary_eq_other_of_other (hS.isTopologicalManifoldWithBoundary), ← him,
    image_image]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Circle.toClosedBall ⟨z, hz⟩, mem_sphere_zero_iff_norm.1 hz,
      (congrArg Subtype.val (hFγ ⟨z, hz⟩)).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, mem_sphere_zero_iff_norm.2 hp,
      congrArg Subtype.val (hFγ ⟨p, mem_sphere_zero_iff_norm.2 hp⟩)⟩

/-- A connected bounded smooth two-sided surface that is injective on fundamental groups, and no
disc whose rim bounds a disc in the boundary, is a witness of the compressing-disc form. -/
theorem isWitness_of_smooth (hor : IsOrientableManifold 3 M) (hS : IsSmoothTwoSidedSurface S)
    (hc : IsConnected S) (hinj : Canon.IsPi1Injective S)
    (hb : (S ∩ manifoldBoundary 3 M).Nonempty)
    (hdisc : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) →
      ¬ BoundsDiscIn (manifoldBoundary 3 M) (S ∩ manifoldBoundary 3 M)) :
    Manifold3.IsTopologicalHaken.IsWitness S := by
  have hcomp : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
    connectedComponentIn_eq_self hc.isPreconnected hx
  have hprop := hS.isProperlyEmbeddedSurface
  have hnot : ∀ φ : S ≃ₜ closedBall (0 : ℂ) 1, ¬ Manifold3.IsIsotopicIntoBoundary S := fun φ =>
    not_isIsotopicIntoBoundary hS hor.1 φ (hdisc ⟨φ⟩)
  have hsph : IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨x, hx, hxb⟩ := hb
    obtain ⟨y, hy, -⟩ := hS.boundary_eq.ge ⟨hx, hxb⟩
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have := mem_image_of_mem φ hy
    rw [image_manifoldBoundary,
      manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace] at this
    exact this
  refine ⟨hprop.isProperSubmanifold, hS.isTwoSided.toManifold3,
    Canon.IsIncompressible.toManifold3
      { properlyEmbedded := hprop
        isPi1Injective := hinj
        not_sphere := fun x hx => by rw [hcomp x hx]; exact hsph
        not_projectivePlane := fun x hx => by
          rw [hcomp x hx]
          exact hS.isTwoSided.isEmpty_homeomorph_projectivePlane hprop.isSurface hor
        not_boundaryParallel_disc := fun x hx => by
          rw [hcomp x hx]
          exact fun ⟨φ⟩ hp => hnot (φ.trans Complex.closedBallHomeomorphEuclidean.symm)
            (hp.isIsotopicIntoBoundary (.ofOther hor.1) hprop.isSurface) }
      (.ofOther hor.1) hS.isTwoSided hc fun ⟨φ⟩ => hnot φ⟩

end NormalSurfaces.Haken.Hierarchy

end
