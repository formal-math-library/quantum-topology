import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Analysis.Convex.Contractible

/-!
# Essential rims and π₁-injective components

A loop in the interior part of a smooth two-sided surface that is not null-homotopic there bounds
no disc in the surface. The components of a π₁-injective set are π₁-injective.

## Main results

* `IsSmoothTwoSidedSurface.not_boundsDiscIn_of_not_nullhomotopic`: essential rims bound no disc.
* `IsPi1Injective.connectedComponentIn`: components inherit π₁-injectivity.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A union of components of a π₁-injective set is π₁-injective. -/
theorem IsPi1Injective.of_components_subset {S T : Set M} (h : IsPi1Injective S) (hTS : T ⊆ S)
    (hT : ∀ y ∈ T, _root_.connectedComponentIn S y ⊆ T) : IsPi1Injective T := by
  intro y
  let ι : C(T, S) := ⟨Set.inclusion hTS, continuous_inclusion _⟩
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  have h0 := (injective_iff_map_eq_one _).1 (h (ι y))
    (Path.Homotopic.Quotient.mk (p.map ι.continuous)) hγ
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact
    (show Path.Homotopic.Quotient.mk (p.map ι.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (ι y)) from h0)
  have hmem : ∀ q, (F q : M) ∈ T := fun q => by
    refine hT _ y.2 ?_
    refine
      (isPreconnected_range (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
      ⟨(0, 0), ?_⟩ (range_subset_iff.2 fun q => (F q).2) ⟨q, rfl⟩
    simp [ι]
  exact Path.Homotopic.Quotient.eq.2
    ⟨{ toFun := fun q => ⟨F q, hmem q⟩
       continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
       map_zero_left := fun t => Subtype.ext (congrArg (fun z : S => (z : M)) (F.apply_zero t))
       map_one_left := fun t => Subtype.ext (congrArg (fun z : S => (z : M)) (F.apply_one t))
       prop' := fun t s hs => Subtype.ext (congrArg (fun z : S => (z : M)) (F.prop' t s hs)) }⟩

/-- A component of a π₁-injective set is π₁-injective. -/
theorem IsPi1Injective.connectedComponentIn {S : Set M} (h : IsPi1Injective S) (x : M) :
    IsPi1Injective (connectedComponentIn S x) :=
  h.of_components_subset (connectedComponentIn_subset S x) fun _ hy =>
    (connectedComponentIn_eq hy).ge

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A loop in the interior part of a surface that is not null-homotopic there bounds no disc in
the surface. -/
theorem IsSmoothTwoSidedSurface.not_boundsDiscIn_of_not_nullhomotopic [T2Space M]
    [SigmaCompactSpace M]
    {S : Set M} (hS : IsSmoothTwoSidedSurface S)
    (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(S ∩ (𝓡∂ 3).interior M)))
    (hR : ¬ R.Nullhomotopic) : ¬ BoundsDiscIn S (range fun z => (R z : M)) := by
  rintro ⟨f, hf, hfS, hrim⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let g : planeDisc → S := fun p => ⟨f p, hfS ⟨p, rfl⟩⟩
  obtain ⟨-, hint⟩ := isOpen_image_openDisc hS.isTopologicalManifoldWithBoundary
    (f := g) (hf.continuous.subtype_mk _)
    fun p q hpq => hf.injective (congrArg (fun z : S => (z : M)) hpq)
  have hfI : ∀ p, f p ∈ (𝓡∂ 3).interior M := fun p => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 p.2) with hp | hp
    · have h : g p ∈ manifoldInterior 2 S := hint ⟨p, hp, rfl⟩
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← manifoldBoundary_eq_boundary]
      exact fun hb => (hS.mem_boundary_iff (g p)).2 hb h
    · obtain ⟨z, hz⟩ := hrim.le ⟨p, hp, rfl⟩
      rw [← show (R z : M) = f p from hz]
      exact (R z).2.2
  have hzf : ∀ z, (R z : M) ∈ range f := fun z => by
    obtain ⟨p, -, hp⟩ := hrim.ge ⟨z, rfl⟩
    exact ⟨p, hp⟩
  choose r hr using hzf
  let rc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨r, hf.isInducing.continuous_iff.2 (by
      rw [show f ∘ r = fun z => (R z : M) from funext hr]
      exact continuous_subtype_val.comp R.continuous)⟩
  let fc : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(S ∩ (𝓡∂ 3).interior M)) :=
    ⟨fun p => ⟨f p, hfS ⟨p, rfl⟩, hfI p⟩, hf.continuous.subtype_mk _⟩
  refine hR ?_
  rw [show R = fc.comp rc from ContinuousMap.ext fun z => Subtype.ext (hr z).symm]
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  exact ((id_nullhomotopic _).comp_left rc).comp_right fc

end Canon

end
