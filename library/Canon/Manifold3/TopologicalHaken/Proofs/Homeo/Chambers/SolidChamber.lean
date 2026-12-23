/-
The group of a chamber that is a solid torus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody

/-!
# Chambers that are solid tori

The group of a solid torus is infinite cyclic and every parametrisation of its boundary torus is
surjective on fundamental groups, as the longitude maps to a generator.

## Main results

* `LowDimensionalTopology.Chambers.surjective_map_boundary_solidTorus`
* `LowDimensionalTopology.Chambers.solidChamber_facts`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open Canon (manifoldBoundary SolidTorus)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace LowDimensionalTopology.Chambers

/-- The boundary torus of the solid torus is surjective on fundamental groups. -/
theorem surjective_map_boundary_solidTorus (p : Circle × Circle) :
    Surjective (FundamentalGroup.map
      (⟨SolidTorus.boundaryMap, SolidTorus.continuous_boundaryMap⟩ :
        C(Circle × Circle, SolidTorus)) p) := by
  obtain ⟨z, w⟩ := p
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  let B : C(Circle × Circle, SolidTorus) :=
    ⟨SolidTorus.boundaryMap, SolidTorus.continuous_boundaryMap⟩
  let π : C(SolidTorus, Circle) := ⟨Prod.fst, continuous_fst⟩
  have hπ : Injective (FundamentalGroup.map π (B (z, w))) := by
    intro a b h
    refine (FundamentalGroup.circleProdEquiv z (B (z, w)).2).injective ?_
    exact (FundamentalGroup.circleProdEquiv_apply z (B (z, w)).2 a).trans
      ((congrArg (Circle.fundamentalGroupEquiv z) h).trans
        (FundamentalGroup.circleProdEquiv_apply z (B (z, w)).2 b).symm)
  intro g
  refine ⟨FundamentalGroup.map
    (⟨fun v => (v, w), by fun_prop⟩ : C(Circle, Circle × Circle)) z
      (FundamentalGroup.map π (B (z, w)) g), hπ ?_⟩
  induction g using Path.Homotopic.Quotient.ind with | mk g => ?_
  rfl

variable {Q : Type} [TopologicalSpace Q] (s : Q ≃ₜ SolidTorus)
include s

/-- **The group of a solid-torus chamber** is infinite cyclic and comes from any parametrised
boundary torus. -/
theorem solidChamber_facts (φ : C(Circle × Circle, Q)) (hφ : IsEmbedding φ)
    (hr : range φ = manifoldBoundary 3 Q) (x₀ : Q) :
    Nonempty (FundamentalGroup Q x₀ ≃* Multiplicative ℤ) ∧
      ∀ p : Path (φ (1, 1)) x₀,
        (FundamentalGroup.map φ (1, 1)).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom = ⊤ := by
  have : SimplyConnectedSpace Canon.ClosedDisc :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  refine ⟨⟨(MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph s x₀)).trans
    (FundamentalGroup.circleProdEquiv (s x₀).1 (s x₀).2)⟩, fun p => ?_⟩
  let B : C(Circle × Circle, SolidTorus) :=
    ⟨SolidTorus.boundaryMap, SolidTorus.continuous_boundaryMap⟩
  have hB : range B = s '' range φ := by
    rw [hr, Canon.image_manifoldBoundary]
    ext q
    rw [Canon.mem_manifoldBoundary_solidTorus_iff]
    refine ⟨fun ⟨v, hv⟩ => hv ▸ v.2.norm_coe, fun hq => ⟨(q.1, ⟨q.2, ?_⟩), rfl⟩⟩
    exact mem_sphere_zero_iff_norm.2 hq
  have hBe : IsEmbedding B := (B.continuous.isClosedEmbedding
    SolidTorus.boundaryMap_injective).isEmbedding
  have hψ : IsEmbedding ((s : C(Q, SolidTorus)).comp φ) := s.isEmbedding.comp hφ
  have hrange : range ((s : C(Q, SolidTorus)).comp φ) = range B := by
    rw [hB, ← range_comp]; rfl
  let h : Circle × Circle ≃ₜ Circle × Circle :=
    (hψ.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans hBe.toHomeomorph.symm
  have hh : ∀ v, B (h v) = s (φ v) := fun v =>
    congrArg Subtype.val (hBe.toHomeomorph.apply_symm_apply _)
  have hsurj : Surjective (FundamentalGroup.map ((s : C(Q, SolidTorus)).comp φ) (1, 1)) := by
    have he : (s : C(Q, SolidTorus)).comp φ = B.comp (h : C(Circle × Circle, Circle × Circle)) :=
      ContinuousMap.ext fun v => (hh v).symm
    rw [he]
    intro g
    obtain ⟨a, rfl⟩ := surjective_map_boundary_solidTorus (h (1, 1)) g
    obtain ⟨b, rfl⟩ := (Canon.bijective_fundamentalGroup_map_homeomorph h (1, 1)).2 a
    exact ⟨b, Canon.fundamentalGroup_map_comp_apply _ _ _ b⟩
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective g
  obtain ⟨b, hb⟩ := hsurj (FundamentalGroup.map (s : C(Q, SolidTorus)) (φ (1, 1)) g)
  refine Subgroup.mem_map_of_mem _ ⟨b,
    (Canon.bijective_fundamentalGroup_map_homeomorph s (φ (1, 1))).1 ?_⟩
  exact (Canon.fundamentalGroup_map_comp_apply _ _ _ b).symm.trans hb

end LowDimensionalTopology.Chambers
