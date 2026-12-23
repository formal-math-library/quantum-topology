/-
Families of diffeomorphisms of a surface without discs, extended over the discs.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.StableMappingClass.EarleEells.Move
import Canon.Lemmas.Surface.MarkedIsotopy.DiscComplement

/-!
# Filling in the discs

Let `L` be what is left of a compact surface with boundary when the insides of finitely many
disjoint discs are taken out. Smooth families of diffeomorphisms of `L` that are the identity near
the circles extend over the discs by the identity.

## Main results

* `Surface.nonempty_component_inter_boundary`: every component of `L` has boundary if every
  component of the surface has boundary or a disc.
* `Surface.exists_move_of_discComplement`: the extension.
-/

open Set Function Filter Topology TopologicalSpace Metric Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S]
  [T2Space S] {ι : Type*} [Finite ι] {e : ι → ℂ → S}
  [ChartedSpace (EuclideanHalfSpace 2) (discComplement e)]

/-- Every component of what is left has boundary. -/
theorem nonempty_component_inter_boundary
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i))
    (hbd : ∀ x : discComplement e, (𝓡∂ 2).IsBoundaryPoint x ↔
      (𝓡∂ 2).IsBoundaryPoint (x : S) ∨ (x : S) ∈ ⋃ i, e i '' sphere 0 1)
    (hb : ∀ x : S, (connectedComponent x ∩
      ((𝓡∂ 2).boundary S ∪ range fun i => e i 0)).Nonempty) (x : discComplement e) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary (discComplement e)).Nonempty := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) (discComplement e)
  have := isCompact_iff_compactSpace.1 (isClosed_discComplement he).isCompact
  by_contra h
  have hb' : ∀ y ∈ connectedComponent x, ¬ (𝓡∂ 2).IsBoundaryPoint y := fun y hy hyb =>
    h ⟨y, hy, hyb⟩
  have hclopen : IsClopen (Subtype.val '' connectedComponent x) := by
    refine ⟨(isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed,
      isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : discComplement e ∈ 𝓝 (y : S) := discComplement_mem_nhds he y.2 fun hr =>
      hb' y hy ((hbd y).2 (Or.inr hr))
    rw [← map_nhds_subtype_coe_eq_nhds y.2 hy']
    exact image_mem_map (isOpen_connectedComponent.mem_nhds hy)
  obtain ⟨b, hbx, hbb⟩ := hb x
  obtain ⟨y, hy, rfl⟩ := hclopen.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩ hbx
  rcases hbb with hbb | ⟨i, hi⟩
  · exact hb' y hy ((hbd y).2 (Or.inl hbb))
  · exact y.2 (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, hi⟩)

/-- **Filling in the discs.** A family which is the identity near the circles extends by the
identity. -/
theorem exists_move_of_discComplement [IsManifold (𝓡∂ 2) ∞ S]
    [IsManifold (𝓡∂ 2) ∞ (discComplement e)]
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i))
    (hval : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : discComplement e → S))
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : discComplement e → S) x))
    (hbd : ∀ x : discComplement e, (𝓡∂ 2).IsBoundaryPoint x ↔
      (𝓡∂ 2).IsBoundaryPoint (x : S) ∨ (x : S) ∈ ⋃ i, e i '' sphere 0 1)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (A : Move (𝓡∂ 2) P (discComplement e))
    (hA : ∀ x : discComplement e, (x : S) ∈ ⋃ i, e i '' sphere 0 1 →
      ∀ᶠ y in 𝓝 x, ∀ p, A.toFun (p, y) = y) :
    ∃ B : Move (𝓡∂ 2) P S, (∀ p (x : discComplement e), B.toFun (p, x) = A.toFun (p, x)) ∧
      ∀ p, ∀ x ∉ discComplement e, B.toFun (p, x) = x := by
  have := isCompact_iff_compactSpace.1 (isClosed_discComplement he).isCompact
  have hc : IsClosed (⋃ i, e i '' sphere 0 1) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_sphere 0 1).image (he i).contMDiff.continuous).isClosed
  let V : Opens (discComplement e) :=
    ⟨Subtype.val ⁻¹' (⋃ i, e i '' sphere 0 1)ᶜ, hc.isOpen_compl.preimage continuous_subtype_val⟩
  -- off the circles the inclusion is open
  have hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun y : V => (y : S) := fun y => by
    refine IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2) (P := S)
      (isLocalDiffeomorph_subtype_val (n := ∞) V y)
      (isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hval (hbij y) ?_)
    filter_upwards [V.2.mem_nhds y.2] with z hz hzb
    exact ((hbd z).1 hzb).resolve_right hz
  have hji : Injective fun y : V => (y : S) := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨g, hg, -⟩ := A.exists_restrict (ι := (Subtype.val : V → discComplement e))
    Subtype.val_injective (isLocalDiffeomorph_subtype_val V)
    (K := (interior {y | ∀ p, A.toFun (p, y) = y})ᶜ) isOpen_interior.isClosed_compl.isCompact
    (fun y hy => by
      rw [Subtype.range_coe]
      exact fun h => hy (mem_interior_iff_mem_nhds.2 (hA y h)))
    fun p y hy => interior_subset (not_not.1 hy) p
  obtain ⟨B, hB, hBoff, -⟩ := Move.exists_implant hji hj g
  refine ⟨B, fun p x => ?_, fun p x hx => hBoff p x ?_⟩
  · by_cases hx : (x : S) ∈ ⋃ i, e i '' sphere 0 1
    · rw [(hA x hx).self_of_nhds p]
      refine hBoff p x ?_
      rintro ⟨y, hy⟩
      obtain rfl : (y : discComplement e) = x := Subtype.ext hy
      exact y.2 hx
    · exact (hB p ⟨x, hx⟩).trans (congrArg Subtype.val (hg p ⟨x, hx⟩))
  · rintro ⟨y, rfl⟩
    exact hx y.1.2

end Surface
