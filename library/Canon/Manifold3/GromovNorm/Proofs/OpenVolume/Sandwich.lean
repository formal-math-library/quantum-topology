/-
The simplicial volume of the interior between the two norms of the compact manifold.
-/
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Knot.CompactComplement
import Canon.Manifold3.GromovNorm.Proofs.KnotExterior
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Collar

/-!
# The simplicial volume of the interior

For a compact 3-manifold `M` with empty or toroidal boundary and connected interior `X`, Gromov's
volume of `X` lies between the relative norm and the norm with small boundary of `M`, whatever
the orientations.

## Main results

* `Manifold3.OpenVolume.openSimplicialVolume_mem`: the two bounds.
* `Manifold3.OpenVolume.openSimplicialVolume_knotComplement_mem`: for a knot exterior.
-/

noncomputable section

open AlgebraicTopology Set Topology SingularSubdivision TopManifold Metric
open Manifold3.GromovThurston
open scoped Manifold

universe u

namespace Manifold3.OpenVolume

variable {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]

/-- For the orientation of `X` that `μ` gives, the relative norm of `M` is at most the volume
of `X`. -/
theorem simplicialVolume_le_openSimplicialVolume [CompactSpace M] [ConnectedSpace X] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M) (h : ↥(manifoldBoundary (n + 1) M)ᶜ ≃ₜ X)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ μX : ROrientation ℤ (n + 1) X,
      ENNReal.ofReal (simplicialVolume μ) ≤ openSimplicialVolume μX := by
  obtain ⟨μX, K, hK, hne, hbound⟩ := exists_isCompact_simplicialVolume_le h hM μ
  obtain ⟨x, hx⟩ := hne
  refine ⟨μX, le_iInf₂ fun c hc => ?_⟩
  obtain ⟨C, hC, hCx, hCn⟩ := exists_chain_of_cycle hc hK
  exact (ENNReal.ofReal_le_ofReal
    (hbound C hC x (interior_subset hx) (hCx x (interior_subset hx)))).trans hCn

/-- **The volume of the interior.**  It lies between the relative norm and the norm with small
boundary. -/
theorem openSimplicialVolume_mem [CompactSpace M] [ConnectedSpace X]
    (hM : IsTopologicalManifold (2 + 1) M) (hbd : HasToroidalBoundary M)
    (h : ↥(manifoldBoundary (2 + 1) M)ᶜ ≃ₜ X)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) (ν : ROrientation ℤ (2 + 1) X) :
    openSimplicialVolume ν ∈
      Icc (ENNReal.ofReal (simplicialVolume μ)) (smallBoundaryVolume μ) := by
  have := hM.t2Space
  have : T2Space X := h.t2Space
  have hchart : ∀ x : X,
      ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (2 + 1))), x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := exists_chart_compl_boundary
      (isClosed_boundary_of_forall_exists_chart fun y => hM.exists_halfSpace_chart y) (h.symm x)
      (hM.exists_halfSpace_chart _)
    exact ⟨h.symm.toOpenPartialHomeomorph.trans e, mem_univ x, he⟩
  obtain ⟨μ₁, h₁⟩ := simplicialVolume_le_openSimplicialVolume hM h μ
  obtain ⟨μ₂, h₂⟩ := openSimplicialVolume_le_smallBoundaryVolume hM hbd h μ
  exact ⟨h₁.trans_eq (openSimplicialVolume_eq hchart μ₁ ν),
    (openSimplicialVolume_eq hchart ν μ₂).trans_le h₂⟩

/-- **Knot complements.**  Gromov's volume of a knot complement lies between the two norms of a
compact complement. -/
theorem openSimplicialVolume_knotComplement_mem
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : K.IsCompactComplement E)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥E)ᶜ)
    (ν : ROrientation ℤ (2 + 1) ↥K.complement) :
    openSimplicialVolume ν ∈
      Icc (ENNReal.ofReal (simplicialVolume μ)) (smallBoundaryVolume μ) := by
  obtain ⟨T, rfl⟩ := hE
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := Knot.Link.pathConnectedSpace_complement_knot K
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundary_exterior
  obtain ⟨f⟩ := T.nonempty_complement_homeomorph_interior_exterior
  let h : ↥(manifoldBoundary (2 + 1) ↥T.exterior)ᶜ ≃ₜ ↥K.complement :=
    (T.isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (T.range_interior_exterior.trans T.interior_exterior.symm))).trans f.symm
  exact openSimplicialVolume_mem T.isTopologicalManifold_exterior
    ⟨1, ⟨e.trans (Homeomorph.uniqueProd (Fin 1) (Circle × Circle)).symm⟩⟩ h μ ν

end Manifold3.OpenVolume
