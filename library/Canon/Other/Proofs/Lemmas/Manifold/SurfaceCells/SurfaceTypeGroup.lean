import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surface

/-!
# The fundamental group of a surface of given type

The genus of a closed oriented surface, read from its first homology, is that of its presentation
as a surface group.
-/

noncomputable section

open scoped Manifold ContDiff
open Module

namespace Canon.QuantumRep

open CharacterVariety.CharacterRigidity

/-- The fundamental group of a closed oriented surface of genus `g` is the standard surface
group. -/
theorem nonempty_mulEquiv_surfaceGroup {S : ClosedOrientedManifold 2} {g : ℕ}
    (hg : IsSurfaceOfType g 0 S.carrier) (x : S.carrier) :
    Nonempty (FundamentalGroup S.carrier x ≃* SurfaceGroup g) := by
  have := hg.connectedSpace
  obtain ⟨g', ⟨d⟩⟩ := (SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2) (F := S.carrier)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) x).2 ⟨S.orientation⟩
  obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g'
  obtain ⟨b⟩ := hg.firstHomology x
  have hrank := ((MulEquiv.toAdditive d.abelianizationCongr).trans a).symm.trans b
  obtain rfl : g' = g := by
    have := hrank.toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at this
    omega
  exact ⟨d⟩

end Canon.QuantumRep
