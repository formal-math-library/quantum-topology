import Canon.Lemmas.Riemannian.Geometrisation.Proofs.NerveFill
import Canon.Published3.SingularHomology.SmallChains

/-!
# Small simplices of a covering space

A proof of the library calls a singular simplex of a covering space small when its image in the base
lies in a member of the cover of the base. These are the official small simplices of the covering
space for the collection of the preimages of the members.

## Main result

* `Published3.Links.SmallLift.isSmallX_iff`
-/

open CategoryTheory Simplicial

namespace Published3.Links.SmallLift

variable {M X G ι : Type} [TopologicalSpace M] [TopologicalSpace X] [Group G] [MulAction G X]
  [LinearOrder ι] (D : Geometrisation.ThinLift M X G ι)

/-- A singular simplex of the covering space is small over the cover of the base exactly when it is
one of the small simplices for the preimages of the members of the cover. -/
theorem isSmallX_iff {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    D.IsSmallX ((TopCat.of X).toSSetObjEquiv _ σ) ↔
      σ ∈ (smallSimplices (X := TopCat.of X) (Set.range fun a ↦ D.π ⁻¹' D.U a)).obj (.op ⦋n⦌) := by
  refine Iff.trans (exists_congr fun a ↦ ?_) Set.exists_range_iff.symm
  exact ⟨fun h ↦ Set.range_subset_iff.2 fun t ↦ h ⟨t, rfl⟩,
    fun h ↦ Set.range_subset_iff.2 fun t ↦ h ⟨t, rfl⟩⟩

end Published3.Links.SmallLift
