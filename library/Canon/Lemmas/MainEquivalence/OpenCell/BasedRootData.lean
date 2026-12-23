import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum

/-!
# Based root data of a reductive group

The based root data of a connected reductive group with a Borel subgroup are those of its cell data.

## Main result

* `HopfAlgebra.BorelTorus.HasBasedRootDatum.isReduced_and_positiveRoots_eq`: they are reduced, and
  their positive roots are those of the Borel subgroup.
-/

noncomputable section

universe u v

open AlgebraicGeometry

namespace HopfAlgebra.BorelTorus.HasBasedRootDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type v}
  [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}
  (hR : P.HasBasedRootDatum R b)

include hH hR

/-- The based root data of a connected reductive group are reduced, and their positive roots are
those of the Borel subgroup. -/
theorem isReduced_and_positiveRoots_eq :
    R.IsReduced ∧ P.positiveRoots = R.root '' {i | b.IsPos i} := by
  have := hH.1
  obtain ⟨ι₀, _, D₀, b₀, F₀, -, -, -, _, -, -, -, -, hb₀, -⟩ := P.exists_cellDatum hH
  have hred : R.IsReduced := hb₀.isReduced hR inferInstance
  obtain ⟨F⟩ := F₀.exists_ofHasBasedRootDatum hR
  obtain ⟨b', hb', hR'⟩ := F.exists_hasBasedRootDatum (P := P)
  have hs : b'.support = b.support := Finset.coe_injective
    (R.root.injective.image_injective (hR'.image_support.trans hR.image_support.symm))
  obtain rfl : b' = b := by
    cases b; cases b'; cases hs; rfl
  exact ⟨hred, F.positiveRoots_eq hb'⟩

end HopfAlgebra.BorelTorus.HasBasedRootDatum

end
