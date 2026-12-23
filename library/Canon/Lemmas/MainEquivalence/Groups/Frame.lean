import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic

/-!
# Frames of reductive groups

Each based root datum of a connected reductive group with a Borel subgroup and a maximal torus is
reduced and has root vectors, and the torus and the positive ones generate the Borel subgroup.

## Main results

* `MainEquivalence.exists_rootVectors`: the root vectors.
-/

noncomputable section

universe u v

open HopfAlgebra RootPairing Set

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H X Y : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup Y] {ι : Type v} [Finite ι] {R : RootDatum ι X Y} {b : R.Base}

/-- **Root vectors** of a connected reductive group for a given based root datum. -/
theorem exists_rootVectors (hH : IsReductive k H) {P : BorelTorus k H X}
    (hb : P.HasBasedRootDatum R b) :
    R.IsReduced ∧ ∃ F : RootDecomposition P.torus R, P.borel = F.borelIdeal b := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι₀, _, R₀, -, hred, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b₀, -, hb₀⟩ := F₀.exists_hasBasedRootDatum
  have : R.IsReduced := hb₀.isReduced hb hred
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hb
  obtain ⟨b₁, hborel, hb₁⟩ := F.exists_hasBasedRootDatum
  obtain rfl : b₁ = b := by
    have h : b₁.support = b.support := Finset.coe_injective <|
      R.root.injective.image_injective (hb₁.image_support.trans hb.image_support.symm)
    cases b₁
    cases b
    obtain rfl := h
    rfl
  exact ⟨this, F, hborel⟩

end MainEquivalence
