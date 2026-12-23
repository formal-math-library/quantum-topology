import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Images of closed subsets of torsors on proper families

Let `X` be proper over a field, and let `T` be a torsor of an affine group on `X × Spec A`. The
image of a closed subset of `T` that is stable under the group is closed in `Spec A`. If the subset
is constructible, finitely many elements of `A` describe the image.

## Main results

* `MainEquivalence.exists_finset_image_eq_zeroLocus`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace MainEquivalence

/-- Closed constructible subsets of affine schemes are the zeros of finitely many functions. -/
theorem exists_finset_eq_zeroLocus {A : Type u} [CommRing A] {Z : Set (PrimeSpectrum A)}
    (hZ : IsClosed Z) (hZ' : Topology.IsConstructible Z) :
    ∃ t : Finset A, Z = PrimeSpectrum.zeroLocus (t : Set A) := by
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hZ'.compl
  have h : IsCompact Zᶜ := by
    rw [← hS]
    refine S.finite_toSet.isCompact_biUnion fun C _ => ?_
    rw [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.sdiff_eq, Set.inter_comm,
      ← PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
    exact (PrimeSpectrum.isCompact_basicOpen _).inter_right (PrimeSpectrum.isClosed_zeroLocus _)
  obtain ⟨t, ht⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨h, hZ.isOpen_compl⟩
  exact ⟨t, (compl_injective ht).symm⟩

/-- **The image of a closed subset of a torsor on a proper family** is the set of the zeros of
finitely many functions on the base. -/
theorem exists_finset_image_eq_zeroLocus {k : Type u} [Field k]
    {X Γ : Over (Spec (CommRingCat.of k))} [GrpObj Γ] [IsAffineHom Γ.hom] [IsProper X.hom]
    {A : CommAlgCat.{u} k} (T : SchemeTorsor Γ (X ⊗ (algSpec (.of k)).obj (op A)))
    {Z : Set T.tot.left} (hZ : IsClosed Z) (hZ' : Topology.IsConstructible Z)
    (hst : T.act.left ⁻¹' Z = (fst T.tot Γ).left ⁻¹' Z) :
    ∃ t : Finset A, (T.proj ≫ snd X _).left '' Z = PrimeSpectrum.zeroLocus (t : Set A) := by
  have := SchemeTorsor.isAffineHom_proj T
  have := T.flat
  have := T.surjective
  have := T.locallyOfFinitePresentation
  have : IsAffine ((algSpec (.of k)).obj (op A)).left := inferInstanceAs (IsAffine (Spec (.of A)))
  have h1 : IsProper (snd X ((algSpec (.of k)).obj (op A))).left := by
    rw [Over.snd_left]
    infer_instance
  have h2 : LocallyOfFinitePresentation (snd X ((algSpec (.of k)).obj (op A))).left := by
    rw [Over.snd_left]
    infer_instance
  have h3 : T.proj.left ⁻¹' (T.proj.left '' Z) = Z := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro x ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hy'⟩ := Scheme.exists_preimage_of_isPullback (T.isPullback.map (Over.forget _))
      x z hzx.symm
    have h : (fst T.tot Γ).left y ∈ Z := hy'.symm ▸ hz
    exact hy ▸ hst.ge h
  have h4 : IsClosed (T.proj.left '' Z) := by
    rw [← (Flat.isQuotientMap_of_surjective T.proj.left).isClosed_preimage, h3]
    exact hZ
  refine exists_finset_eq_zeroLocus (A := A) ?_ ?_
  · rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp]
    exact (snd X ((algSpec (.of k)).obj (op A))).left.isClosedMap _ h4
  · rw [Over.comp_left]
    exact (T.proj.left ≫ (snd X ((algSpec (.of k)).obj (op A))).left).isConstructible_image hZ'

end MainEquivalence

end
