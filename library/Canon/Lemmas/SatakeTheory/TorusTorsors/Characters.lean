import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames

/-!
# The lines of a torsor of a split torus are additive in the character

For a torsor of a split torus on a locally Noetherian scheme the line of a sum of two characters
is the tensor product of their lines, and the line of the opposite character is the dual.

## Main results

* `AlgebraicGeometry.SplitTorus.nonempty_associatedBundle_add`
* `AlgebraicGeometry.SplitTorus.nonempty_associatedBundle_neg`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {Y : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian Y.left]
  (F : SchemeTorsor (scheme k M) Y)

/-- The lines of a torsor have frames over a common cover that change by characters of points of
the torus. -/
theorem exists_character_frames : ∃ (U : Y.left → Y.left.Opens) (_ : ∀ y, y ∈ U y)
    (e : ∀ (χ : M) y, Γ(F.associatedBundle (FDComod.character k χ), U y))
    (τ : ∀ y z, Multiplicative M →* Γ(Y.left, U y ⊓ U z)),
      (∀ χ y, (F.associatedBundle (FDComod.character k χ)).IsTrivializingSection (e χ y)) ∧
        ∀ χ y z, sectionRes _ inf_le_right (e χ z) =
          τ y z (Multiplicative.ofAdd χ) • sectionRes _ inf_le_left (e χ y) := by
  choose U hU s hs using exists_local_sections F
  choose τ hτ _ using fun y z ↦ F.existsUnique_translation
    (openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ s y)
    (openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ s z)
    (by rw [Category.assoc, Category.assoc, hs, hs, openRes_openι, openRes_openι])
  exact ⟨U, hU, fun χ y ↦ sectionFrame F (hs y) χ, fun y z ↦ charFun _ (τ y z),
    fun χ y ↦ isTrivializingSection_sectionFrame F (hs y) χ,
    fun χ y z ↦ sectionRes_sectionFrame F (hs y) (hs z) (hτ y z) χ⟩

/-- The line of a sum of characters is the tensor product of their lines. -/
theorem nonempty_associatedBundle_add (χ χ' : M) :
    Nonempty (F.associatedBundle (FDComod.character k (χ + χ')) ≅
      tensorObj (F.associatedBundle (FDComod.character k χ))
        (F.associatedBundle (FDComod.character k χ'))) := by
  obtain ⟨U, hU, e, τ, he, hτ⟩ := exists_character_frames F
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections (fun x ↦ ⟨x, hU x⟩) (he (χ + χ'))
    (fun y ↦ isTrivializingSection_tmul (he χ y) (he χ' y)) fun y z ↦ ⟨_, hτ _ y z, by
      rw [res_tmul, res_tmul, hτ, hτ, smul_tmul_left, tmul_smul_right, ← mul_smul, ofAdd_add,
        map_mul]⟩
  exact ⟨φ⟩

/-- The line of the opposite of a character is the dual of its line. -/
theorem nonempty_associatedBundle_neg (χ : M) :
    Nonempty (F.associatedBundle (FDComod.character k (-χ)) ≅
      dual (F.associatedBundle (FDComod.character k χ))) := by
  obtain ⟨U, hU, e, τ, he, hτ⟩ := exists_character_frames F
  obtain ⟨t, ht, htu⟩ := exists_dual_frames (he χ)
    (u := fun y z ↦ (τ y z).toHomUnits (Multiplicative.ofAdd χ)) (hτ χ)
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections (fun x ↦ ⟨x, hU x⟩) (he (-χ)) ht
    fun y z ↦ ⟨_, hτ _ y z, by rw [htu, ← map_inv]; rfl⟩
  exact ⟨φ⟩

end AlgebraicGeometry.SplitTorus

end
