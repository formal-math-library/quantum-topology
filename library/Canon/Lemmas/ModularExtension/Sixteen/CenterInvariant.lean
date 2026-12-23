import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.Invariant
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SVecCenter
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The braiding invariant of the Drinfeld centre of super vector spaces

The Drinfeld centre of `sVec`, with the canonical embedding `ι₀` of `sVec`, has braiding
invariant `1`: the unit object of `sVec` with the half-braiding by the parity involutions is a
simple object of the centre whose double braiding with the image of the fermion is `-1` and
whose braiding with itself is the identity.

* `TensorCat.Sixteen.isInvariant_ofBraided_sVec`: the invariant of `(Z(sVec), ι₀)` is `1`.
* `TensorCat.Sixteen.isInvariant_ofBraided_sVec_of_isInherited`: the same for any additive and
  linear structure of the centre that is inherited from `sVec`.
* `TensorCat.Sixteen.isMinimalExtension_ofBraided_sVec`: `(Z(sVec), ι₀)` is a minimal extension
  of `sVec`.
* `TensorCat.Sixteen.exists_isEquivalentExtension_ofBraided_sVec`: some modular extension of
  `sVec` is equivalent to `(Z(sVec), ι₀)` as an extension.
-/

namespace TensorCat

namespace Sixteen

open CategoryTheory MonoidalCategory

/-- The unit object of `sVec` with the parity half-braiding is a simple object of the Drinfeld
centre of `sVec`: its endomorphisms are those of the unit object of `sVec`, the scalars, and
the centre is a fusion category. -/
theorem simple_mk_parityHalfBraiding :
    Simple (DrinfeldCenter.mk (𝟙_ SVec.1) SVec.parityHalfBraiding) := by
  have hZ : IsFusion ℂ (DrinfeldCenter SVec.1) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ SVec.1))) := IsFusion.unit_end
  set e := DrinfeldCenter.mk (𝟙_ SVec.1) SVec.parityHalfBraiding with he
  have hspan : ∀ f : e ⟶ e, ∃ c : ℂ, c • 𝟙 e = f := by
    intro f
    obtain ⟨c, hc⟩ := hunit.2 ((DrinfeldCenter.forget SVec.1).map f)
    refine ⟨c, DrinfeldCenter.hom_ext ?_⟩
    rw [← hc, DrinfeldCenter.forget_map_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  have hne : 𝟙 e ≠ 0 := by
    intro h0
    have h1 : (DrinfeldCenter.forget SVec.1).map (𝟙 e) = 0 := by
      rw [h0]
      rfl
    have h2 : algebraMap ℂ (End (𝟙_ SVec.1)) 1 = algebraMap ℂ (End (𝟙_ SVec.1)) 0 := by
      rw [map_one, map_zero]
      exact h1
    exact one_ne_zero (hunit.1 h2)
  exact simple_of_finrank_end_eq_one ℂ e (finrank_eq_one (𝟙 e) hne hspan)

/-- The unit object of `sVec` with the parity half-braiding is odd for the canonical embedding
of `sVec` into its Drinfeld centre: its double braiding with the image of the fermion is `-1`,
because the parity involution of the fermion is `-1`. -/
theorem isOdd_mk_parityHalfBraiding :
    IsOdd (DrinfeldCenter.ofBraided SVec.1)
      (DrinfeldCenter.mk (𝟙_ SVec.1) SVec.parityHalfBraiding) := by
  apply DrinfeldCenter.hom_ext
  change (β_ SVec.fermion (𝟙_ SVec.1)).hom ≫
      (λ_ SVec.fermion).hom ≫ SVec.parity SVec.fermion ≫ (ρ_ SVec.fermion).inv =
    -𝟙 (SVec.fermion ⊗ 𝟙_ SVec.1)
  rw [SVec.parity_fermion, Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg,
    Category.id_comp, braiding_leftUnitor_assoc, Iso.hom_inv_id]

/-- **The braiding invariant of the Drinfeld centre of `sVec` is `1`.**  For the canonical
embedding `ι₀` of `sVec` into its Drinfeld centre, the unit object of `sVec` with the parity
half-braiding is an odd simple object whose braiding with itself is the identity. -/
theorem isInvariant_ofBraided_sVec : IsInvariant (DrinfeldCenter.ofBraided SVec.1) 1 := by
  refine Or.inl ⟨DrinfeldCenter.mk (𝟙_ SVec.1) SVec.parityHalfBraiding,
    simple_mk_parityHalfBraiding, isOdd_mk_parityHalfBraiding, ?_⟩
  rw [one_smul]
  apply DrinfeldCenter.hom_ext
  change (λ_ (𝟙_ SVec.1)).hom ≫ SVec.parity (𝟙_ SVec.1) ≫ (ρ_ (𝟙_ SVec.1)).inv =
    𝟙 (𝟙_ SVec.1 ⊗ 𝟙_ SVec.1)
  rw [SVec.parity_unit, Category.id_comp, unitors_equal, Iso.hom_inv_id]

/-- The braiding invariant of the Drinfeld centre of `sVec` is `1` for every additive and
linear structure of the centre that is inherited from `sVec`: there is only one. -/
theorem isInvariant_ofBraided_sVec_of_isInherited [P : Preadditive (DrinfeldCenter SVec.1)]
    [L : Linear ℂ (DrinfeldCenter SVec.1)] (h : DrinfeldCenter.IsInherited ℂ SVec.1) :
    IsInvariant (DrinfeldCenter.ofBraided SVec.1) 1 := by
  obtain rfl := h.preadditive_eq
  obtain rfl := h.linear_eq
  exact isInvariant_ofBraided_sVec

/-- The canonical embedding `ι₀` of `sVec` into its Drinfeld centre is a minimal extension of
`sVec`.  The centre of a fusion category is a fusion category with trivial Müger centre, `ι₀`
is linear, full and faithful, and, `sVec` being symmetric, an object of the centre centralizes
the image of `ι₀` exactly when its half-braiding is the braiding of `sVec`, that is, when it
lies in the image. -/
theorem isMinimalExtension_ofBraided_sVec :
    IsMinimalExtension (DrinfeldCenter.ofBraided SVec.1) := by
  have hZ : IsFusion ℂ (DrinfeldCenter SVec.1) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have hZ' : HasTrivialMugerCenter (DrinfeldCenter SVec.1) := by
    obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := SVec.1)
    exact DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance
  have hmap : (mugerCenter SVec.1).map (DrinfeldCenter.ofBraided SVec.1) =
      (DrinfeldCenter.ofBraided SVec.1).essImage := by
    ext Y
    constructor
    · rintro ⟨X, -, ⟨i⟩⟩
      exact ⟨X, ⟨i⟩⟩
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨X, (mugerCenter_iff SVec.1).2 fun Z => SymmetricCategory.symmetry X Z, ⟨i⟩⟩
  refine
    { isFusion := hZ
      hasTrivialMugerCenter := hZ'
      additive := DrinfeldCenter.additive_ofBraided
      linear := DrinfeldCenter.linear_ofBraided ℂ
      full := DrinfeldCenter.full_ofBraided
      faithful := DrinfeldCenter.faithful_ofBraided
      centralizer_map_mugerCenter := ?_ }
  rw [hmap]
  ext Y
  rw [DrinfeldCenter.centralizer_essImage_ofBraided_iff]
  constructor
  · intro h
    have comm : ∀ U : SVec.1, 𝟙 ((DrinfeldCenter.forget SVec.1).obj Y) ▷ U ≫
        (DrinfeldCenter.halfBraiding Y U).hom =
          (DrinfeldCenter.halfBraiding ((DrinfeldCenter.ofBraided SVec.1).obj
            ((DrinfeldCenter.forget SVec.1).obj Y)) U).hom ≫
            U ◁ 𝟙 ((DrinfeldCenter.forget SVec.1).obj Y) := by
      intro U
      change _ = (β_ _ U).hom ≫ U ◁ 𝟙 _
      rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        h U, SymmetricCategory.braiding_swap_eq_inv_braiding]
    let g : (DrinfeldCenter.ofBraided SVec.1).obj ((DrinfeldCenter.forget SVec.1).obj Y) ⟶ Y :=
      DrinfeldCenter.homMk (𝟙 ((DrinfeldCenter.forget SVec.1).obj Y)) comm
    have hg : IsIso ((DrinfeldCenter.forget SVec.1).map g) :=
      inferInstanceAs (IsIso (𝟙 ((DrinfeldCenter.forget SVec.1).obj Y)))
    have : IsIso g := isIso_of_reflects_iso g (DrinfeldCenter.forget SVec.1)
    exact ⟨(DrinfeldCenter.forget SVec.1).obj Y, ⟨asIso g⟩⟩
  · rintro ⟨X, ⟨i⟩⟩ U
    have h1 := DrinfeldCenter.halfBraiding_comm i.hom U
    have h2 : (DrinfeldCenter.halfBraiding ((DrinfeldCenter.ofBraided SVec.1).obj X) U).hom =
        (β_ X U).hom := rfl
    have h3 := BraidedCategory.braiding_naturality_left ((DrinfeldCenter.forget SVec.1).map i.hom) U
    rw [h2] at h1
    have hepi : Epi ((DrinfeldCenter.forget SVec.1).map i.hom ▷ U) := inferInstance
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    exact (cancel_epi ((DrinfeldCenter.forget SVec.1).map i.hom ▷ U)).1 (h1.trans h3.symm)

/-- Some modular extension of `sVec` is equivalent, as an extension, to the Drinfeld centre of
`sVec` with its canonical embedding: the standard extension of the root of unity `1`, because
the centre is a minimal extension of braiding invariant `1`. -/
theorem exists_isEquivalentExtension_ofBraided_sVec :
    ∃ E : ModularExtension SVec.1, IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι :=
  ⟨std ⟨1, one_pow 16⟩, (isMinimalExtension_ofBraided_sVec.isEquivalentExtension_std
    ⟨1, one_pow 16⟩ isInvariant_ofBraided_sVec).symm⟩

/-- Some modular extension of `sVec` is equivalent, as an extension, to the Drinfeld centre of
`sVec` with its canonical embedding, for every additive and linear structure of the centre
that is inherited from `sVec`. -/
theorem exists_isEquivalentExtension_ofBraided_sVec_of_isInherited
    [P : Preadditive (DrinfeldCenter SVec.1)] [L : Linear ℂ (DrinfeldCenter SVec.1)]
    (h : DrinfeldCenter.IsInherited ℂ SVec.1) :
    ∃ E : ModularExtension SVec.1, IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι := by
  obtain rfl := h.preadditive_eq
  obtain rfl := h.linear_eq
  exact exists_isEquivalentExtension_ofBraided_sVec

end Sixteen

end TensorCat
