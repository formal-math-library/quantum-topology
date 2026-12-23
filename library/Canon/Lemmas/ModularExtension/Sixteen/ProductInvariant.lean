import Canon.Lemmas.ModularExtension.ProductTrace
import Canon.Lemmas.ModularExtension.Sixteen.ProductTransport
import Canon.Lemmas.ModularExtension.Sixteen.TraceFormula

/-!
# The invariant of a product of modular extensions of super vector spaces

The braiding invariant `TensorCat.Sixteen.IsInvariant` of a product over `sVec` of two modular
extensions of `sVec` is the product of their invariants.

For an object `U` of an extension `(M, ι)` of `sVec`, with `ψ` the image of the fermion, let
`τ(U)` be the sum of the traces of the braiding of `U` with itself on the spaces of morphisms
`𝟙 ⟶ U ⊗ U` and `ψ ⟶ U ⊗ U`, and `n(U)` the sum of their dimensions.  For an odd object `U` of
a minimal extension with invariant `ξ`, `τ(U) = ξ √n(U)`
(`TensorCat.IsMinimalExtension.selfBraidingTrace_add_eq_mul_sqrt`).  In a product, odd objects
`U₁` and `U₂` of the factors give an odd object `U₃` with `τ(U₃) = τ(U₁) τ(U₂)` and
`n(U₃) = n(U₁) n(U₂)` (`TensorCat.IsDiagonalCondensation.exists_selfBraidingTrace`), and a
minimal extension has an odd object with `n ≠ 0`.

## Main results

* `TensorCat.IsMinimalExtension.exists_isOdd_finrank_ne_zero`: an odd object `U` with
  `n(U) ≠ 0`.
* `TensorCat.IsDiagonalCondensation.isInvariant_mul`: the invariant of a diagonal condensation
  of minimal extensions of `sVec`.
* `TensorCat.Sixteen.isInvariant_mul_of_isProductOverSVec`: the invariant of a product.
-/

namespace TensorCat

namespace Sixteen

open CategoryTheory MonoidalCategory Limits

universe u u₁ u₂ u₃

section Extension

variable {M : Type u} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {ι : SVec.1 ⥤ M}

/-- The double braiding of an odd object with the image of the fermion is `-1`, the odd object
being the first factor. -/
theorem IsOdd.doubleBraiding_eq_smul {X : M} (h : IsOdd ι X) :
    (β_ X (ι.obj SVec.fermion)).hom ≫ (β_ (ι.obj SVec.fermion) X).hom =
      (-1 : ℂ) • 𝟙 (X ⊗ ι.obj SVec.fermion) :=
  doubleBraiding_symm_of_smul ((isOdd_iff_anticentralize X).1 h)

variable [ι.Braided]

/-- A minimal extension of super vector spaces has an odd object `U` such that the unit object
or the image of the fermion has a non-zero morphism to `U ⊗ U`: the odd simple object `σ` of
the Ising type, with `σ ⊗ σ ≅ 𝟙 ⊕ ψ`, or an invertible odd object of the pointed type, whose
tensor square is `𝟙` or `ψ`. -/
theorem _root_.TensorCat.IsMinimalExtension.exists_isOdd_finrank_ne_zero
    (hι : IsMinimalExtension ι) :
    ∃ U : M, IsOdd ι U ∧
      Module.finrank ℂ (𝟙_ M ⟶ U ⊗ U) + Module.finrank ℂ (ι.obj SVec.fermion ⟶ U ⊗ U) ≠ 0 := by
  have := hι.isFusion
  have hsf := hι.simple_fermion
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hfin : ∀ Y W : M, Module.Finite ℂ (Y ⟶ W) := fun Y W => IsLocallyFinite.finite_hom Y W
  have key : ∀ {Y W : M} (g : Y ⟶ W), g ≠ 0 → Module.finrank ℂ (Y ⟶ W) ≠ 0 := fun g hg =>
    (Module.finrank_pos_iff_exists_ne_zero.2 ⟨g, hg⟩).ne'
  rcases hι.exists_ising_or_pointed with
    ⟨σ, hσ, ho, -, -, -, -, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, ho, -, -, -, -, hinv⟩
  · refine ⟨σ, ho, fun h0 => key (b.inl ≫ t.inv) (fun h => ?_) (Nat.add_eq_zero_iff.1 h0).1⟩
    apply id_nonzero (𝟙_ M)
    have h2 : b.inl = (b.inl ≫ t.inv) ≫ t.hom := by simp
    rw [← b.inl_fst, h2, h, zero_comp, zero_comp]
  · refine ⟨a, ho, fun h0 => ?_⟩
    rcases hι.nonempty_tensor_self_iso_of_isOdd ho hinv with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · refine key e.inv (fun h => id_nonzero (𝟙_ M) ?_) (Nat.add_eq_zero_iff.1 h0).1
      rw [← e.inv_hom_id, h, zero_comp]
    · refine key e.inv (fun h => id_nonzero (ι.obj SVec.fermion) ?_) (Nat.add_eq_zero_iff.1 h0).2
      rw [← e.inv_hom_id, h, zero_comp]

end Extension

/-- **The invariant of a diagonal condensation is the product of the invariants.**  If the
minimal extension `(Z, j)` of `sVec` is the diagonal condensation of the minimal extensions
`(M, ι)` and `(K, ι')` along the fermion, with braiding invariants `ξ₁` and `ξ₂` of the latter,
then `ξ₁ ξ₂` is the braiding invariant of `(Z, j)`. -/
theorem _root_.TensorCat.IsDiagonalCondensation.isInvariant_mul
    {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
    [BraidedCategory K]
    {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
    [BraidedCategory Z]
    {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {j : SVec.1 ⥤ Z} [j.Braided]
    (hι₁ : IsMinimalExtension ι) (hι₂ : IsMinimalExtension ι') (hj : IsMinimalExtension j)
    (hd : IsDiagonalCondensation ι ι' j SVec.fermion) {ξ₁ ξ₂ : ℂ} (h₁ : IsInvariant ι ξ₁)
    (h₂ : IsInvariant ι' ξ₂) : IsInvariant j (ξ₁ * ξ₂) := by
  have := hι₁.isFusion
  have := hι₂.isFusion
  have := hι₁.additive
  have := hι₂.additive
  obtain ⟨U₁, ho₁, hn₁⟩ := hι₁.exists_isOdd_finrank_ne_zero
  obtain ⟨U₂, ho₂, hn₂⟩ := hι₂.exists_isOdd_finrank_ne_zero
  obtain ⟨U₃, ho₃, hf⟩ := hd.exists_selfBraidingTrace U₁ U₂ (c₁ := -1) (c₂ := -1) (by norm_num)
    ho₁.doubleBraiding_eq_smul ho₂.doubleBraiding_eq_smul
  obtain ⟨ξ₃, h₃⟩ := hj.exists_isInvariant
  -- the isomorphisms that identify the sources of the morphism spaces
  obtain ⟨e₁⟩ := nonempty_map_fermion_tensor_iso_unit ι
  let u₁ : ι.obj (𝟙_ SVec.1) ≅ 𝟙_ M := (Functor.Monoidal.εIso ι).symm
  let u₃ : j.obj (𝟙_ SVec.1) ≅ 𝟙_ Z := (Functor.Monoidal.εIso j).symm
  let v₁ : ι.obj (𝟙_ SVec.1) ⊗ ι.obj SVec.fermion ≅ ι.obj SVec.fermion :=
    whiskerRightIso u₁ _ ≪≫ λ_ _
  obtain ⟨ht1, hr1⟩ := hf (𝟙_ SVec.1)
  obtain ⟨htf, hrf⟩ := hf SVec.fermion
  rw [selfBraidingTrace_congr ℂ u₃ (Iso.refl U₃), selfBraidingTrace_congr ℂ u₁ (Iso.refl U₁),
    selfBraidingTrace_congr ℂ v₁ (Iso.refl U₁)] at ht1
  rw [selfBraidingTrace_congr ℂ e₁ (Iso.refl U₁)] at htf
  rw [(Linear.homCongr ℂ u₃ (Iso.refl (U₃ ⊗ U₃))).finrank_eq,
    (Linear.homCongr ℂ u₁ (Iso.refl (U₁ ⊗ U₁))).finrank_eq,
    (Linear.homCongr ℂ v₁ (Iso.refl (U₁ ⊗ U₁))).finrank_eq] at hr1
  rw [(Linear.homCongr ℂ e₁ (Iso.refl (U₁ ⊗ U₁))).finrank_eq] at hrf
  -- the three instances of the trace formula
  have k₁ := hι₁.selfBraidingTrace_add_eq_mul_sqrt h₁ ho₁
  have k₂ := hι₂.selfBraidingTrace_add_eq_mul_sqrt h₂ ho₂
  have k₃ := hj.selfBraidingTrace_add_eq_mul_sqrt h₃
    ((isOdd_iff_anticentralize U₃).2 (doubleBraiding_symm_of_smul ho₃))
  have hmul : Module.finrank ℂ (𝟙_ Z ⟶ U₃ ⊗ U₃) +
      Module.finrank ℂ (j.obj SVec.fermion ⟶ U₃ ⊗ U₃) =
      (Module.finrank ℂ (𝟙_ M ⟶ U₁ ⊗ U₁) +
        Module.finrank ℂ (ι.obj SVec.fermion ⟶ U₁ ⊗ U₁)) *
      (Module.finrank ℂ (𝟙_ K ⟶ U₂ ⊗ U₂) +
        Module.finrank ℂ (ι'.obj SVec.fermion ⟶ U₂ ⊗ U₂)) := by
    rw [hr1, hrf]
    ring
  have hξ : ξ₃ = ξ₁ * ξ₂ := by
    rw [ht1, htf, hmul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul] at k₃
    have hs₁ : ((Real.sqrt ((Module.finrank ℂ (𝟙_ M ⟶ U₁ ⊗ U₁) +
        Module.finrank ℂ (ι.obj SVec.fermion ⟶ U₁ ⊗ U₁) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn₁))).ne'
    have hs₂ : ((Real.sqrt ((Module.finrank ℂ (𝟙_ K ⟶ U₂ ⊗ U₂) +
        Module.finrank ℂ (ι'.obj SVec.fermion ⟶ U₂ ⊗ U₂) : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn₂))).ne'
    refine mul_right_cancel₀ (mul_ne_zero hs₁ hs₂) ?_
    have alg : ∀ t₁ s₁ t₂ s₂ x₁ x₂ r₁ r₂ : ℂ, t₁ + s₁ = x₁ * r₁ → t₂ + s₂ = x₂ * r₂ →
        t₁ * t₂ + s₁ * s₂ + (s₁ * t₂ + t₁ * s₂) = x₁ * x₂ * (r₁ * r₂) := by
      intro t₁ s₁ t₂ s₂ x₁ x₂ r₁ r₂ a b
      linear_combination (t₂ + s₂) * a + x₁ * r₁ * b
    rw [← k₃]
    exact alg _ _ _ _ _ _ _ _ k₁ k₂
  rw [← hξ]
  exact h₃

/-- **The invariant of a product of modular extensions of `sVec` is the product of the
invariants.**  If `E₃` is a product over `sVec` of the modular extensions `E₁` and `E₂` of
`sVec`, with braiding invariants `ξ₁` and `ξ₂`, then `ξ₁ ξ₂` is the braiding invariant of
`E₃`. -/
theorem isInvariant_mul_of_isProductOverSVec {E₁ E₂ E₃ : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) {ξ₁ ξ₂ : ℂ} (h₁ : IsInvariant E₁.ι ξ₁)
    (h₂ : IsInvariant E₂.ι ξ₂) : IsInvariant E₃.ι (ξ₁ * ξ₂) := by
  exact (isProductOverSVec_iff_isDiagonalCondensation_fermion.1 h).isInvariant_mul
    E₁.isMinimalExtension E₂.isMinimalExtension E₃.isMinimalExtension h₁ h₂

end Sixteen

end TensorCat
