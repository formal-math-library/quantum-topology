import Canon.Lemmas.FurtherTheorems.RelativeProduct.Involution
import Canon.Lemmas.ModularExtension.Relative.Recognition
import Canon.Lemmas.TensorCat.SVec
import Canon.ModularExtension.RelativeProduct

/-!
# Relative products over super vector spaces

The relative product over a symmetric fusion category `E` glues the two copies of `E` by an algebra
in a Deligne product.  For `E = sVec` this algebra is `𝟙 ⊕ X`, with `X` the product of the two
fermions, so the relative product is the relative product over `sVec`.

* `TensorCat.isGluingAlgebra_sVec_iff`: the gluing algebra of `sVec`.
* `TensorCat.isRelativeProductOverSVec_iff_exists_isRelativeProduct`: the theorem.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheorems FurtherTheorems.RelativeProduct StandardForms.GaloisSignature

universe u u₁ u₂ u₃

namespace TensorCat

section Algebra

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M]
  {N : Type u₂} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [IsFusion ℂ N]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  {ι : SVec.1 ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  {κ : SVec.1 ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  {T : M × N ⥤ P} [T.Monoidal]

open MonObj in
/-- **The gluing algebra of `sVec`** in a Deligne product is `𝟙 ⊕ X`, with `X` the product of the
two fermions and an isomorphism `X ⊗ X ≅ 𝟙` as multiplication on `X`. -/
theorem isGluingAlgebra_sVec_iff (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) {A : P}
    [MonObj A] (hA : IsCondensable ℂ A) :
    Published3.IsGluingAlgebra (ι.prod κ ⋙ T) A ↔
      ∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, κ.obj SVec.fermion))) (e : A ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
          ∃ φ : T.obj (ι.obj SVec.fermion, κ.obj SVec.fermion) ⊗
              T.obj (ι.obj SVec.fermion, κ.obj SVec.fermion) ≅ 𝟙_ P,
            ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A] :=
  let ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  isGluingAlgebra_iff_of_involution ι κ T (not_nonempty_iff.1 SVec.not_nonempty_fermion_iso_unit)
    (fun X _ => SVec.nonempty_iso_unit_or_fermion_of_simple X) SVec.simple_fermion t hT hb hA

end Algebra

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type (max 1 u₂)} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {ι : B ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  {κ : SVec.1 ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  {j : B ⥤ Z} [j.Braided]

/-- **The relative product over `sVec` is the relative product over `E` for `E = sVec`**: some
embedding of `sVec` onto the Müger centre of `B` makes `(Z, j)` the product of the extension
`(M, ι)` of `B` and the extension `(N, κ)` of `sVec`. -/
theorem isRelativeProductOverSVec_iff_exists_isRelativeProduct [IsFusion ℂ B]
    (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ) :
    IsRelativeProductOverSVec ι κ j ↔
      ∃ (η : SVec.1 ⥤ B) (_ : η.Braided), IsRelativeProduct η (𝟭 SVec.1) ι κ j (η ⋙ j) := by
  have := hι.isFusion
  have := hκ.isFusion
  let _ := Functor.constUnitMonoidalB B (D := N)
  constructor
  · rintro ⟨η, _, _, _, _, _, hη, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hX, H,
      _, h₁, h₂, h₃, u, _, hu⟩
    obtain ⟨e, _⟩ := exists_prod'_const_iso ι T
    have hfree : IsFreeOn _ A (j ⋙ H) :=
      ⟨u ≫ (Functor.associator j H (LocalMod.forget A)).inv, inferInstance, fun b => by
        simpa using hu b⟩
    exact ⟨η, inferInstance, isRelativeProduct_of_isCondensation ⟨inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, hη.symm⟩ hι hκ hT hb hA
        ((isGluingAlgebra_sVec_iff (ι := η ⋙ ι) hT hb hA).2 hX)
          ⟨H, _, h₁, h₂, h₃, hfree.of_iso_left e⟩⟩
  · rintro ⟨η, _, hη, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hL, H,
      _, h₁, h₂, h₃, h₄, -⟩
    obtain ⟨-, -, _, _, _, _, hη⟩ := hη
    exact ⟨η, inferInstance, ‹_›, ‹_›, ‹_›, ‹_›, hη.symm, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      ‹_›, ‹_›, T, ‹_›, hT, hb, A, ‹_›, ‹_›, hA, (isGluingAlgebra_sVec_iff hT hb hA).1
        ((Published3.IsGluingAlgebra.id_comp_iff (η ⋙ ι) κ T).1 hL), H, ‹_›, h₁, h₂, h₃, h₄⟩

end TensorCat
