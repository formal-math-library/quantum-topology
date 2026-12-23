import Canon.Lemmas.Checks.MugerCentralizer
import Canon.Lemmas.DrinfeldCenter.RankBound

/-!
# The centralizer of the image of an embedding, by the S-matrix

Let `F` be a fully faithful monoidal functor from a fusion category to a pre-modular category. A
simple object lies in the centralizer of the image of `F` exactly when its entries of the S-matrix
at the images of the simple objects are the products of the dimensions.

* `TensorCat.centralizer_sup_iff`: the centralizer of the union of two classes of objects.
* `TensorCat.centralizer_essImage_iff`: the criterion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ v₂ u u₁ u₂

namespace TensorCat

theorem centralizer_sup_iff {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (P Q : ObjectProperty C) (X : C) :
    centralizer (P ⊔ Q) X ↔ centralizer P X ∧ centralizer Q X :=
  ⟨fun h => ⟨fun Y hY => h Y (Or.inl hY), fun Y hY => h Y (Or.inr hY)⟩,
    fun h Y hY => hY.elim (h.1 Y) (h.2 Y)⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [RightRigidCategory A] [IsFusion k A]
  (F : A ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- A simple object lies in the centralizer of the image of an embedding exactly when its entries of
the S-matrix at the images of the simple objects are the products of the dimensions. -/
theorem centralizer_essImage_iff (hC : IsPremodular k θ) (a : SimpleClass C) :
    centralizer F.essImage a.out ↔ ∀ z : SimpleClass A,
      sMatrix k θ a (SimpleClass.mapOfFull k F z) =
        ribbonScalarDim k θ a.out * ribbonScalarDim k θ (SimpleClass.mapOfFull k F z).out := by
  have := IsLocallyFinite.hasFiniteBiproducts k A
  have := hasBinaryBiproducts_of_finite_biproducts A
  have : IsIdempotentComplete A := by
    obtain ⟨h, hh⟩ := IsLocallyFinite.abelian (k := k) (C := A)
    exact Idempotents.isIdempotentComplete_of_abelian A
  have : IsThickMonoidal F.essImage := isThickMonoidal_essImage F
  rw [Checks.MugerCentralizer.centralizer_iff_forall_sMatrix_eq k hC F.essImage
    (fun X hX => essImage_rightDual _ hX)]
  simp only [SimpleClass.essImage_out_iff k F, forall_exists_index, forall_apply_eq_imp_iff]

end TensorCat
