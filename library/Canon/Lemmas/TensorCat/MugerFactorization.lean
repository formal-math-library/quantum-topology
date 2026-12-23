/-
Müger's factorization of a modular category.
-/
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.TensorCat.CentralizerModular

/-!
# Müger's factorization of a modular category
-/

open CategoryTheory MonoidalCategory

universe w v v₁ u u₁

namespace TensorCat

section Subcategory

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **Müger's factorization of a modular category.**  A modular category over an algebraically
closed field is the Deligne product of a modular subcategory `D` and its centralizer: the
functor `(X, Y) ↦ X ⊗ Y` on the product of the two full subcategories exhibits it as such. -/
theorem IsModularSubcategory.isDeligneProduct_tensor_centralizer {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsModular k θ) {D : ObjectProperty C} [D.IsMonoidal]
    (hD : IsModularSubcategory k θ D) :
    IsDeligneProduct k ((D.ι.prod (TensorCat.centralizer D).ι) ⋙ tensor C) := by
  classical
  have hF : IsFusion k C := hC.1.1
  obtain ⟨hfus, hdual, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  obtain ⟨hfin, -⟩ := hC.2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  exact TensorCat.isDeligneProduct_tensor_centralizer k θ hC.1
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) D
    (Finset.univ.filter fun a => D a.out) (fun a => by simp)
    ((isModularSubcategory_iff_isUnit_det k θ D hdual hC.1 _ (fun a => by simp)).mp hD)

end Subcategory

end TensorCat
