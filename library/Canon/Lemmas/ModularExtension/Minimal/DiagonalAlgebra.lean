import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.TensorCat.CondensableUnique

/-!
# The algebra on the sum of the unit object and the diagonal fermion

For two minimal extensions `(M, ι)` and `(K, ι')` of `sVec` and a Deligne product `T` of `M` and
`K`, every direct sum of `𝟙` and `T (ι f, ι' f)` carries a structure of connected étale algebra,
transported from the one of `TensorCat.Sixteen.exists_isCondensable_diagonal`, and any two such
structures give isomorphic algebras (`TensorCat.nonempty_mon_iso_of_isCondensable`).
-/

universe w v u u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits MonObj

section OfIso

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A structure of condensable algebra is transported along an isomorphism of objects. -/
theorem IsCondensable.monObjOfIso {A X : C} [MonObj A] (h : IsCondensable k A) (e : A ≅ X) :
    letI := MonObj.ofIso e
    IsCondensable k X := by
  let _ := MonObj.ofIso e
  have := h.1
  obtain ⟨s, h1, h2, h3⟩ := h.2.1
  refine ⟨⟨by rw [MonObj.ofIso_mul, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm_assoc]⟩, ⟨e.inv ≫ s ≫ (e.hom ⊗ₘ e.hom), ?_, ?_, ?_⟩, ?_⟩
  · rw [MonObj.ofIso_mul, Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc,
      e.hom_inv_id, id_tensorHom_id, Category.id_comp, reassoc_of% h1, e.inv_hom_id]
  · have l : X ◁ (e.inv ≫ s ≫ (e.hom ⊗ₘ e.hom)) =
        (e.inv ⊗ₘ (e.inv ≫ s)) ≫ (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) := by
      rw [tensorHom_comp_tensorHom, e.inv_hom_id, id_tensorHom, Category.assoc]
    have r : ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ ((e.inv ⊗ₘ e.inv) ≫ μ[A] ≫ e.hom) ▷ X =
        μ[A] ▷ A ≫ (e.hom ⊗ₘ e.hom) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom_assoc, e.hom_inv_id, id_tensorHom_id]
      simp
    have w : (e.inv ⊗ₘ (e.inv ≫ s)) = (e.inv ⊗ₘ e.inv) ≫ A ◁ s := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [l, MonObj.ofIso_mul, Category.assoc, associator_inv_naturality_assoc, r, w]
    simp [reassoc_of% h2]
  · have l : (e.inv ≫ s ≫ (e.hom ⊗ₘ e.hom)) ▷ X =
        ((e.inv ≫ s) ⊗ₘ e.inv) ≫ ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) := by
      rw [tensorHom_comp_tensorHom, e.inv_hom_id, tensorHom_id, Category.assoc]
    have r : (e.hom ⊗ₘ (e.hom ⊗ₘ e.hom)) ≫ X ◁ ((e.inv ⊗ₘ e.inv) ≫ μ[A] ≫ e.hom) =
        A ◁ μ[A] ≫ (e.hom ⊗ₘ e.hom) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom_assoc, e.hom_inv_id, id_tensorHom_id]
      simp
    have w : ((e.inv ≫ s) ⊗ₘ e.inv) = (e.inv ⊗ₘ e.inv) ≫ s ▷ A := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [l, MonObj.ofIso_mul, Category.assoc, associator_naturality_assoc, r, w]
    simp [reassoc_of% h3]
  · rw [← h.2.2]
    exact ((Linear.homCongr k (Iso.refl _) e).finrank_eq).symm

end OfIso

namespace Sixteen

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided]

/-- **The diagonal algebra on a given direct sum exists and is unique.**  On the point of any
direct sum of `𝟙` and `T (ι f, ι' f)` there is a structure of connected étale algebra, and any
two of them give isomorphic algebras. -/
theorem exists_isCondensable_and_nonempty_mon_iso_diagonal (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') {T : M × K ⥤ P} [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hT' : IsProdBraided T)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) :
    (∃ _ : MonObj b.pt, IsCondensable ℂ b.pt) ∧
      ∀ m₁ m₂ : MonObj b.pt,
        (letI := m₁; IsCondensable ℂ b.pt) → (letI := m₂; IsCondensable ℂ b.pt) →
          Nonempty ((letI := m₁; Mon.mk b.pt) ≅ (letI := m₂; Mon.mk b.pt)) := by
  obtain ⟨A, _, _, hA, ⟨b', e, ⟨hb'⟩, -, φ, -⟩, -⟩ :=
    exists_isCondensable_diagonal hι hι' hT hT'
  let e' : A ≅ b.pt := e ≪≫ hb'.isLimit.conePointUniqueUpToIso hb.isLimit
  exact ⟨⟨MonObj.ofIso e', hA.monObjOfIso ℂ e'⟩, fun m₁ m₂ h₁ h₂ =>
    @nonempty_mon_iso_of_isCondensable ℂ _ _ P _ _ _ _ _ _ _ b.pt b.pt _ m₁ m₂ b hb (Iso.refl _)
      b hb (Iso.refl _) φ h₁ h₂⟩

end Sixteen

end TensorCat
