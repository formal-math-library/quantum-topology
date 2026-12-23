import Canon.TensorCat.UnitComponent
import Canon.Lemmas.CategoryTheory.EpiMonoIdempotent
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# The components of the unit object of a semisimple category are simple

The image of a primitive idempotent of an object is indecomposable; when it is a direct sum of
finitely many simple objects it is therefore simple. In particular the components `𝟙_i` of the
unit object of a multifusion category are simple objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The image `Y` of an idempotent `π ≫ ι` of `X` that is not zero and is not the sum of two
orthogonal idempotents different from zero is simple when it is a direct sum of finitely many
simple objects. -/
theorem simple_of_primitive_of_bicone {X Y : C} (π : X ⟶ Y) (ι : Y ⟶ X) (hιπ : ι ≫ π = 𝟙 Y)
    (hne : π ≫ ι ≠ 0)
    (hprim : ∀ e f : X ⟶ X, e ≫ e = e → f ≫ f = f → e ≫ f = 0 → f ≫ e = 0 →
      e + f = π ≫ ι → e = 0 ∨ f = 0)
    {n : ℕ} {S : Fin n → C} (b : Bicone S) (hS : ∀ i, Simple (S i)) (hb : b.IsBilimit)
    (e : Y ≅ b.pt) : Simple Y := by
  obtain _ | n := n
  · refine absurd ?_ hne
    have h1 : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb]
      exact Finset.sum_empty
    have h2 : 𝟙 Y = 0 := by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h1, comp_zero, zero_comp]
    rw [← Category.id_comp ι, h2, zero_comp, comp_zero]
  · have hιπ' := b.ι_π 0 0
    simp only [dite_true, eqToHom_refl] at hιπ'
    set q : Y ⟶ Y := e.hom ≫ b.π 0 ≫ b.ι 0 ≫ e.inv with hq
    have hqq : q ≫ q = q := by
      simp only [hq, Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hιπ']
    have hE : (π ≫ q ≫ ι) ≫ (π ≫ q ≫ ι) = π ≫ q ≫ ι := by
      simp only [Category.assoc]
      rw [reassoc_of% hιπ, reassoc_of% hqq]
    have hF : (π ≫ (𝟙 Y - q) ≫ ι) ≫ (π ≫ (𝟙 Y - q) ≫ ι) = π ≫ (𝟙 Y - q) ≫ ι := by
      simp only [Category.assoc]
      rw [reassoc_of% hιπ]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        reassoc_of% hqq, sub_self, sub_zero]
    have hEF : (π ≫ q ≫ ι) ≫ (π ≫ (𝟙 Y - q) ≫ ι) = 0 := by
      simp only [Category.assoc]
      rw [reassoc_of% hιπ]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
        reassoc_of% hqq, sub_self, comp_zero]
    have hFE : (π ≫ (𝟙 Y - q) ≫ ι) ≫ (π ≫ q ≫ ι) = 0 := by
      simp only [Category.assoc]
      rw [reassoc_of% hιπ]
      simp only [Preadditive.sub_comp, Category.id_comp, reassoc_of% hqq, sub_self, comp_zero]
    have hsum : π ≫ q ≫ ι + π ≫ (𝟙 Y - q) ≫ ι = π ≫ ι := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp]
      abel
    rcases hprim _ _ hE hF hEF hFE hsum with h | h
    · exfalso
      have hq0 : q = 0 := by
        have h' : ι ≫ (π ≫ q ≫ ι) ≫ π = 0 := by rw [h, zero_comp, comp_zero]
        simpa only [Category.assoc, hιπ, Category.comp_id, reassoc_of% hιπ] using h'
      have h1 : b.ι 0 ≫ e.inv ≫ q ≫ e.hom ≫ b.π 0 = 0 := by
        rw [hq0, zero_comp, comp_zero, comp_zero]
      simp only [hq, Category.assoc, Iso.inv_hom_id_assoc, hιπ', Category.comp_id] at h1
      exact id_nonzero (S 0) h1
    · have hq1 : q = 𝟙 Y := by
        have h' : ι ≫ (π ≫ (𝟙 Y - q) ≫ ι) ≫ π = 0 := by rw [h, zero_comp, comp_zero]
        simp only [Category.assoc, hιπ, Category.comp_id, reassoc_of% hιπ] at h'
        exact (sub_eq_zero.1 h').symm
      have i : Y ≅ S 0 :=
        { hom := e.hom ≫ b.π 0
          inv := b.ι 0 ≫ e.inv
          hom_inv_id := by rw [Category.assoc, ← hq1]
          inv_hom_id := by rw [Category.assoc, Iso.inv_hom_id_assoc, hιπ'] }
      exact Simple.of_iso i

end Preadditive

section Monoidal

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a semisimple locally finite category the components of the unit object are simple
objects. -/
theorem UnitComponent.simple_obj [IsLocallyFinite k C] [IsSemisimple C] (c : UnitComponent C) :
    Simple c.obj := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k c.obj
  have hιπ : c.ι ≫ c.π = 𝟙 c.obj :=
    have := c.epi_π
    have := c.mono_ι
    comp_eq_id_of_epi_of_mono_of_idem c.π c.ι (by rw [c.π_comp_ι, c.idem_comp_idem])
  exact simple_of_primitive_of_bicone c.π c.ι hιπ (by rw [c.π_comp_ι]; exact c.idem_ne_zero)
    (by rw [c.π_comp_ι]; exact c.eq_zero_or_eq_zero) b hS hb e

end Monoidal

end TensorCat
