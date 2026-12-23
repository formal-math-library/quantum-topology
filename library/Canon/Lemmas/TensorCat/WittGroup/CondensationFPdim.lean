import Canon.Lemmas.TensorCat.FreeMod.Fusion
import Canon.Lemmas.TensorCat.SurjectiveFunctorFPdim

/-!
# The Frobenius–Perron dimension of the modules over a connected étale algebra

Let `A` be a connected étale algebra of a braided fusion category `C`.  The free module functor
onto the fusion category `ProjMod A` of modules is surjective, and the multiplicity of the unit
object in the free module on `X` is that of `X` in `A`.  So
`FPdim (ProjMod A) * FPdim A = FPdim C` (Davydov–Müger–Nikshych–Ostrik 2013, Lemma 3.11).

* `TensorCat.ProjMod.FPdimCat_mul_FPdim`: this formula.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory

universe w v u

namespace TensorCat

namespace ProjMod

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C]

/-- Every object of the retracts of free modules with non-zero identity receives a non-zero
morphism from a free module. -/
theorem exists_free_map_ne_zero {A : C} [MonObj A] [IsCommMonObj A] (P : ProjMod A)
    (hP : 𝟙 P ≠ 0) : ∃ (X : C) (f : (free A).obj X ⟶ P), f ≠ 0 := by
  refine ⟨P.X.obj, Karoubi.decompId_p P, fun h => hP ?_⟩
  rw [Karoubi.decompId P]
  exact (congrArg (Karoubi.decompId_i P ≫ ·) h).trans comp_zero

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- The morphisms from the free module on `X` to the unit module have the dimension of the
morphisms from `X` to the algebra. -/
theorem finrank_free_hom_unit {A : C} [MonObj A] [IsCommMonObj A] (X : C) :
    Module.finrank k ((free A).obj X ⟶ 𝟙_ (ProjMod A)) = Module.finrank k (X ⟶ A) := by
  have : (toKaroubi (FreeMod A)).Linear k := ⟨fun _ _ => Karoubi.Hom.ext rfl⟩
  have h1 : Module.finrank k ((free A).obj X ⟶ 𝟙_ (ProjMod A)) =
      Module.finrank k ((FreeMod.of X : FreeMod A) ⟶ FreeMod.of (𝟙_ C)) :=
    finrank_hom_map k (toKaroubi (FreeMod A)) (FreeMod.of X : FreeMod A) (FreeMod.of (𝟙_ C))
  rw [h1, (FreeMod.homLinearEquiv k (FreeMod.of X : FreeMod A) (FreeMod.of (𝟙_ C))).finrank_eq]
  exact (Linear.homCongr k (Iso.refl X) (λ_ A)).finrank_eq

variable [IsAlgClosed k] [IsFusion k C]

/-- **The dimension of the category of modules.**  For a condensable algebra `A` of a braided
fusion category `C` the Frobenius–Perron dimension of `C` is that of the category of modules
times that of `A`. -/
theorem FPdimCat_mul_FPdim {A : C} [MonObj A] [IsCommMonObj A] [IsFusion k (ProjMod A)] :
    FPdimCat k (ProjMod A) * FPdim A = FPdimCat k C := by
  have hC := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsurj : ∀ Y : ProjMod A, Simple Y →
      ∃ (X : C) (f : (free A).obj X ⟶ Y), f ≠ 0 := fun Y hY =>
    exists_free_map_ne_zero Y (id_nonzero Y)
  rw [FPdimCat_eq_mul_finsum_of_surjective k (free A) hsurj, finsum_eq_sum_of_fintype,
    FrobeniusPerron.FPdim_eq_sum_finrank_mul k A]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [finrank_free_hom_unit k a.out, mul_comm]

end ProjMod

end TensorCat
