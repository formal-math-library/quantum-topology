import Canon.Other.Proofs.Lemmas.Category.BosonAlgebra
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.CentralImage
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.FreeCentral
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModulesFusion

/-!
# Condensing a local boson among all modules

A local boson `n` over `A` gives the commutative
algebra `𝟙 ⊞ n` in the centre of the category of modules. Free modules over `A` lift to central
modules over it, the boson becomes the unit, and a fully faithful functor into modules stays so when
no non-zero maps join its values across `n`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits
open scoped MonObj

namespace Canon

universe v u v' u'

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] [Preadditive Q]
  [MonoidalPreadditive Q] [HasFiniteBiproducts Q] {A : Q} [MonObj A] [IsCommMonObj A]

open CentralAlgebra FreeModule

instance : HasBinaryBiproducts (LocalModules A) :=
  hasBinaryBiproducts_of_finite_biproducts _

namespace BosonData

variable (b : BosonData (LocalModules A))

/-- The algebra of a local boson, in the centre of the category of modules. -/
abbrev centralAlgebra : Center (ModuleCompletion (centralOf A)) :=
  LocalModules.centre b.algebra

/-- The projection of the algebra of a local boson to the unit splits its unit. -/
theorem one_fst_hom : one b.centralAlgebra ≫ b.fst.hom = 𝟙 (𝟙_ (ModuleCompletion (centralOf A))) :=
  congrArg (fun g => g.hom) b.inl_fst

/-- A free module crosses the algebra of a local boson by the inverse of their crossing. -/
theorem freeCentre_crossing (X : Q) :
    ((ModuleCompletion.freeCentre A X).2.β b.centralAlgebra.1).hom ≫
      (b.centralAlgebra.2.β (ModuleCompletion.freeCentre A X).1).hom = 𝟙 _ :=
  LocalModules.freeCentre_β_centre b.algebra X

/-- The boson is the unit among the modules over its algebra. -/
theorem nonempty_free_obj_iso_unit :
    Nonempty ((ModuleCompletion.free b.centralAlgebra).obj b.obj.obj ≅
      (ModuleCompletion.free b.centralAlgebra).obj (𝟙_ _)) := by
  have h : (b.inr ⊗ₘ b.inr) ≫ b.mul = b.mulIso.hom ≫ b.inl := by
    refine b.hom_ext ?_ ?_ <;>
      rw [Category.assoc, Category.assoc] <;>
      simp only [mul_fst, mul_snd, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc, inr_fst,
        inr_snd, inl_fst, inl_snd, MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero, id_tensorHom_id, Category.id_comp, Category.comp_id, add_zero,
        zero_add]
  exact ModuleCompletion.nonempty_free_iso_unit (n := b.obj.obj) b.inr.hom
    ((isLocalModule A).ι.mapIso b.mulIso) (congrArg (fun g => g.hom) b.mulIso_assoc)
    (congrArg (fun g => g.hom) h)

/-- A fully faithful functor into modules stays so over the algebra of a local boson when no
non-zero maps join its values across the boson. -/
theorem full_and_faithful_comp_free {D : Type u'} [Category.{v'} D]
    (i : D ⥤ ModuleCompletion (centralOf A)) [i.Full] [i.Faithful]
    (h : ∀ x y (g : i.obj x ⟶ i.obj y ⊗ b.obj.obj), g = 0) :
    (i ⋙ ModuleCompletion.free b.centralAlgebra).Full ∧
      (i ⋙ ModuleCompletion.free b.centralAlgebra).Faithful := by
  have key : ∀ x y (g : i.obj x ⟶ i.obj y ⊗ b.algebra.obj),
      g = g ≫ i.obj y ◁ (b.fst.hom ≫ b.inl.hom) := fun x y g => by
    have h0 := h x y (g ≫ i.obj y ◁ b.snd.hom)
    have ht : b.fst.hom ≫ b.inl.hom + b.snd.hom ≫ b.inr.hom = 𝟙 b.algebra.obj :=
      congrArg (fun g => g.hom) b.total
    conv_lhs => rw [← Category.comp_id g, ← MonoidalCategory.whiskerLeft_id, ← ht,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
      MonoidalCategory.whiskerLeft_comp (i.obj y) b.snd.hom, ← Category.assoc g, h0, zero_comp,
      add_zero]
  exact ModuleCompletion.full_and_faithful_comp_free i b.fst.hom b.one_fst_hom key

end BosonData

end Canon
