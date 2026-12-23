import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalProjection

/-!
# Idempotents of local modules

Averaging over a separable algebra turns a generalised inverse in `C` of a module map into a
module map. So the local projection, when it is not zero, gives a non-zero idempotent absorbing
the double braiding with the algebra, which is a local module.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace Canon

universe v u

namespace FreeModule

open CentralAlgebra

section Average

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Center C} [MonObj A]
  (Δ : A.1 ⟶ A.1 ⊗ A.1)

variable {Δ}

/-- A module map commutes with the comultiplication. -/
theorem map_comp_comul (hl : mul A ≫ Δ = A.1 ◁ Δ ≫ (α_ A.1 A.1 A.1).inv ≫ mul A ▷ A.1)
    {X Y : FreeModule A} (f : X ⟶ Y) :
    f.map ≫ Y.of ◁ Δ ≫ (α_ Y.of A.1 A.1).inv =
      X.of ◁ Δ ≫ (α_ X.of A.1 A.1).inv ≫ f.map ▷ A.1 := by
  obtain ⟨f, rfl⟩ := (homEquiv X Y).symm.surjective f
  simp only [homEquiv_symm_apply, extend_map]
  calc _ = f ▷ A.1 ⊗≫ Y.of ◁ (mul A ≫ Δ) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ A.1 ≫ (Y.of ⊗ A.1) ◁ Δ) ⊗≫ Y.of ◁ mul A ▷ A.1 ⊗≫ 𝟙 _ := by
        rw [hl]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Over a separable algebra a generalised inverse in `C` of a module map gives one of module
maps. -/
theorem exists_comp_comp_eq_self (hl : mul A ≫ Δ = A.1 ◁ Δ ≫ (α_ A.1 A.1 A.1).inv ≫ mul A ▷ A.1)
    (hr : mul A ≫ Δ = Δ ▷ A.1 ≫ (α_ A.1 A.1 A.1).hom ≫ A.1 ◁ mul A)
    (hs : Δ ≫ mul A = 𝟙 A.1) {X Y : FreeModule A} (f : X ⟶ Y) (g : Y.of ⊗ A.1 ⟶ X.of ⊗ A.1)
    (hg : f.map ≫ g ≫ f.map = f.map) : f ≫ average Δ hr g ≫ f = f := by
  ext
  simp only [comp_map, average, Category.assoc]
  rw [← f.comm, reassoc_of% (map_comp_comul hl f)]
  calc _ = X.of ◁ Δ ≫ (α_ X.of A.1 A.1).inv ≫ (f.map ≫ g ≫ f.map) ▷ A.1 ≫
        (α_ Y.of A.1 A.1).hom ≫ Y.of ◁ mul A := by simp
    _ = X.of ◁ (Δ ≫ mul A) ≫ f.map := by
        rw [hg, f.comm]; simp
    _ = _ := by rw [hs]; simp

end Average

section Local

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

omit [IsCommMonObj A] in
/-- An absorbing module map with a generalised inverse gives an absorbing idempotent fixing it. -/
theorem AbsorbsMonodromy.exists_idempotent {X Y : FreeModule (centralOf A)} {f : X ⟶ Y}
    (hf : AbsorbsMonodromy f) {g : Y ⟶ X} (hg : f ≫ g ≫ f = f) :
    ∃ e : X ⟶ X, e ≫ e = e ∧ AbsorbsMonodromy e ∧ e ≫ f = f :=
  ⟨f ≫ g, by rw [Category.assoc, ← Category.assoc g f g, ← Category.assoc f (g ≫ f) g, hg],
    hf.comp g, by rw [Category.assoc, hg]⟩

end Local

end FreeModule

end Canon
