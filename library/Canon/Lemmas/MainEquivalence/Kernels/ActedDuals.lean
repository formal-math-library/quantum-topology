import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients

/-!
# Dual objects and actions

Let `Y` and `Y'` be dual objects of a monoidal category.  Arrows from `Y' ⊗ X` to `Z` are the same
as arrows from `X` to `Y ⊗ Z`.  Monoidal functors respect this, also when a second functor carries
the values of a first one to those of a third.  So arrows that respect an action stay such when an
object with a dual, on which the action is trivial, moves to the other side.

See more: Etingof, Gelaki, Nikshych and Ostrik, *Tensor categories*, Section 2.10.

## Main results

* `SatakeTheory.MainEquivalence.map_tensorLeftHomEquiv_comp`: composites of monoidal functors.
* `SatakeTheory.MainEquivalence.comp_map_tensorLeftHomEquiv`: arrows that respect an action.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E]

/-- Isomorphic dual pairs. -/
theorem tensorLeftHomEquiv_comp_whiskerRight {Y Y' V V' X Z : C} [ExactPairing Y Y']
    [ExactPairing V V'] (a : Y ≅ V) (a' : Y' ≅ V') (h : η_ Y Y' ≫ (a.hom ⊗ₘ a'.hom) = η_ V V')
    (b : Y' ⊗ X ⟶ Z) : tensorLeftHomEquiv X Y Y' Z b ≫ a.hom ▷ Z =
      tensorLeftHomEquiv X V V' Z (a'.inv ▷ X ≫ b) := by
  rw [tensorHom_def] at h
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, ← h, Category.assoc, comp_whiskerRight,
    whisker_exchange, associator_naturality_middle_assoc, associator_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp, hom_inv_whiskerRight_assoc]

/-- Moving an object with a dual to the other side is natural in the source. -/
theorem comp_tensorLeftHomEquiv {X X' Y Y' Z : C} [ExactPairing Y Y'] (f : X ⟶ X')
    (g : Y' ⊗ X' ⟶ Z) :
    f ≫ tensorLeftHomEquiv X' Y Y' Z g = tensorLeftHomEquiv X Y Y' Z (Y' ◁ f ≫ g) := by
  rw [← Equiv.symm_apply_eq, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]

variable {P : C ⥤ D} [P.Monoidal] {Y Y' : C} [ExactPairing Y Y']

/-- **Composites of monoidal functors** respect moving an object with a dual to the other side. -/
theorem map_tensorLeftHomEquiv_comp {F : D ⥤ E} [F.Monoidal] {P' : C ⥤ E} [P'.Monoidal]
    (i : P ⋙ F ≅ P') [NatTrans.IsMonoidal i.hom] {X Z : D} (b : P.obj Y' ⊗ X ⟶ Z) :
    letI := Functor.Monoidal.mapExactPairing P Y Y'
    letI := Functor.Monoidal.mapExactPairing P' Y Y'
    F.map (tensorLeftHomEquiv X (P.obj Y) (P.obj Y') Z b) ≫ δ F _ _ ≫ i.hom.app Y ▷ F.obj Z =
      tensorLeftHomEquiv (F.obj X) (P'.obj Y) (P'.obj Y') (F.obj Z)
        (i.inv.app Y' ▷ F.obj X ≫ μ F _ _ ≫ F.map b) := by
  let := Functor.Monoidal.mapExactPairing P Y Y'
  let := Functor.Monoidal.mapExactPairing P' Y Y'
  let := Functor.Monoidal.mapExactPairing F (P.obj Y) (P.obj Y')
  let a : F.obj (P.obj Y) ≅ P'.obj Y := i.app Y
  let a' : F.obj (P.obj Y') ≅ P'.obj Y' := i.app Y'
  have h : η_ (F.obj (P.obj Y)) (F.obj (P.obj Y')) ≫ (a.hom ⊗ₘ a'.hom) =
      η_ (P'.obj Y) (P'.obj Y') := by
    have h₁ := NatTrans.IsMonoidal.unit (τ := i.hom)
    have h₂ := NatTrans.IsMonoidal.tensor (τ := i.hom) Y Y'
    have h₃ := i.hom.naturality (η_ Y Y')
    rw [comp_ε, Category.assoc] at h₁
    rw [comp_μ, Category.assoc] at h₂
    dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃
    have h₄ : F.map (δ P Y Y') ≫ δ F _ _ ≫ (i.hom.app Y ⊗ₘ i.hom.app Y') =
        i.hom.app _ ≫ δ P' Y Y' := by
      rw [← cancel_mono (μ P' Y Y')]
      simp only [Category.assoc, ← h₂, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ,
        ← Functor.map_comp_assoc]
      simp
    change (ε F ≫ F.map (ε P ≫ P.map (η_ Y Y') ≫ δ P Y Y') ≫ δ F _ _) ≫ _ =
      ε P' ≫ P'.map (η_ Y Y') ≫ δ P' Y Y'
    simp only [Functor.map_comp, Category.assoc, a, a', Iso.app_hom, h₄, reassoc_of% h₃,
      reassoc_of% h₁]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.hom ▷ F.obj Z)
    (map_tensorLeftHomEquiv F b))).trans (tensorLeftHomEquiv_comp_whiskerRight a a' h _)

/-- **Arrows that respect an action** stay such when an object with a dual moves to the other
side. -/
theorem comp_map_tensorLeftHomEquiv {R : D ⥤ D} [R.Monoidal] (i : P ⋙ R ≅ P)
    [NatTrans.IsMonoidal i.hom] {M N : D} {b : P.obj Y' ⊗ M ⟶ N} {m : M ⟶ R.obj M}
    {n : N ⟶ R.obj N} (h : (i.inv.app Y' ⊗ₘ m) ≫ μ R _ _ ≫ R.map b = b ≫ n) :
    letI := Functor.Monoidal.mapExactPairing P Y Y'
    m ≫ R.map (tensorLeftHomEquiv M (P.obj Y) (P.obj Y') N b) =
      tensorLeftHomEquiv M (P.obj Y) (P.obj Y') N b ≫ (i.inv.app Y ⊗ₘ n) ≫ μ R _ _ := by
  let := Functor.Monoidal.mapExactPairing P Y Y'
  have h₁ : (i.inv.app Y ⊗ₘ n) ≫ i.hom.app Y ▷ R.obj N = P.obj Y ◁ n := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom]
    simp
  rw [← cancel_mono (δ R (P.obj Y) N ≫ i.hom.app Y ▷ R.obj N), Category.assoc,
    map_tensorLeftHomEquiv_comp i b, comp_tensorLeftHomEquiv, ← tensorHom_def'_assoc, h]
  simp [h₁, tensorLeftHomEquiv_naturality]

end SatakeTheory.MainEquivalence
