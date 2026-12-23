import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding

/-!
# Actions of endomorphisms of the unit object commute

Let `e : x ⟶ 1` be a 1-morphism along which, after tensoring with the unit, 2-cells into the
identity of `x` can be lifted. Then any two 2-cells `e ≫ u ⟶ e` and `e ≫ v ⟶ e` commute up to the
braiding of `u` and `v`. This is the Eckmann–Hilton argument: the lift of the second is a 2-cell
into an identity and so commutes with every 2-cell.
-/

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData BicatSquare

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- If the 2-cells into `e ⊗ 1` from an action of `v` lift along it, then any action of `v` on `e`
commutes with any action of `u`. -/
theorem comp_eq_braiding_comp {x : B} {e : x ⟶ unit} {u v : (unit : B) ⟶ unit} (f : e ≫ u ⟶ e)
    (g : e ≫ v ⟶ e)
    (hv : ∀ h : tensorHom (𝟙 x) v ≫ tensorHom e (𝟙 unit) ⟶ tensorHom e (𝟙 unit),
      ∃ b : tensorHom (𝟙 x) v ⟶ 𝟙 _,
        b ▷ tensorHom e (𝟙 unit) ≫ (λ_ (tensorHom e (𝟙 unit))).hom = h) :
    f ▷ v ≫ g =
      (α_ e u v).hom ≫ e ◁ (endUnitBraiding u v).hom ≫ (α_ e v u).inv ≫ g ▷ u ≫ f := by
  let E := tensorHom e (𝟙 (unit : B))
  let f' := (compTensorRight e u (unit : B)).hom ≫ tensorHom₂ f (𝟙 (𝟙 unit))
  have hf : IsNatural (BicatSquare.comp (rightUnitorNat e) (rightUnitorNat u)) (rightUnitorNat e)
      f f' := by
    have h := (isNatural_rightUnitorNat_comp e u).trans (isNatural_rightUnitorNat f)
    simpa only [Category.id_comp] using h
  obtain ⟨g', hg'⟩ := WeakInverse.exists_whiskerLeft_eq
    (WeakInverse.ofEquivalence (rightUnitor x))
    ((BicatSquare.comp (rightUnitorNat e) (unitSquareSnd v)).inv ≫
      g ▷ (rightUnitor (unit : B)).hom ≫ (rightUnitorNat e).hom)
  have hg : IsNatural (BicatSquare.comp (rightUnitorNat e) (unitSquareSnd v)) (rightUnitorNat e)
      g g' := by
    rw [IsNatural, hg', Iso.hom_inv_id_assoc]
  obtain ⟨b, hb⟩ := hv ((interchange e v).inv ≫ g')
  have hg₂ : g' = (interchange e v).hom ≫ b ▷ E ≫ (λ_ E).hom := by
    rw [hb, Iso.hom_inv_id_assoc]
  have hf₂ : f' ▷ tensorHom (𝟙 unit) v ≫ (interchange e v).hom =
      (BicatSquare.comp (u := tensorHom (𝟙 x) v) (v := tensorHom (𝟙 unit) v)
        (w := tensorHom (𝟙 unit) v) (interchange e v) (interchange u v)).hom ≫
        tensorHom (𝟙 x) v ◁ f' :=
    (isNatural_interchange_comp e u v).trans (isNatural_interchange f v)
  have key : f' ▷ tensorHom (𝟙 unit) v ≫ g' =
      (α_ _ _ _).hom ≫ E ◁ (interchange u v).hom ≫ (α_ _ _ _).inv ≫
        g' ▷ tensorHom u (𝟙 unit) ≫ f' := by
    rw [hg₂, reassoc_of% hf₂, ← Category.assoc (tensorHom (𝟙 x) v ◁ f'), whisker_exchange]
    dsimp only [BicatSquare.comp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    simp [E]
  have r₀ := isNatural_refl (unitSquareSnd v)
  have r₁ := isNatural_refl (rightUnitorNat u)
  have h₁ := (hf.comp r₀).trans hg
  have h₂ := (isNatural_comp_assoc (rightUnitorNat e) (rightUnitorNat u) (unitSquareSnd v)).trans
    (((isNatural_refl (rightUnitorNat e)).comp (isNatural_endUnitBraiding u v)).trans
      ((IsNatural.inv_cells (p := α_ e v u) (q := α_ _ _ _)
          (isNatural_comp_assoc (rightUnitorNat e) (unitSquareSnd v) (rightUnitorNat u))).trans
        ((hg.comp r₁).trans hf)))
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
    at h₁ h₂
  rw [key] at h₁
  exact h₁.unique unitInverse h₂

end Canon.SymmetricMonoidalBicategory
