/-
Pushing modules over a regular algebra forward along a braided functor.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleGrading
import Canon.Lemmas.TensorCat.Gauging.SplittingMap

/-!
# Modules pushed forward along a braided functor

Let `T` and `T'` be central functors from the representations of a finite group `G` to `D` and
`D'`, with algebras `A` and `A'`, let `F : D ⥤ D'` be a monoidal functor and `φ : A' ≅ F A` an
isomorphism of algebras.  An `A`-module `M` gives the `A'`-module `F M`.  When `F` is braided, the
half-braidings at the algebras are the braidings and `φ` commutes with the translations, this
commutes with the translations, carries the right actions to the right actions and preserves the
degrees.

## Main definitions

* `TensorCat.Gauging.AlgebraMap`: the algebra isomorphism `φ` compatible with the translations.
* `TensorCat.Gauging.AlgebraMap.mapMod`: the functor on modules.
* `TensorCat.Gauging.AlgebraMap.mapTranslationIso`: it commutes with the translations.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D']

/-- An isomorphism of the regular algebra of `T'` with the image under `F` of that of `T`, as
algebras, that commutes with the translations. -/
structure AlgebraMap (F : D ⥤ D') [F.Monoidal] (T : CentralFunctor (Rep.FinDim k G) D)
    (T' : CentralFunctor (Rep.FinDim k G) D') where
  /-- The isomorphism. -/
  φ : T'.regularAlgebra.X ≅ F.obj T.regularAlgebra.X
  /-- It carries the unit to the unit. -/
  one : η[T'.regularAlgebra.X] ≫ φ.hom = ε F ≫ F.map η[T.regularAlgebra.X]
  /-- It carries the product to the product. -/
  mul : μ[T'.regularAlgebra.X] ≫ φ.hom =
    (φ.hom ⊗ₘ φ.hom) ≫ Functor.LaxMonoidal.μ F T.regularAlgebra.X T.regularAlgebra.X ≫
      F.map μ[T.regularAlgebra.X]
  /-- It commutes with the translations. -/
  translation (g : G) : (T'.regularTranslation g).hom ≫ φ.hom =
    φ.hom ≫ F.map (T.regularTranslation g).hom

variable {F : D ⥤ D'} [F.Monoidal] {T : CentralFunctor (Rep.FinDim k G) D}
  {T' : CentralFunctor (Rep.FinDim k G) D'} (P : AlgebraMap F T T')

namespace AlgebraMap

/-- The module `F M` over the algebra of `T'`. -/
def mapObj (M : Mod D T.regularAlgebra.X) : Mod D' T'.regularAlgebra.X :=
  letI : ModObj T'.regularAlgebra.X (F.obj M.X) :=
    { smul := P.φ.hom ▷ F.obj M.X ≫ Functor.LaxMonoidal.μ F T.regularAlgebra.X M.X ≫
        F.map (ModObj.smul (M := T.regularAlgebra.X) (X := M.X))
      one_smul := by
        change η[T'.regularAlgebra.X] ▷ F.obj M.X ≫ _ = (λ_ _).hom
        rw [← comp_whiskerRight_assoc, P.one, comp_whiskerRight_assoc,
          μ_natural_left_assoc, ← F.map_comp]
        have h1 : η[T.regularAlgebra.X] ▷ M.X ≫
            ModObj.smul (M := T.regularAlgebra.X) (X := M.X) = (λ_ M.X).hom :=
          ModObj.one_smul (M := T.regularAlgebra.X) M.X
        rw [h1, Functor.LaxMonoidal.left_unitality]
      mul_smul := by
        change μ[T'.regularAlgebra.X] ▷ F.obj M.X ≫ _ = (α_ _ _ _).hom ≫
          T'.regularAlgebra.X ◁ (P.φ.hom ▷ F.obj M.X ≫ Functor.LaxMonoidal.μ F T.regularAlgebra.X M.X ≫
            F.map (ModObj.smul (M := T.regularAlgebra.X) (X := M.X))) ≫ _
        have hm : μ[T.regularAlgebra.X] ▷ M.X ≫
            ModObj.smul (M := T.regularAlgebra.X) (X := M.X) = (α_ _ _ _).hom ≫
              T.regularAlgebra.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ≫
                ModObj.smul (M := T.regularAlgebra.X) (X := M.X) :=
          ModObj.mul_smul (M := T.regularAlgebra.X) M.X
        rw [← comp_whiskerRight_assoc, P.mul]
        simp only [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, hm]
        simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
          MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc]
        conv_rhs => rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
        simp only [associator_naturality_middle_assoc,
          associator_naturality_left_assoc] }
  ⟨F.obj M.X⟩

/-- A morphism of modules gives a morphism of the pushed forward modules. -/
theorem map_smul_comp {M N : Mod D T.regularAlgebra.X} (f : M ⟶ N) :
    ModObj.smul (M := T'.regularAlgebra.X) (X := (P.mapObj M).X) ≫ F.map f.hom =
      T'.regularAlgebra.X ◁ F.map f.hom ≫
        ModObj.smul (M := T'.regularAlgebra.X) (X := (P.mapObj N).X) := by
  have hf : ModObj.smul (M := T.regularAlgebra.X) (X := M.X) ≫ f.hom =
      T.regularAlgebra.X ◁ f.hom ≫ ModObj.smul (M := T.regularAlgebra.X) (X := N.X) :=
    IsModHom.smul_hom (A := T.regularAlgebra.X) (f := f.hom)
  change (P.φ.hom ▷ F.obj M.X ≫ _ ≫ _) ≫ F.map f.hom =
    T'.regularAlgebra.X ◁ F.map f.hom ≫ P.φ.hom ▷ F.obj N.X ≫ _ ≫ _
  simp only [Category.assoc, whisker_exchange_assoc, μ_natural_right_assoc, ← F.map_comp, hf]

/-- The functor that pushes modules forward. -/
def mapMod : Mod D T.regularAlgebra.X ⥤ Mod D' T'.regularAlgebra.X where
  obj := P.mapObj
  map f := Mod.Hom.mk' (F.map f.hom) (P.map_smul_comp f)
  map_id _ := Mod.hom_ext _ _ (F.map_id _)
  map_comp _ _ := Mod.hom_ext _ _ (F.map_comp _ _)

/-- Pushing forward commutes with the translations, by the identity of the underlying objects. -/
def mapTranslationIso (g : G) :
    T.translationFunctor g ⋙ P.mapMod ≅ P.mapMod ⋙ T'.translationFunctor g :=
  have h : ∀ M : Mod D T.regularAlgebra.X,
      ModObj.smul (M := T'.regularAlgebra.X)
          (X := (P.mapObj ((T.translationFunctor g).obj M)).X) =
        ModObj.smul (M := T'.regularAlgebra.X)
          (X := ((T'.translationFunctor g).obj (P.mapObj M)).X) := fun M => by
    change P.φ.hom ▷ F.obj M.X ≫ Functor.LaxMonoidal.μ F T.regularAlgebra.X M.X ≫
        F.map ((T.regularTranslation g⁻¹).hom ▷ M.X ≫
          ModObj.smul (M := T.regularAlgebra.X) (X := M.X)) =
      (T'.regularTranslation g⁻¹).hom ▷ F.obj M.X ≫
        P.φ.hom ▷ F.obj M.X ≫ Functor.LaxMonoidal.μ F T.regularAlgebra.X M.X ≫
          F.map (ModObj.smul (M := T.regularAlgebra.X) (X := M.X))
    rw [← comp_whiskerRight_assoc _ P.φ.hom, P.translation, comp_whiskerRight_assoc,
      μ_natural_left_assoc, F.map_comp]
  NatIso.ofComponents
    (fun M =>
      { hom := Mod.Hom.mk' (𝟙 (F.obj M.X)) (((Category.comp_id _).trans (h M)).trans
          ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.id_comp _)).symm)
        inv := Mod.Hom.mk' (𝟙 (F.obj M.X)) (((Category.comp_id _).trans (h M).symm).trans
          ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.id_comp _)).symm)
        hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
        inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) })
    fun f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

end AlgebraMap

section Braided

variable [BraidedCategory D] [BraidedCategory D'] {F : D ⥤ D'} [F.Braided]

omit [Finite G] in
/-- A braided functor carries an action through the inverse braiding to one. -/
theorem braiding_inv_map_act {A M : D} {A' : D'} (φ : A' ⟶ F.obj A) (l : A ⊗ M ⟶ M) :
    (β_ A' (F.obj M)).inv ≫ φ ▷ F.obj M ≫ Functor.LaxMonoidal.μ F A M ≫ F.map l =
      F.obj M ◁ φ ≫ Functor.LaxMonoidal.μ F M A ≫ F.map ((β_ A M).inv ≫ l) := by
  rw [← Category.assoc (β_ _ _).inv, ← braiding_inv_naturality_right, Category.assoc, F.map_comp]
  congr 1
  rw [Iso.inv_comp_eq, ← Functor.LaxBraided.braided_assoc, ← F.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

omit [Finite G] in
/-- A braided functor carries a twisted action to a twisted action. -/
theorem IsTwisted.map {A M : D} {A' : D'} {σ : A ⟶ A} {a : M ⊗ A ⟶ M} (ha : IsTwisted σ a)
    {φ : A' ⟶ F.obj A} {τ : A' ⟶ A'} (hτ : τ ≫ φ = φ ≫ F.map σ) :
    IsTwisted τ (F.obj M ◁ φ ≫ Functor.LaxMonoidal.μ F M A ≫ F.map a) := by
  unfold IsTwisted monodromyAct at ha ⊢
  rw [← Category.assoc, ← Pivotal.monodromy_naturality_right, Category.assoc, monodromy_map]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
  rw [← F.map_comp, ha, F.map_comp, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hτ]

variable {T : CentralFunctor (Rep.FinDim k G) D} {T' : CentralFunctor (Rep.FinDim k G) D'}
  (P : AlgebraMap F T T')
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  (hβ' : ∀ X : D', T'.regularBraiding X = β_ T'.regularAlgebra.X X)

include hβ hβ' in
/-- A braided functor carries the right action to the right action. -/
theorem AlgebraMap.regularRightAction_mapObj (M : Mod D T.regularAlgebra.X) :
    T'.regularRightAction (P.mapObj M) =
      F.obj M.X ◁ P.φ.hom ≫ Functor.LaxMonoidal.μ F M.X T.regularAlgebra.X ≫
        F.map (T.regularRightAction M) := by
  rw [regularRightAction_eq hβ', regularRightAction_eq hβ]
  exact braiding_inv_map_act P.φ.hom (ModObj.smul (M := T.regularAlgebra.X) (X := M.X))

include hβ hβ' in
/-- A braided functor preserves the degrees. -/
theorem AlgebraMap.isTwisted_mapObj {g : G} {M : Mod D T.regularAlgebra.X}
    (hM : IsTwisted (translationEnd T g) (T.regularRightAction M)) :
    IsTwisted (translationEnd T' g) (T'.regularRightAction (P.mapObj M)) := by
  rw [P.regularRightAction_mapObj hβ hβ']
  exact IsTwisted.map hM (P.translation g⁻¹)

end Braided

end TensorCat.Gauging
