/-
Products of free modules and of induced modules of equivariant objects.
-/
import Canon.Lemmas.Published5.FreeEquivariantTensor
import Canon.Lemmas.Published5.InducedModuleTensor

/-!
# The isomorphism of free modules with induced modules and the tensor products

Let a finite group `G` act on a linear monoidal category and let `A` be the algebra of functions on
`G` in the category of equivariant objects. The free module `A ⊗ Y` on an equivariant object is the
direct sum of the translates of `Y`, and this isomorphism is compatible with the products and units
of free modules and of induced modules.

* `Published5.IsRepCentralFunctor.freeObjIso`: the isomorphism.
* `Published5.freeProduct_freeObjIso`: products go to products.
* `Published5.one_freeObjIso`: the unit goes to the unit.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A X Y X' Y' : C} {m : A ⊗ A ⟶ A}
  {ev : A ⟶ 𝟙_ C} (hev : m ≫ ev = (ev ⊗ₘ ev) ≫ (λ_ (𝟙_ C)).hom) {b : X ⊗ A ⟶ A ⊗ X}
  (hb : b ≫ ev ▷ X ≫ (λ_ X).hom = X ◁ ev ≫ (ρ_ X).hom)

include hev hb in
/-- Evaluation of functions is compatible with the product of free modules. -/
theorem product_eval {Z : C} (f : X ⟶ X') (g : Y ⟶ Y') (q : X' ⊗ Y' ⟶ Z) :
    ((α_ (A ⊗ X) A Y).inv ≫ ((α_ A X A).hom ≫ A ◁ b ≫ (α_ A A X).inv ≫ m ▷ X) ▷ Y ≫
      (α_ A X Y).hom) ≫ (ev ⊗ₘ (f ⊗ₘ g) ≫ q) ≫ (λ_ Z).hom =
        ((ev ⊗ₘ f) ≫ (λ_ X').hom ⊗ₘ (ev ⊗ₘ g) ≫ (λ_ Y').hom) ≫ q := by
  have h1 : (α_ A X A).hom ≫ A ◁ b ≫ (α_ A A X).inv ≫ m ▷ X ≫ ev ▷ X ≫ (λ_ X).hom =
      (ev ▷ X ≫ (λ_ X).hom) ▷ A ≫ X ◁ ev ≫ (ρ_ X).hom := by
    rw [← hb, ← comp_whiskerRight_assoc, hev, MonoidalCategory.tensorHom_def]
    calc _ = 𝟙 ((A ⊗ X) ⊗ A) ⊗≫ (A ◁ b ≫ ev ▷ (A ⊗ X)) ⊗≫ ev ▷ X ⊗≫ 𝟙 X := by monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  have h2 : (ev ▷ X ≫ (λ_ X).hom) ⊗ₘ (ev ▷ Y ≫ (λ_ Y).hom) =
      (α_ _ _ _).inv ≫ ((ev ▷ X ≫ (λ_ X).hom) ▷ A ≫ X ◁ ev ≫ (ρ_ X).hom) ▷ Y := by
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  have h3 {W W' : C} (r : W ⟶ W') : (ev ⊗ₘ r) ≫ (λ_ W').hom = (ev ▷ W ≫ (λ_ W).hom) ≫ r := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]
  rw [h3, h3 f, h3 g, ← tensorHom_comp_tensorHom, h2, ← h1]
  monoidal

end Generic

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e)

namespace IsRepCentralFunctor

include h in
/-- The value at `a` of the right translate by `g` of a function is its value at `a * g`. -/
theorem regularTranslationAut_eval (a g : G) :
    (regularTranslationAut Φ g).hom.1 ≫ h.eval a = h.eval (a * g) :=
  h.hom_ext fun f => by
    have h1 : point (Φ := Φ) e (fun t => f (t * g)) =
        point e f ≫ (regularTranslationAut Φ g).hom.1 :=
      h.isRepEmbeddingVia.1 _ _ (Rep.FinDim.regularAlgebraTranslation k G g).hom f
    rw [← reassoc_of% h1, point_eval, point_eval]

variable [HasFiniteBiproducts C] [MonoidalPreadditive C]

open Classical in
/-- For an equivariant object `Y` with structure `u_g : T_g Y ≅ Y`, the isomorphism from `A ⊗ Y` to
the direct sum of the translates of `Y` whose component at `g` is evaluation of functions at `g`,
tensored with the inverse of `u_g`. -/
def freeObjIso (Y : Equivariant T) :
    Φ.regularAlgebra.X.obj ⊗ Y.obj ≅ ⨁ fun g => (T.F g).obj Y.obj where
  hom := biproduct.lift fun g => (h.eval g ⊗ₘ (Y.u g).inv) ≫ (λ_ _).hom
  inv := biproduct.desc fun g => (Y.u g).hom ≫ (λ_ _).inv ≫ point e (Pi.single g 1) ▷ Y.obj
  hom_inv_id := by
    have := Fintype.ofFinite G
    rw [lift_desc, ← id_whiskerRight, ← h.sum_eval_point]
    simp [sum_whiskerRight, MonoidalCategory.tensorHom_def]
  inv_hom_id := biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun g' => by
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π,
      whiskerRight_comp_tensorHom_assoc, point_eval]
    by_cases hg : g = g'
    · subst hg
      simp
    · simp [biproduct.ι_π_ne _ hg, Ne.symm hg]

/-- The component at `g` of the isomorphism from `A ⊗ Y` to the direct sum of the translates. -/
@[reassoc]
theorem freeObjIso_π (Y : Equivariant T) (g : G) :
    (h.freeObjIso Y).hom ≫ biproduct.π (fun g => (T.F g).obj Y.obj) g =
      (h.eval g ⊗ₘ (Y.u g).inv) ≫ (λ_ _).hom :=
  biproduct.lift_π _ _

/-- The component at `g` of the isomorphism takes `f ⊗ y` to `f g • u_g⁻¹ y`. -/
theorem point_freeObjIso [MonoidalLinear k C] (Y : Equivariant T) (f : G → k) (g : G) :
    (λ_ Y.obj).inv ≫ point (Φ := Φ) e f ▷ Y.obj ≫ (h.freeObjIso Y).hom ≫
      biproduct.π (fun g => (T.F g).obj Y.obj) g = f g • (Y.u g).inv := by
  rw [h.freeObjIso_π, whiskerRight_comp_tensorHom_assoc, h.point_eval]
  simp [MonoidalCategory.tensorHom_def]

variable [∀ g, (T.F g).Additive]

/-- The isomorphism from `A ⊗ Y` to the direct sum of the translates of `Y` is a morphism of
equivariant objects. -/
theorem isHom_freeObjIso (Y : Equivariant T) :
    Equivariant.IsHom (Φ.regularAlgebra.X ⊗ Y) (inductionObj T Y.obj) (h.freeObjIso Y).hom :=
  isHom_inductionObj _ fun a g => by
    have h1 : (Y.u a).hom ≫ (Y.u (a * g)).inv =
        (T.F a).map (Y.u g).inv ≫ (T.γ a g).hom.app Y.obj := by
      rw [Iso.comp_inv_eq, Category.assoc, ← Y.comm a g, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    change (δ (T.F a) _ _ ≫ ((Φ.regularAlgebra.X.u a).hom ⊗ₘ (Y.u a).hom)) ≫ _ = _
    rw [freeObjIso_π, freeObjIso_π, Category.assoc, tensorHom_comp_tensorHom_assoc, h.u_eval a g,
      h1, ← tensorHom_comp_tensorHom_assoc, δ_natural_assoc, MonoidalCategory.tensorHom_def (η _),
      Category.assoc, leftUnitor_naturality, Functor.OplaxMonoidal.left_unitality_hom_assoc,
      Functor.map_comp_assoc]

end IsRepCentralFunctor

variable [HasFiniteBiproducts C] [MonoidalPreadditive C] [∀ g, (T.F g).Additive]

/-- The isomorphism from a free module takes products of functions to products of families. -/
theorem freeProduct_freeObjIso (X Y : Equivariant T) :
    (freeProduct Φ X Y).1 ≫ (h.freeObjIso (X ⊗ Y)).hom =
      ((h.freeObjIso X).hom ⊗ₘ (h.freeObjIso Y).hom) ≫ (inductionTensor T X.obj Y.obj).1 := by
  refine biproduct.hom_ext _ _ fun g => ?_
  have hb : (Φ.regularBraiding X).inv.1 ≫ h.eval g ▷ X.obj ≫ (λ_ X.obj).hom =
      X.obj ◁ h.eval g ≫ (ρ_ X.obj).hom := by
    have h1 : (Φ.regularBraiding X).inv.1 ≫ (Φ.regularBraiding X).hom.1 = 𝟙 _ :=
      congrArg Subtype.val (Φ.regularBraiding X).inv_hom_id
    rw [← h.regularBraiding_eval, reassoc_of% h1]
  have h1 : ((X ⊗ Y).u g).inv = ((X.u g).inv ⊗ₘ (Y.u g).inv) ≫ μ (T.F g) X.obj Y.obj := by
    rfl
  have h2 := product_eval (h.mul_eval g) hb (X.u g).inv (Y.u g).inv (μ (T.F g) X.obj Y.obj)
  have h3 : ((h.freeObjIso X).hom ⊗ₘ (h.freeObjIso Y).hom) ≫ (inductionTensor T X.obj Y.obj).1 ≫
      biproduct.π (fun g => (T.F g).obj (X.obj ⊗ Y.obj)) g =
      ((h.eval g ⊗ₘ (X.u g).inv) ≫ (λ_ _).hom ⊗ₘ (h.eval g ⊗ₘ (Y.u g).inv) ≫ (λ_ _).hom) ≫
        μ (T.F g) X.obj Y.obj := by
    rw [inductionTensor_π, tensorHom_comp_tensorHom_assoc, h.freeObjIso_π, h.freeObjIso_π]
  exact (Category.assoc _ _ _).trans ((congrArg ((freeProduct Φ X Y).1 ≫ ·)
    ((h.freeObjIso_π (X ⊗ Y) g).trans (congrArg (fun r => (h.eval g ⊗ₘ r) ≫ (λ_ _).hom) h1))).trans
      (h2.trans (h3.symm.trans (Category.assoc _ _ _).symm)))

/-- The isomorphism from a free module takes the constant function `1` to the constant family. -/
theorem one_freeObjIso : ((λ_ (𝟙_ C)).inv ≫ (MonObj.one (X := Φ.regularAlgebra.X)).1 ▷ 𝟙_ C) ≫
    (h.freeObjIso (𝟙_ _)).hom = (inductionUnit T).1 := by
  refine biproduct.hom_ext _ _ fun g => ?_
  refine Eq.trans ?_ (inductionUnit_π T g).symm
  have h1 {X : C} (f : 𝟙_ C ⟶ X) : (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ X).hom = f := by simp
  rw [Category.assoc, Category.assoc, h.freeObjIso_π, whiskerRight_comp_tensorHom_assoc, h.one_eval]
  exact h1 (ε (T.F g))

end Published5

end
