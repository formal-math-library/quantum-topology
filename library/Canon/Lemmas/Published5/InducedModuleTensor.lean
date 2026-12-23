/-
The tensor product over the functions on a group of two induced modules.
-/
import Canon.Lemmas.Published5.InductionMonoidal
import Canon.Lemmas.Published5.MonoidalComp
import Canon.Published5.InducedModule

/-!
# Tensor products of induced modules

The tensor product over the algebra `A` of functions on `G` of the modules induced from `X` and `Y`
is a coequalizer of the two actions of `A` on `Ind X ⊗ Ind Y`. The canonical map to `Ind (X ⊗ Y)`
is another such coequalizer, with the section that includes `T_g (X ⊗ Y)` as `T_g X ⊗ T_g Y`.

* `Published5.IsRepCentralFunctor.exists_iso_of_isColimit`: the two coequalizers are isomorphic as
  modules.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e)

section Braiding

variable [MonoidalPreadditive C]

include h in
/-- Morphisms out of `A ⊗ Y` are determined on the functions that are `1` at one element of `G`. -/
theorem hom_ext_whiskerRight [DecidableEq G] {X Y : C} {a b : Φ.regularAlgebra.X.obj ⊗ Y ⟶ X}
    (hab : ∀ g, point e (Pi.single g 1) ▷ Y ≫ a = point e (Pi.single g 1) ▷ Y ≫ b) : a = b := by
  have := Fintype.ofFinite G
  rw [← Category.id_comp a, ← Category.id_comp b, ← id_whiskerRight, ← h.sum_eval_point]
  simp only [sum_whiskerRight, comp_whiskerRight, Preadditive.sum_comp, Category.assoc, hab]

/-- The half-braiding of `A` carries evaluation at `g` on the left to evaluation on the right. -/
theorem regularBraiding_eval (Y : Equivariant T) (g : G) :
    (Φ.regularBraiding Y).hom.1 ≫ Y.obj ◁ h.eval g ≫ (ρ_ Y.obj).hom =
      h.eval g ▷ Y.obj ≫ (λ_ Y.obj).hom := by
  classical
  refine h.hom_ext_whiskerRight fun g' => ?_
  have h1 := h.whiskerRight_halfBraiding (Rep.FinDim.regularAlgebraMon k G).X (Pi.single g' 1) Y
  change point e (Pi.single g' 1) ▷ Y.obj ≫ (Φ.regularBraiding Y).hom.1 =
    _ ≫ _ ≫ Y.obj ◁ point e (Pi.single g' 1) at h1
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, h.point_eval]
  obtain rfl | hg := eq_or_ne g g'
  · simp
  · simp [Pi.single_eq_of_ne hg]

end Braiding

variable [HasFiniteBiproducts C]

/-- The function which is `1` at `g` and `0` elsewhere acts on an induced object as the projection
onto the summand of `g`. -/
theorem point_smul [DecidableEq G] [MonoidalPreadditive C] (Y : C) (g : G) :
    (λ_ _).inv ≫ point e (Pi.single g 1) ▷ _ ≫ h.smul Y =
      biproduct.π (fun g => (T.F g).obj Y) g ≫ biproduct.ι (fun g => (T.F g).obj Y) g :=
  biproduct.hom_ext _ _ fun g' => by
    rw [Category.assoc, Category.assoc, Category.assoc, smul_π, whiskerRight_comp_tensorHom_assoc,
      point_eval]
    obtain rfl | hg := eq_or_ne g' g
    · simp
    · simp [biproduct.ι_π_ne _ hg.symm, Pi.single_eq_of_ne hg]

section Right

variable {X : C}
  {r : (⨁ fun g => (T.F g).obj X) ⊗ Φ.regularAlgebra.X.obj ⟶ ⨁ fun g => (T.F g).obj X}
  (hr : ∀ g, r ≫ biproduct.π (fun g => (T.F g).obj X) g =
    (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ h.eval g) ≫ (ρ_ _).hom)

include hr

/-- The function which is `1` at `g` and `0` elsewhere acts from the right on an induced object as
the projection onto the summand of `g`. -/
theorem point_right [DecidableEq G] [MonoidalPreadditive C] (g : G) :
    (ρ_ _).inv ≫ _ ◁ point e (Pi.single g 1) ≫ r =
      biproduct.π (fun g => (T.F g).obj X) g ≫ biproduct.ι (fun g => (T.F g).obj X) g :=
  biproduct.hom_ext _ _ fun g' => by
    rw [Category.assoc, Category.assoc, Category.assoc, hr, whiskerLeft_comp_tensorHom_assoc,
      point_eval]
    obtain rfl | hg := eq_or_ne g' g
    · simp
    · simp [biproduct.ι_π_ne _ hg.symm, Pi.single_eq_of_ne hg]

variable [∀ g, (T.F g).Additive]

/-- The canonical map to `Ind (X ⊗ Y)` has the same value on the two actions of `A` on
`Ind X ⊗ Ind Y`. -/
theorem whiskerRight_tensor (Y : C) :
    r ▷ (⨁ fun g => (T.F g).obj Y) ≫ (inductionTensor T X Y).1 =
      ((α_ _ _ _).hom ≫ _ ◁ h.smul Y) ≫ (inductionTensor T X Y).1 :=
  biproduct.hom_ext _ _ fun g => by
    rw [Category.assoc, Category.assoc, Category.assoc, inductionTensor_π,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, hr, smul_π,
      ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_naturality_assoc, triangle_assoc]

end Right

variable [∀ g, (T.F g).Additive]

/-- The canonical map to `Ind (X ⊗ Y)` is linear for the action of `A` on `Ind X`. -/
theorem whiskerLeft_tensor_smul (X Y : C) : _ ◁ (inductionTensor T X Y).1 ≫ h.smul (X ⊗ Y) =
    (α_ _ _ _).inv ≫ h.smul X ▷ (⨁ fun g => (T.F g).obj Y) ≫ (inductionTensor T X Y).1 :=
  biproduct.hom_ext _ _ fun g => by
    rw [Category.assoc, Category.assoc, Category.assoc, inductionTensor_π, smul_π,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, smul_π,
      inductionTensor_π, ← tensorHom_comp_whiskerLeft_assoc, ← tensorHom_comp_whiskerRight_assoc,
      ← associator_inv_naturality_assoc, leftUnitor_naturality, leftUnitor_tensor_hom_assoc]

/-- The section of the canonical map that includes the summand `T_g (X ⊗ Y)` as `T_g X ⊗ T_g Y`. -/
def tensorSection (X Y : C) : inductionObj T (X ⊗ Y) ⟶ inductionObj T X ⊗ inductionObj T Y :=
  ⟨biproduct.desc fun g => δ (T.F g) X Y ≫ (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ
      biproduct.ι (fun g => (T.F g).obj Y) g), fun a => map_biproduct_hom_ext (T.F a) fun g => by
    change _ ≫ _ ≫ (δ (T.F a) _ _ ≫ ((inductionShift T X a).hom ⊗ₘ (inductionShift T Y a).hom)) =
      _ ≫ (inductionShift T (X ⊗ Y) a).hom ≫ _
    rw [map_ι_inductionShift_assoc, ← Functor.map_comp_assoc, biproduct.ι_desc, biproduct.ι_desc,
      reassoc_of% T.γ_app_tensor a g X Y, Functor.map_comp_assoc, ← δ_natural_assoc,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, map_ι_inductionShift,
      map_ι_inductionShift]⟩

/-- The composite of the canonical map and its section is the sum of the projections onto the
`T_g X ⊗ T_g Y`. -/
theorem tensor_tensorSection [Fintype G] (X Y : C) :
    (inductionTensor T X Y).1 ≫ (tensorSection X Y).1 =
      ∑ g, ((biproduct.π (fun g => (T.F g).obj X) g ≫ biproduct.ι (fun g => (T.F g).obj X) g) ⊗ₘ
        (biproduct.π (fun g => (T.F g).obj Y) g ≫ biproduct.ι (fun g => (T.F g).obj Y) g)) := by
  refine (lift_desc _ _).trans (Finset.sum_congr rfl fun g _ => ?_)
  simp

variable [MonoidalPreadditive C]

/-- The section followed by the canonical map is the identity. -/
theorem tensorSection_tensor (X Y : C) : tensorSection X Y ≫ inductionTensor T X Y = 𝟙 _ :=
  Equivariant.hom_ext (biproduct.hom_ext' _ _ fun g => biproduct.hom_ext _ _ fun g' => by
    change (_ ≫ (biproduct.desc _ ≫ (inductionTensor T X Y).1)) ≫ _ = (_ ≫ 𝟙 _) ≫ _
    rw [biproduct.ι_desc_assoc, Category.comp_id, Category.assoc, Category.assoc, inductionTensor_π,
      tensorHom_comp_tensorHom_assoc]
    obtain rfl | hg := eq_or_ne g g'
    · simp
    · simp [biproduct.ι_π_ne _ hg])

/-- The right action of `A` on an induced module: a function `f` acts on the summand `T_g X` as
multiplication by `f g`. -/
theorem rightAction_π (X : C) (g : G) :
    (Φ.regularRightAction (h.inducedModule.obj X)).1 ≫ biproduct.π (fun g => (T.F g).obj X) g =
      (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ h.eval g) ≫ (ρ_ _).hom := by
  have h1 := h.regularBraiding_eval (inductionObj T X) g
  have h2 : (Φ.regularBraiding (inductionObj T X)).inv.1 ≫
      (Φ.regularBraiding (inductionObj T X)).hom.1 = 𝟙 _ :=
    congrArg Subtype.val (Φ.regularBraiding (inductionObj T X)).inv_hom_id
  change ((Φ.regularBraiding (inductionObj T X)).inv.1 ≫ (h.smul X :)) ≫ _ = _
  rw [Category.assoc, smul_π, MonoidalCategory.tensorHom_def, Category.assoc,
    leftUnitor_naturality, ← reassoc_of% h1, reassoc_of% h2,
    ← MonoidalCategory.rightUnitor_naturality, MonoidalCategory.tensorHom_def', Category.assoc]

/-- A morphism out of `Ind X ⊗ Ind Y` that has the same value on the two actions of `A` is
determined on the `T_g X ⊗ T_g Y`. -/
theorem tensor_comp_balanced {X Y Z : C}
    {r : (⨁ fun g => (T.F g).obj X) ⊗ Φ.regularAlgebra.X.obj ⟶ ⨁ fun g => (T.F g).obj X}
    (hr : ∀ g, r ≫ biproduct.π (fun g => (T.F g).obj X) g =
      (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ h.eval g) ≫ (ρ_ _).hom)
    {p : (⨁ fun g => (T.F g).obj X) ⊗ (⨁ fun g => (T.F g).obj Y) ⟶ Z}
    (hp : r ▷ _ ≫ p = ((α_ _ _ _).hom ≫ _ ◁ h.smul Y) ≫ p) :
    ((inductionTensor T X Y).1 ≫ (tensorSection X Y).1) ≫ p = p := by
  classical
  have := Fintype.ofFinite G
  have h1 (g : G) : ((biproduct.π (fun g => (T.F g).obj X) g ≫
      biproduct.ι (fun g => (T.F g).obj X) g) ⊗ₘ (biproduct.π (fun g => (T.F g).obj Y) g ≫
        biproduct.ι (fun g => (T.F g).obj Y) g)) ≫ p =
      _ ◁ (biproduct.π (fun g => (T.F g).obj Y) g ≫
        biproduct.ι (fun g => (T.F g).obj Y) g) ≫ p := by
    have h2 : (ρ_ _).inv ▷ _ ≫ (_ ◁ point e (Pi.single g 1)) ▷ _ ≫ (α_ _ _ _).hom ≫
        (⨁ fun g => (T.F g).obj X) ◁ h.smul Y = _ ◁ (biproduct.π (fun g => (T.F g).obj Y) g ≫
          biproduct.ι (fun g => (T.F g).obj Y) g) := by
      rw [← h.point_smul Y g]
      simp
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← h.point_right hr g,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hp]
    rw [Category.assoc, reassoc_of% h2, ← whiskerLeft_comp_assoc]
    simp
  rw [tensor_tensorSection, Preadditive.sum_comp]
  simp only [h1]
  rw [← Preadditive.sum_comp, ← whiskerLeft_sum]
  exact (congrArg (fun t => _ ◁ t ≫ p) (IsBilimit.total (biproduct.isBilimit _))).trans (by simp)

/-- A coequalizer `P` of the two actions of `A` on `Ind X ⊗ Ind Y`, with the action of `A` through
`Ind X`, is isomorphic to `Ind (X ⊗ Y)` as a module, and the isomorphism carries the projection to
the canonical map. -/
theorem exists_iso_of_isColimit {X Y : C}
    {r : inductionObj T X ⊗ Φ.regularAlgebra.X ⟶ inductionObj T X}
    (hr : ∀ g, r.1 ≫ biproduct.π (fun g => (T.F g).obj X) g =
      (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ h.eval g) ≫ (ρ_ _).hom)
    {sX : Φ.regularAlgebra.X ⊗ inductionObj T X ⟶ inductionObj T X} (hsX : sX.1 = h.smul X)
    {sY : Φ.regularAlgebra.X ⊗ inductionObj T Y ⟶ inductionObj T Y} (hsY : sY.1 = h.smul Y)
    {P : Equivariant T} {p : inductionObj T X ⊗ inductionObj T Y ⟶ P}
    (w : r ▷ inductionObj T Y ≫ p = ((α_ _ _ _).hom ≫ inductionObj T X ◁ sY) ≫ p)
    (c : IsColimit (Cofork.ofπ p w)) {a : Φ.regularAlgebra.X ⊗ P ⟶ P}
    (ha : Φ.regularAlgebra.X ◁ p ≫ a = (α_ _ _ _).inv ≫ sX ▷ inductionObj T Y ≫ p)
    {b : Φ.regularAlgebra.X ⊗ inductionObj T (X ⊗ Y) ⟶ inductionObj T (X ⊗ Y)}
    (hb : b.1 = h.smul (X ⊗ Y)) :
    ∃ f : P ≅ inductionObj T (X ⊗ Y), p ≫ f.hom = inductionTensor T X Y ∧
      a ≫ f.hom = Φ.regularAlgebra.X ◁ f.hom ≫ b := by
  have hw : r ▷ inductionObj T Y ≫ inductionTensor T X Y =
      ((α_ _ _ _).hom ≫ inductionObj T X ◁ sY) ≫ inductionTensor T X Y :=
    Equivariant.hom_ext (by
      have h1 := h.whiskerRight_tensor hr Y
      rw [← hsY] at h1
      exact h1)
  have : Epi p := epi_of_isColimit_cofork c
  let φ : P ⟶ inductionObj T (X ⊗ Y) := c.desc (Cofork.ofπ (inductionTensor T X Y) hw)
  have hφ : p ≫ φ = inductionTensor T X Y := c.fac _ WalkingParallelPair.one
  have h1 : (tensorSection X Y ≫ p) ≫ φ = 𝟙 _ := by
    rw [Category.assoc, hφ, tensorSection_tensor]
  have h2 : φ ≫ tensorSection X Y ≫ p = 𝟙 _ := by
    rw [← cancel_epi p, reassoc_of% hφ, Category.comp_id, ← Category.assoc]
    refine Equivariant.hom_ext (h.tensor_comp_balanced hr ?_)
    rw [← hsY]
    exact congrArg Subtype.val w
  refine ⟨⟨φ, _, h2, h1⟩, hφ, ?_⟩
  have h3 : Φ.regularAlgebra.X ◁ (φ ≫ tensorSection X Y) ≫ Φ.regularAlgebra.X ◁ p = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, h2, MonoidalCategory.whiskerLeft_id]
  have h4 : Φ.regularAlgebra.X ◁ inductionTensor T X Y ≫ b =
      (α_ _ _ _).inv ≫ sX ▷ inductionObj T Y ≫ inductionTensor T X Y :=
    Equivariant.hom_ext (by
      have h5 := h.whiskerLeft_tensor_smul X Y
      rw [← hb, ← hsX] at h5
      exact h5)
  rw [← Category.id_comp (a ≫ φ), ← h3, Category.assoc, reassoc_of% ha, hφ, ← h4,
    ← whiskerLeft_comp_assoc, Category.assoc, tensorSection_tensor, Category.comp_id]

end IsRepCentralFunctor

end Published5

end
