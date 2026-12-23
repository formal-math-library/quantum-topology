/-
Endomorphisms of the unit of a product of monoidal bimodules that commute with the product.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHom
import Canon.TensorCat.CentralBimoduleProduct

/-!
# Central endomorphisms of the unit of a product of monoidal bimodules

Let `(x, y) ↦ x ⊠ y` be a monoidal balanced functor on two monoidal bimodules, compatible with
the balancing, in which morphisms are `Hom (x, x' ⊙ᵣ [y, y'])`.

* `TensorCat.CentralBimodule.exists_eq_smul_id_of_commute`: when the functors of the bimodules are completions by direct sums and
  the unit objects of the braided categories have scalar endomorphisms, an endomorphism of the
  unit that commutes with all `x ⊠ y` is a scalar.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory

attribute [local instance] leftAction rightAction

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {P : CentralBimodule.{w, v, u} k A B}
  {Q : CentralBimodule.{w, v, u} k B C} {R : LinearMonoidalCat.{w, v, u} k}
  (T : BalancedFunctor k B P.carrier Q.carrier R)

/-- A morphism in the first variable. -/
theorem uncurry_map_fst {x x' : P.carrier} (f : x ⟶ x') (y : Q.carrier) :
    (Functor.uncurry.obj T.functor).map (Prod.mkHom f (𝟙 y)) = (T.functor.map f).app y := by
  simp

/-- A morphism in the second variable. -/
theorem uncurry_map_snd (x : P.carrier) {y y' : Q.carrier} (g : y ⟶ y') :
    (Functor.uncurry.obj T.functor).map (Prod.mkHom (𝟙 x) g) = (T.functor.obj x).map g := by
  simp

/-- A balanced composite moved along isomorphisms of the two variables. -/
theorem balanced_conj {x x' : P.carrier} {y y' : Q.carrier} (f : x' ≅ x) (g : y' ≅ y) (J : B)
    (p : x' ⟶ x' ⊙ᵣ J) (q : J ⊙ₗ y' ⟶ y') :
    (Functor.uncurry.obj T.functor).map (Prod.mkHom f.inv g.inv) ≫
        ((T.functor.map p).app y' ≫ (T.balancing x' J y').hom ≫ (T.functor.obj x').map q) ≫
          (Functor.uncurry.obj T.functor).map (Prod.mkHom f.hom g.hom) =
      (T.functor.map (f.inv ≫ p ≫ f.hom ⊵ᵣ J)).app y ≫ (T.balancing x J y).hom ≫
        (T.functor.obj x).map (J ⊴ₗ g.inv ≫ q ≫ g.hom) := by
  simp only [Functor.uncurry_obj_map, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_left_assoc, NatTrans.naturality_assoc, NatTrans.naturality_assoc,
    reassoc_of% (T.balancing_naturality_right x' J g.inv), NatTrans.naturality_assoc]

/-- Three morphisms whiskered on the right, moved past a tensorator. -/
private theorem whiskerRight_comp₃ {D E : Type*} [Category D] [MonoidalCategory D] [Category E]
    [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] {V W V' W' Z X₁ X₂ : D} (f : V ⟶ W)
    (β : F.obj W ⟶ F.obj V') (g : V' ⟶ W') {p : W ⊗ Z ⟶ X₁} {β' : F.obj X₁ ⟶ F.obj X₂}
    {q : X₂ ⟶ V' ⊗ Z} (h : β ▷ F.obj Z ≫ μ F V' Z = μ F W Z ≫ F.map p ≫ β' ≫ F.map q) :
    (F.map f ≫ β ≫ F.map g) ▷ F.obj Z ≫ μ F W' Z =
      μ F V Z ≫ F.map (f ▷ Z ≫ p) ≫ β' ≫ F.map (q ≫ g ▷ Z) := by
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, μ_natural_left]
  rw [reassoc_of% h, ← Category.assoc (F.map f ▷ F.obj Z), μ_natural_left]
  simp

/-- Three morphisms whiskered on the left, moved past a tensorator. -/
private theorem whiskerLeft_comp₃ {D E : Type*} [Category D] [MonoidalCategory D] [Category E]
    [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] {V W V' W' Z X₁ X₂ : D} (f : V ⟶ W)
    (β : F.obj W ⟶ F.obj V') (g : V' ⟶ W') {p : Z ⊗ W ⟶ X₁} {β' : F.obj X₁ ⟶ F.obj X₂}
    {q : X₂ ⟶ Z ⊗ V'} (h : F.obj Z ◁ β ≫ μ F Z V' = μ F Z W ≫ F.map p ≫ β' ≫ F.map q) :
    F.obj Z ◁ (F.map f ≫ β ≫ F.map g) ≫ μ F Z W' =
      μ F Z V ≫ F.map (Z ◁ f ≫ p) ≫ β' ≫ F.map (q ≫ Z ◁ g) := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right]
  rw [reassoc_of% h, ← Category.assoc (F.obj Z ◁ F.map f), μ_natural_right]
  simp

section Whisker

variable [(Functor.uncurry.obj T.functor).Monoidal] {J : B}
  (a : (𝟙_ P.carrier) ⟶ 𝟙_ P.carrier ⊙ᵣ J) (w : J ⊙ₗ 𝟙_ Q.carrier ⟶ 𝟙_ Q.carrier)

/-- A balanced composite at the units, as an endomorphism. -/
def unitComposite : (Functor.uncurry.obj T.functor).obj (𝟙_ P.carrier, 𝟙_ Q.carrier) ⟶
    (Functor.uncurry.obj T.functor).obj (𝟙_ P.carrier, 𝟙_ Q.carrier) :=
  (T.functor.map a).app (𝟙_ Q.carrier) ≫ (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom ≫
    (T.functor.obj (𝟙_ P.carrier)).map w

/-- A balanced composite at the units, tensored on the right. -/
theorem unitComposite_whiskerRight (x : P.carrier) (y : Q.carrier)
    (hl : (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom ▷
          (Functor.uncurry.obj T.functor).obj (x, y) ≫
        μ (Functor.uncurry.obj T.functor) (𝟙_ P.carrier, J ⊙ₗ 𝟙_ Q.carrier) (x, y) =
      μ (Functor.uncurry.obj T.functor) (𝟙_ P.carrier ⊙ᵣ J, 𝟙_ Q.carrier) (x, y) ≫
        (Functor.uncurry.obj T.functor).map
          (Prod.mkHom ((α_ (𝟙_ P.carrier) ((DrinfeldCenter.forget P.carrier).obj (P.right.obj J))
              x).hom ≫
            𝟙_ P.carrier ◁ (DrinfeldCenter.halfBraiding (P.right.obj J) x).hom ≫
              (α_ (𝟙_ P.carrier) x ((DrinfeldCenter.forget P.carrier).obj (P.right.obj J))).inv)
            (𝟙 (𝟙_ Q.carrier ⊗ y))) ≫
          (T.balancing (𝟙_ P.carrier ⊗ x) J (𝟙_ Q.carrier ⊗ y)).hom ≫
            (Functor.uncurry.obj T.functor).map
              (Prod.mkHom (𝟙 (𝟙_ P.carrier ⊗ x))
                (α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj J)) (𝟙_ Q.carrier) y).inv)) :
    unitComposite T a w ▷ (Functor.uncurry.obj T.functor).obj (x, y) ≫
        μ (Functor.uncurry.obj T.functor) (𝟙_ P.carrier, 𝟙_ Q.carrier) (x, y) =
      μ (Functor.uncurry.obj T.functor) (𝟙_ P.carrier, 𝟙_ Q.carrier) (x, y) ≫
        (T.functor.map (a ▷ x ≫ ((α_ (𝟙_ P.carrier)
            ((DrinfeldCenter.forget P.carrier).obj (P.right.obj J)) x).hom ≫
          𝟙_ P.carrier ◁ (DrinfeldCenter.halfBraiding (P.right.obj J) x).hom ≫
            (α_ (𝟙_ P.carrier) x ((DrinfeldCenter.forget P.carrier).obj (P.right.obj J))).inv) :
            𝟙_ P.carrier ⊗ x ⟶ (𝟙_ P.carrier ⊗ x) ⊙ᵣ J)).app (𝟙_ Q.carrier ⊗ y) ≫
          (T.balancing (𝟙_ P.carrier ⊗ x) J (𝟙_ Q.carrier ⊗ y)).hom ≫
            (T.functor.obj (𝟙_ P.carrier ⊗ x)).map
              (((α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj J))
                (𝟙_ Q.carrier) y).inv ≫ w ▷ y : J ⊙ₗ (𝟙_ Q.carrier ⊗ y) ⟶ _)) := by
  have e : unitComposite T a w =
      (Functor.uncurry.obj T.functor).map (Prod.mkHom a (𝟙 (𝟙_ Q.carrier))) ≫
        (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom ≫
          (Functor.uncurry.obj T.functor).map (Prod.mkHom (𝟙 (𝟙_ P.carrier)) w) := by
    rw [uncurry_map_fst, uncurry_map_snd]
    rfl
  rw [e]
  refine (whiskerRight_comp₃ (Functor.uncurry.obj T.functor) (Z := (x, y))
    (V' := (𝟙_ P.carrier, J ⊙ₗ 𝟙_ Q.carrier))
    (X₁ := ((𝟙_ P.carrier ⊗ x) ⊙ᵣ J, 𝟙_ Q.carrier ⊗ y))
    (X₂ := (𝟙_ P.carrier ⊗ x, J ⊙ₗ (𝟙_ Q.carrier ⊗ y)))
    (Prod.mkHom a (𝟙 (𝟙_ Q.carrier))) (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom
    (Prod.mkHom (𝟙 (𝟙_ P.carrier)) w) hl).trans (congrArg (_ ≫ ·) ?_)
  refine congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·) ?_)
  · rw [← uncurry_map_fst]
    exact congrArg _ (Prod.ext rfl ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      (Category.id_comp _)))
  · rw [← uncurry_map_snd]
    exact congrArg _ (Prod.ext ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans
      (Category.id_comp _)) rfl)

/-- A balanced composite at the units, tensored on the left. -/
theorem unitComposite_whiskerLeft (x : P.carrier) (y : Q.carrier)
    (hr : (Functor.uncurry.obj T.functor).obj (x, y) ◁
          (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom ≫
        μ (Functor.uncurry.obj T.functor) (x, y) (𝟙_ P.carrier, J ⊙ₗ 𝟙_ Q.carrier) =
      μ (Functor.uncurry.obj T.functor) (x, y) (𝟙_ P.carrier ⊙ᵣ J, 𝟙_ Q.carrier) ≫
        (Functor.uncurry.obj T.functor).map
          (Prod.mkHom (α_ x (𝟙_ P.carrier)
              ((DrinfeldCenter.forget P.carrier).obj (P.right.obj J))).inv
            (𝟙 (y ⊗ 𝟙_ Q.carrier))) ≫
          (T.balancing (x ⊗ 𝟙_ P.carrier) J (y ⊗ 𝟙_ Q.carrier)).hom ≫
            (Functor.uncurry.obj T.functor).map
              (Prod.mkHom (𝟙 (x ⊗ 𝟙_ P.carrier))
                ((α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj J)) y (𝟙_ Q.carrier)).inv ≫
                  (DrinfeldCenter.halfBraiding (Q.left.obj J) y).hom ▷ 𝟙_ Q.carrier ≫
                    (α_ y ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj J))
                      (𝟙_ Q.carrier)).hom))) :
    (Functor.uncurry.obj T.functor).obj (x, y) ◁ unitComposite T a w ≫
        μ (Functor.uncurry.obj T.functor) (x, y) (𝟙_ P.carrier, 𝟙_ Q.carrier) =
      μ (Functor.uncurry.obj T.functor) (x, y) (𝟙_ P.carrier, 𝟙_ Q.carrier) ≫
        (T.functor.map (x ◁ a ≫ (α_ x (𝟙_ P.carrier)
            ((DrinfeldCenter.forget P.carrier).obj (P.right.obj J))).inv :
            x ⊗ 𝟙_ P.carrier ⟶ (x ⊗ 𝟙_ P.carrier) ⊙ᵣ J)).app (y ⊗ 𝟙_ Q.carrier) ≫
          (T.balancing (x ⊗ 𝟙_ P.carrier) J (y ⊗ 𝟙_ Q.carrier)).hom ≫
            (T.functor.obj (x ⊗ 𝟙_ P.carrier)).map
              ((((α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj J)) y
                    (𝟙_ Q.carrier)).inv ≫
                  (DrinfeldCenter.halfBraiding (Q.left.obj J) y).hom ▷ 𝟙_ Q.carrier ≫
                    (α_ y ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj J))
                      (𝟙_ Q.carrier)).hom) ≫ y ◁ w : J ⊙ₗ (y ⊗ 𝟙_ Q.carrier) ⟶ _)) := by
  have e : unitComposite T a w =
      (Functor.uncurry.obj T.functor).map (Prod.mkHom a (𝟙 (𝟙_ Q.carrier))) ≫
        (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom ≫
          (Functor.uncurry.obj T.functor).map (Prod.mkHom (𝟙 (𝟙_ P.carrier)) w) := by
    rw [uncurry_map_fst, uncurry_map_snd]
    rfl
  rw [e]
  refine (whiskerLeft_comp₃ (Functor.uncurry.obj T.functor) (Z := (x, y))
    (V' := (𝟙_ P.carrier, J ⊙ₗ 𝟙_ Q.carrier))
    (X₁ := ((x ⊗ 𝟙_ P.carrier) ⊙ᵣ J, y ⊗ 𝟙_ Q.carrier))
    (X₂ := (x ⊗ 𝟙_ P.carrier, J ⊙ₗ (y ⊗ 𝟙_ Q.carrier)))
    (Prod.mkHom a (𝟙 (𝟙_ Q.carrier))) (T.balancing (𝟙_ P.carrier) J (𝟙_ Q.carrier)).hom
    (Prod.mkHom (𝟙 (𝟙_ P.carrier)) w) hr).trans (congrArg (_ ≫ ·) ?_)
  refine congrArg₂ (· ≫ ·) ?_ (congrArg (_ ≫ ·) ?_)
  · rw [← uncurry_map_fst]
    exact congrArg _ (Prod.ext rfl ((congrArg (· ≫ _) (whiskerLeft_id _ _)).trans
      (Category.id_comp _)))
  · rw [← uncurry_map_snd]
    exact congrArg _ (Prod.ext ((congrArg (_ ≫ ·) (whiskerLeft_id _ _)).trans
      (Category.id_comp _)) rfl)

end Whisker

/-- An endomorphism of the image of the unit, seen on the unit and tensored on the right. -/
private theorem conj_whiskerRight {D E : Type*} [Category D] [MonoidalCategory D] [Category E]
    [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] (e : F.obj (𝟙_ D) ⟶ F.obj (𝟙_ D)) (X : D)
    {φ : F.obj (𝟙_ D ⊗ X) ⟶ F.obj (𝟙_ D ⊗ X)}
    (h : e ▷ F.obj X ≫ μ F (𝟙_ D) X = μ F (𝟙_ D) X ≫ φ) :
    (λ_ (F.obj X)).inv ≫ (ε F ≫ e ≫ η F) ▷ F.obj X ≫ (λ_ (F.obj X)).hom =
      F.map (λ_ X).inv ≫ φ ≫ F.map (λ_ X).hom := by
  rw [Functor.LaxMonoidal.left_unitality F X, Functor.OplaxMonoidal.left_unitality F X]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
    Functor.Monoidal.whiskerRight_η_ε_assoc, reassoc_of% h,
    Functor.Monoidal.δ_μ_assoc]

/-- An endomorphism of the image of the unit, seen on the unit and tensored on the left. -/
private theorem conj_whiskerLeft {D E : Type*} [Category D] [MonoidalCategory D] [Category E]
    [MonoidalCategory E] (F : D ⥤ E) [F.Monoidal] (e : F.obj (𝟙_ D) ⟶ F.obj (𝟙_ D)) (X : D)
    {φ : F.obj (X ⊗ 𝟙_ D) ⟶ F.obj (X ⊗ 𝟙_ D)}
    (h : F.obj X ◁ e ≫ μ F X (𝟙_ D) = μ F X (𝟙_ D) ≫ φ) :
    (ρ_ (F.obj X)).inv ≫ F.obj X ◁ (ε F ≫ e ≫ η F) ≫ (ρ_ (F.obj X)).hom =
      F.map (ρ_ X).inv ≫ φ ≫ F.map (ρ_ X).hom := by
  rw [Functor.LaxMonoidal.right_unitality F X, Functor.OplaxMonoidal.right_unitality F X]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.Monoidal.whiskerLeft_η_ε_assoc, reassoc_of% h,
    Functor.Monoidal.δ_μ_assoc]

/-- The evaluation, moved past a unit on the right. -/
private theorem ev_whisker_right {D : Type*} [Category D] [MonoidalCategory D] {Y : D}
    (w : Y ⊗ 𝟙_ D ⟶ 𝟙_ D) :
    Y ◁ (λ_ (𝟙_ D)).inv ≫ ((α_ Y (𝟙_ D) (𝟙_ D)).inv ≫ w ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom = w := by
  rw [unitors_equal, Category.assoc, rightUnitor_naturality]
  monoidal

/-- The evaluation, moved past a unit on the left. -/
private theorem ev_whisker_left {D : Type*} [Category D] [MonoidalCategory D] {Y : D}
    (β : Y ⊗ 𝟙_ D ⟶ 𝟙_ D ⊗ Y) (hβ : β = (ρ_ Y).hom ≫ (λ_ Y).inv) (w : Y ⊗ 𝟙_ D ⟶ 𝟙_ D) :
    Y ◁ (ρ_ (𝟙_ D)).inv ≫ (((α_ Y (𝟙_ D) (𝟙_ D)).inv ≫ β ▷ 𝟙_ D ≫
        (α_ (𝟙_ D) Y (𝟙_ D)).hom) ≫ 𝟙_ D ◁ w) ≫ (ρ_ (𝟙_ D)).hom = w := by
  subst hβ
  rw [← unitors_equal, Category.assoc, leftUnitor_naturality]
  monoidal

/-- A morphism out of the unit that passes a tensor factor commutes with the half-braiding. -/
private theorem comm_aux {D : Type*} [Category D] [MonoidalCategory D] {x Y : D}
    (a : 𝟙_ D ⟶ 𝟙_ D ⊗ Y) (β : Y ⊗ x ⟶ x ⊗ Y)
    (h : (λ_ x).inv ≫ (a ▷ x ≫ ((α_ (𝟙_ D) Y x).hom ≫ 𝟙_ D ◁ β ≫ (α_ (𝟙_ D) x Y).inv)) ≫
        (λ_ x).hom ▷ Y =
      (ρ_ x).inv ≫ (x ◁ a ≫ (α_ x (𝟙_ D) Y).inv) ≫ (ρ_ x).hom ▷ Y) :
    (a ≫ (λ_ Y).hom) ▷ x ≫ β = ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ (a ≫ (λ_ Y).hom) := by
  have e₁ : (α_ (𝟙_ D) Y x).hom ≫ 𝟙_ D ◁ β ≫ (α_ (𝟙_ D) x Y).inv ≫ (λ_ x).hom ▷ Y =
      (λ_ Y).hom ▷ x ≫ β := by
    simp
  have e₂ : (α_ x (𝟙_ D) Y).inv ≫ (ρ_ x).hom ▷ Y = x ◁ (λ_ Y).hom := by simp
  simp only [Category.assoc] at h
  rw [e₁, e₂] at h
  rw [← cancel_epi (λ_ x).inv]
  simpa using h

/-- For a bimodule whose functor is a completion by direct sums, a morphism out of the unit that commutes with the half-braiding of
`φ (𝟙, J)` comes from a morphism `𝟙 ⟶ J`. -/
theorem exists_eq_forget_map_right (hP : IsDeligneProduct k P.functor)
    (hA : ∀ f : 𝟙_ A ⟶ 𝟙_ A, ∃ r : k, f = r • 𝟙 _) {J : B}
    (a : 𝟙_ P.carrier ⟶ (DrinfeldCenter.forget P.carrier).obj (P.right.obj J))
    (ha : ∀ x : P.carrier, a ▷ x ≫ (DrinfeldCenter.halfBraiding (P.right.obj J) x).hom =
      ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ a) :
    ∃ j : 𝟙_ B ⟶ J, a = (DrinfeldCenter.forget P.carrier).map
      (ε P.functor ≫ P.functor.map (X := 𝟙_ (A × B)) (Prod.mkHom (𝟙 (𝟙_ A)) j)) := by
  let α : 𝟙_ (DrinfeldCenter P.carrier) ⟶ P.right.obj J := DrinfeldCenter.homMk a ha
  obtain ⟨j, hj⟩ := IsDeligneProduct.exists_eq_map_of_forall_eq_smul_left hP (𝟙 (𝟙_ A)) hA
    (η P.functor ≫ α : P.functor.obj (𝟙_ A, 𝟙_ B) ⟶ P.functor.obj (𝟙_ A, J))
  refine ⟨j, ?_⟩
  have e : α = ε P.functor ≫ P.functor.map (X := 𝟙_ (A × B)) (Prod.mkHom (𝟙 (𝟙_ A)) j) := by
    rw [← Functor.Monoidal.ε_η_assoc (F := P.functor) α]
    exact congrArg (ε P.functor ≫ ·) hj
  exact congrArg (DrinfeldCenter.forget P.carrier).map e

/-- For such a bimodule a central endomorphism of the unit is a scalar. -/
theorem exists_eq_smul_id_of_central (hQ : IsDeligneProduct k Q.functor)
    (hB : ∀ f : 𝟙_ B ⟶ 𝟙_ B, ∃ r : k, f = r • 𝟙 _)
    (hC : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ r : k, f = r • 𝟙 _)
    (g : 𝟙_ Q.carrier ⟶ 𝟙_ Q.carrier)
    (hg : ∀ y : Q.carrier, (λ_ y).inv ≫ g ▷ y ≫ (λ_ y).hom =
      (ρ_ y).inv ≫ y ◁ g ≫ (ρ_ y).hom) : ∃ r : k, g = r • 𝟙 _ := by
  have hg' : ∀ y : Q.carrier, g ▷ y ≫ (DrinfeldCenter.halfBraiding
      (𝟙_ (DrinfeldCenter Q.carrier)) y).hom =
        (DrinfeldCenter.halfBraiding (𝟙_ (DrinfeldCenter Q.carrier)) y).hom ≫ y ◁ g := fun y => by
    change g ▷ y ≫ (λ_ y).hom ≫ (ρ_ y).inv = ((λ_ y).hom ≫ (ρ_ y).inv) ≫ y ◁ g
    rw [← cancel_epi (λ_ y).inv, ← cancel_mono (ρ_ y).hom]
    simpa using hg y
  let α : 𝟙_ (DrinfeldCenter Q.carrier) ⟶ 𝟙_ (DrinfeldCenter Q.carrier) :=
    DrinfeldCenter.homMk g hg'
  obtain ⟨j, hj⟩ := IsDeligneProduct.exists_eq_map_of_forall_eq_smul_left hQ (𝟙 (𝟙_ B)) hB
    (η Q.functor ≫ α ≫ ε Q.functor :
      Q.functor.obj (𝟙_ B, 𝟙_ C) ⟶ Q.functor.obj (𝟙_ B, 𝟙_ C))
  obtain ⟨r, rfl⟩ := hC j
  have := Q.linear_right (𝟙_ B)
  refine ⟨r, ?_⟩
  have e : α = r • 𝟙 _ := by
    rw [← cancel_epi (η Q.functor), ← cancel_mono (ε Q.functor), Category.assoc]
    refine hj.trans (((Prod.sectR (𝟙_ B) C ⋙ Q.functor).map_smul r (𝟙 (𝟙_ C))).trans ?_)
    rw [CategoryTheory.Functor.map_id]
    simp
    rfl
  have := congrArg (DrinfeldCenter.forget Q.carrier).map e
  rwa [DrinfeldCenter.forget_map_smul, CategoryTheory.Functor.map_id] at this

/-- Whiskered morphisms, composed. -/
private theorem whiskerLeft_aux {D : Type*} [Category D] [MonoidalCategory D] {x z z₀ z₁ z₂ : D}
    (r : z ⟶ x ⊗ z₀) {p : z₀ ⟶ z₁} {q : z₁ ⟶ z₂} {s : z₀ ⟶ z₂} (h : p ≫ q = s) :
    (r ≫ x ◁ (𝟙 z₀ ≫ p)) ≫ x ◁ q = r ≫ x ◁ s := by
  rw [Category.id_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h]

/-- The unit of the right action followed by a morphism of `B`. -/
theorem unit_translate (x : P.carrier) {J : B} (j : 𝟙_ B ⟶ J) :
    (ρᵣ x : x ⊙ᵣ 𝟙_ B ≅ x).inv ≫ x ⊴ᵣ j =
      (ρ_ x).inv ≫ x ◁ (DrinfeldCenter.forget P.carrier).map
        (ε P.functor ≫ P.functor.map (X := 𝟙_ (A × B)) (Prod.mkHom (𝟙 (𝟙_ A)) j)) := by
  change ((ρ_ x).inv ≫ x ◁ (𝟙 (𝟙_ P.carrier) ≫ (DrinfeldCenter.forget P.carrier).map
      (ε P.functor ≫ P.functor.map (X := 𝟙_ (A × B)) (Prod.mkHom (𝟙 (𝟙_ A)) (𝟙 (𝟙_ B)))))) ≫
    x ◁ (DrinfeldCenter.forget P.carrier).map
      (P.functor.map (X := 𝟙_ (A × B)) (Prod.mkHom (𝟙 (𝟙_ A)) j)) = _
  refine whiskerLeft_aux _ ?_
  refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
  rw [Category.assoc, ← Functor.map_comp]
  congr 2
  simp

/-- The morphism of products of a morphism `𝟙 ⟶ [y, y']`. -/
theorem homMap_unit_translate (x : P.carrier) {y y' : Q.carrier} (u : InternalHom B y y')
    (j : 𝟙_ B ⟶ u.obj) :
    T.homMap u ((ρᵣ x : x ⊙ᵣ 𝟙_ B ≅ x).inv ≫ x ⊴ᵣ j) =
      (T.functor.obj x).map ((λₗ y : 𝟙_ B ⊙ₗ y ≅ y).inv ≫ j ⊵ₗ y ≫ u.ev) := by
  simp only [BalancedFunctor.homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [T.balancing_naturality_middle_assoc]
  have h : (T.functor.map (ρᵣ x : x ⊙ᵣ 𝟙_ B ≅ x).inv).app y ≫
      (T.balancing x (𝟙_ B) y).hom =
      (T.functor.obj x).map (λₗ y : 𝟙_ B ⊙ₗ y ≅ y).inv := by
    rw [← cancel_mono ((T.functor.obj x).map (λₗ y : 𝟙_ B ⊙ₗ y ≅ y).hom), Category.assoc,
      T.triangle, ← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  rw [reassoc_of% h]

/-- A morphism out of the unit of shape `a ≫ λ`. -/
theorem unit_of_leftUnitor {D : Type*} [Category D] [MonoidalCategory D] {Y : D}
    (a : 𝟙_ D ⟶ 𝟙_ D ⊗ Y) {b : 𝟙_ D ⟶ Y} (h : a ≫ (λ_ Y).hom = b) :
    a = (ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ b := by
  subst h
  rw [← unitors_inv_equal, ← id_tensorHom, id_tensorHom, ← leftUnitor_inv_naturality]
  simp

/-- The functor `y ↦ x ⊠ y` is faithful on endomorphisms when the functor of `P` is a
completion by direct sums. -/
theorem map_snd_injective
    (hT : ∀ (m m' : P.carrier) {n n' : Q.carrier} (h : InternalHom B n n'),
      Function.Bijective (T.homMap (m := m) (m' := m') h))
    (hP : IsDeligneProduct k P.functor) (hA : 𝟙 (𝟙_ A) ≠ 0) {y : Q.carrier} (u : InternalHom B y y)
    {g g' : y ⟶ y}
    (h : (T.functor.obj (𝟙_ P.carrier)).map g = (T.functor.obj (𝟙_ P.carrier)).map g') :
    g = g' := by
  have hh : ∀ f : y ⟶ y, (λₗ y : 𝟙_ B ⊙ₗ y ≅ y).inv ≫
      u.homEquiv _ ((λₗ y : 𝟙_ B ⊙ₗ y ≅ y).hom ≫ f) ⊵ₗ y ≫ u.ev = f := fun f => by
    rw [u.homEquiv_actionHomLeft_comp_ev, Iso.inv_hom_id_assoc]
  rw [← hh g, ← hh g'] at h ⊢
  rw [← homMap_unit_translate T _ u, ← homMap_unit_translate T _ u] at h
  have h₁ := (cancel_epi _).1 ((hT _ _ u).1 h)
  have h₂ := (MonoidalCategory.whiskerLeft_iff _ _).1 h₁
  have h₃ := (DrinfeldCenter.forget P.carrier).map_injective h₂
  rw [IsDeligneProduct.eq_of_map_eq_left hP hA h₃]

section Central

variable [(Functor.uncurry.obj T.functor).Monoidal]

variable (hl : ∀ (x₁ x₂ : P.carrier) (b : B) (y₁ y₂ : Q.carrier),
    (T.balancing x₁ b y₁).hom ▷ (Functor.uncurry.obj T.functor).obj (x₂, y₂) ≫
        μ (Functor.uncurry.obj T.functor) (x₁, b ⊙ₗ y₁) (x₂, y₂) =
      μ (Functor.uncurry.obj T.functor) (x₁ ⊙ᵣ b, y₁) (x₂, y₂) ≫
        (Functor.uncurry.obj T.functor).map
          (Prod.mkHom ((α_ x₁ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj b)) x₂).hom ≫
            x₁ ◁ (DrinfeldCenter.halfBraiding (P.right.obj b) x₂).hom ≫
              (α_ x₁ x₂ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj b))).inv)
            (𝟙 (y₁ ⊗ y₂))) ≫
          (T.balancing (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
            (Functor.uncurry.obj T.functor).map
              (Prod.mkHom (𝟙 (x₁ ⊗ x₂))
                (α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj b)) y₁ y₂).inv))
  (hr : ∀ (x₁ x₂ : P.carrier) (b : B) (y₁ y₂ : Q.carrier),
    (Functor.uncurry.obj T.functor).obj (x₁, y₁) ◁ (T.balancing x₂ b y₂).hom ≫
        μ (Functor.uncurry.obj T.functor) (x₁, y₁) (x₂, b ⊙ₗ y₂) =
      μ (Functor.uncurry.obj T.functor) (x₁, y₁) (x₂ ⊙ᵣ b, y₂) ≫
        (Functor.uncurry.obj T.functor).map
          (Prod.mkHom (α_ x₁ x₂ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj b))).inv
            (𝟙 (y₁ ⊗ y₂))) ≫
          (T.balancing (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
            (Functor.uncurry.obj T.functor).map
              (Prod.mkHom (𝟙 (x₁ ⊗ x₂))
                ((α_ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj b)) y₁ y₂).inv ≫
                  (DrinfeldCenter.halfBraiding (Q.left.obj b) y₁).hom ▷ y₂ ≫
                    (α_ y₁ ((DrinfeldCenter.forget Q.carrier).obj (Q.left.obj b)) y₂).hom)))

variable (hT : ∀ (m m' : P.carrier) {n n' : Q.carrier} (h : InternalHom B n n'),
    Function.Bijective (T.homMap (m := m) (m' := m') h))

include hl hr hT in
/-- The left factor of an endomorphism of the unit that commutes with `x ⊠ 𝟙` commutes with the
half-braiding at `x`. -/
theorem comm_of_commute (u : InternalHom B (𝟙_ Q.carrier) (𝟙_ Q.carrier))
    (a : (𝟙_ P.carrier) ⟶ 𝟙_ P.carrier ⊙ᵣ u.obj) (x : P.carrier)
    (h : (λ_ ((Functor.uncurry.obj T.functor).obj (x, 𝟙_ Q.carrier))).inv ≫
        (ε (Functor.uncurry.obj T.functor) ≫ unitComposite T a u.ev ≫
            η (Functor.uncurry.obj T.functor)) ▷ _ ≫
          (λ_ ((Functor.uncurry.obj T.functor).obj (x, 𝟙_ Q.carrier))).hom =
      (ρ_ ((Functor.uncurry.obj T.functor).obj (x, 𝟙_ Q.carrier))).inv ≫
        _ ◁ (ε (Functor.uncurry.obj T.functor) ≫ unitComposite T a u.ev ≫
            η (Functor.uncurry.obj T.functor)) ≫
          (ρ_ ((Functor.uncurry.obj T.functor).obj (x, 𝟙_ Q.carrier))).hom) :
    (a ≫ (λ_ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj u.obj))).hom) ▷ x ≫
        (DrinfeldCenter.halfBraiding (P.right.obj u.obj) x).hom =
      ((λ_ x).hom ≫ (ρ_ x).inv) ≫
        x ◁ (a ≫ (λ_ ((DrinfeldCenter.forget P.carrier).obj (P.right.obj u.obj))).hom) := by
  have e₁ := conj_whiskerRight (Functor.uncurry.obj T.functor) (unitComposite T a u.ev)
    (x, 𝟙_ Q.carrier)
    (unitComposite_whiskerRight T a u.ev x (𝟙_ Q.carrier) (hl _ _ _ _ _))
  have e₂ := conj_whiskerLeft (Functor.uncurry.obj T.functor) (unitComposite T a u.ev)
    (x, 𝟙_ Q.carrier)
    (unitComposite_whiskerLeft T a u.ev x (𝟙_ Q.carrier) (hr _ _ _ _ _))
  have k₁ := (e₁.trans (balanced_conj T (λ_ x) (λ_ (𝟙_ Q.carrier)) u.obj _ _)).trans
    (congrArg (fun q => _ ≫ _ ≫ (T.functor.obj x).map q) (ev_whisker_right u.ev))
  have k₂ := (e₂.trans (balanced_conj T (ρ_ x) (ρ_ (𝟙_ Q.carrier)) u.obj _ _)).trans
    (congrArg (fun q => _ ≫ _ ≫ (T.functor.obj x).map q)
      (ev_whisker_left _ (HalfBraiding.β_unit_hom (Q.left.obj u.obj : Center _).2) u.ev))
  exact comm_aux a _ ((hT x x u).1 ((k₁.symm.trans h).trans k₂))

include hl hr hT in
/-- **Central endomorphisms of the unit.** An endomorphism of the unit that commutes with every
`x ⊠ y` is a scalar. -/
theorem exists_eq_smul_id_of_commute (hP : IsDeligneProduct k P.functor) (hQ : IsDeligneProduct k Q.functor)
    (hA : ∀ f : 𝟙_ A ⟶ 𝟙_ A, ∃ r : k, f = r • 𝟙 _) (hA' : 𝟙 (𝟙_ A) ≠ 0)
    (hB : ∀ f : 𝟙_ B ⟶ 𝟙_ B, ∃ r : k, f = r • 𝟙 _)
    (hC : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ r : k, f = r • 𝟙 _)
    (hih : ∀ y : Q.carrier, Nonempty (InternalHom B y y)) (e : 𝟙_ R.carrier ⟶ 𝟙_ R.carrier)
    (he : ∀ (x : P.carrier) (y : Q.carrier),
      (λ_ ((Functor.uncurry.obj T.functor).obj (x, y))).inv ≫ e ▷ _ ≫
          (λ_ ((Functor.uncurry.obj T.functor).obj (x, y))).hom =
        (ρ_ ((Functor.uncurry.obj T.functor).obj (x, y))).inv ≫ _ ◁ e ≫
          (ρ_ ((Functor.uncurry.obj T.functor).obj (x, y))).hom) :
    ∃ r : k, e = r • 𝟙 _ := by
  let U := Functor.uncurry.obj T.functor
  obtain ⟨u⟩ := hih (𝟙_ Q.carrier)
  obtain ⟨a, ha⟩ := (hT (𝟙_ P.carrier) (𝟙_ P.carrier) u).2 (η U ≫ e ≫ ε U)
  have hE : e = ε U ≫ unitComposite T a u.ev ≫ η U := by
    change e = ε U ≫ T.homMap u a ≫ η U
    rw [ha]
    simp
  -- the left factor is central
  obtain ⟨j, hj⟩ := exists_eq_forget_map_right hP hA _ fun x => comm_of_commute T hl hr hT u a x
    (by rw [← hE]; exact he x (𝟙_ Q.carrier))
  have ha' : a = (ρᵣ (𝟙_ P.carrier) : _ ⊙ᵣ 𝟙_ B ≅ _).inv ≫ (𝟙_ P.carrier) ⊴ᵣ j :=
    (unit_of_leftUnitor a hj).trans (unit_translate (𝟙_ P.carrier) j).symm
  let g : 𝟙_ Q.carrier ⟶ 𝟙_ Q.carrier :=
    (λₗ (𝟙_ Q.carrier) : 𝟙_ B ⊙ₗ 𝟙_ Q.carrier ≅ _).inv ≫ j ⊵ₗ 𝟙_ Q.carrier ≫ u.ev
  let U₀ := U.map (Prod.mkHom (𝟙 (𝟙_ P.carrier)) g)
  have hg : e = ε U ≫ U₀ ≫ η U := by
    rw [hE]
    congr 2
    change T.homMap u a = _
    rw [ha', homMap_unit_translate T _ u j]
    exact (uncurry_map_snd T _ g).symm
  -- the right factor is central
  obtain ⟨r, hr'⟩ := exists_eq_smul_id_of_central hQ hB hC g fun y => by
    refine map_snd_injective T hT hP hA' (hih y).some ?_
    have h := he (𝟙_ P.carrier) y
    rw [hg, conj_whiskerRight U U₀ (𝟙_ P.carrier, y) (μ_natural_left U _ _),
      conj_whiskerLeft U U₀ (𝟙_ P.carrier, y) (μ_natural_right U _ _), ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp] at h
    rw [← uncurry_map_snd, ← uncurry_map_snd]
    refine (Eq.trans ?_ h).trans ?_ <;> refine congrArg U.map (Prod.ext ?_ rfl)
    · change 𝟙 _ = (λ_ (𝟙_ P.carrier)).inv ≫ 𝟙 (𝟙_ P.carrier) ▷ _ ≫ (λ_ (𝟙_ P.carrier)).hom
      simp
    · change (ρ_ (𝟙_ P.carrier)).inv ≫ _ ◁ 𝟙 (𝟙_ P.carrier) ≫ (ρ_ (𝟙_ P.carrier)).hom = 𝟙 _
      simp
  refine ⟨r, ?_⟩
  have := (T.isRightExactBilinear.1 (𝟙_ P.carrier)).2.1
  rw [hg, show U₀ = r • 𝟙 _ from (uncurry_map_snd T _ g).trans
    (by rw [hr', (T.functor.obj _).map_smul, CategoryTheory.Functor.map_id]; rfl)]
  simp


end Central

end TensorCat.CentralBimodule
