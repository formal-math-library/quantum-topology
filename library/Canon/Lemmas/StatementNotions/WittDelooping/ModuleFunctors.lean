import Canon.Lemmas.StatementNotions.WittDelooping.WeakProduct

/-!
# Functors that products pass through

A category with a product that is associative up to a natural map is replaced by one with a strictly
associative product: its objects are the endofunctors `F` with maps `F (X ⊗ Y) ⟶ X ⊗ F Y`, and their
product is the composite.

## Main definitions

* `StatementNotions.WeakProduct.ModuleFunctor`: these functors, a category and a monoid.
* `StatementNotions.WeakProduct.mulFunctor`: their product, as a functor.
* `StatementNotions.WeakProduct.involution`: the involution of this category.
* `StatementNotions.WeakProduct.toModule`: the products with an object.
-/

universe u

open CategoryTheory HigherCat HigherFusion

open scoped CategoryTheory.Prod

namespace StatementNotions.WeakProduct

variable {C : Type u} [SmallCategory C] {θ : IdInvolution C} (P : WeakProduct θ)

/-- The product of composites. -/
@[reassoc]
theorem product_map_comp {X Y Z X' Y' Z' : C} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y')
    (g' : Y' ⟶ Z') : P.product.map ((f ≫ g) ×ₘ (f' ≫ g')) =
      P.product.map (f ×ₘ f') ≫ P.product.map (g ×ₘ g') :=
  P.product.map_comp (f ×ₘ f') (g ×ₘ g')

/-- An endofunctor that the product with an object on the left passes through. -/
structure ModuleFunctor where
  /-- The functor. -/
  functor : C ⥤ C
  /-- The passage of an object. -/
  pass (X Y : C) : functor.obj (P.product.obj (X, Y)) ⟶ P.product.obj (X, functor.obj Y)
  /-- The passage is natural. -/
  pass_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    functor.map (P.product.map (f ×ₘ g)) ≫ pass X' Y' =
      pass X Y ≫ P.product.map (f ×ₘ functor.map g)
  /-- The passage of a product. -/
  pass_assoc (X Y Z : C) :
    pass (P.product.obj (X, Y)) Z ≫ P.assoc X Y (functor.obj Z) =
      functor.map (P.assoc X Y Z) ≫ pass X (P.product.obj (Y, Z)) ≫
        P.product.map (𝟙 X ×ₘ pass Y Z)

namespace ModuleFunctor

variable {P}

/-- A natural transformation that commutes with the passages. -/
@[ext]
structure Hom (F G : P.ModuleFunctor) where
  /-- The natural transformation. -/
  nat : F.functor ⟶ G.functor
  /-- It commutes with the passages. -/
  app_pass (X Y : C) :
    nat.app (P.product.obj (X, Y)) ≫ G.pass X Y = F.pass X Y ≫ P.product.map (𝟙 X ×ₘ nat.app Y)

instance : Category P.ModuleFunctor where
  Hom := Hom
  id F :=
    { nat := 𝟙 F.functor
      app_pass := fun X Y => (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (F.pass X Y ≫ ·) (P.product.map_id (X, F.functor.obj Y)).symm)) }
  comp {F G H} α β :=
    { nat := α.nat ≫ β.nat
      app_pass := fun X Y => by
        rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, β.app_pass,
          reassoc_of% α.app_pass, ← P.product.map_comp]
        exact congrArg (fun f => F.pass X Y ≫ P.product.map (f ×ₘ _)) (Category.comp_id _) }

@[ext]
theorem hom_ext {F G : P.ModuleFunctor} {α β : F ⟶ G} (h : ∀ X, α.nat.app X = β.nat.app X) :
    α = β :=
  Hom.ext (NatTrans.ext (funext h))

@[simp, reassoc]
theorem comp_app {F G H : P.ModuleFunctor} (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).nat.app X = α.nat.app X ≫ β.nat.app X :=
  rfl

@[simp]
theorem id_app (F : P.ModuleFunctor) (X : C) : (𝟙 F : F ⟶ F).nat.app X = 𝟙 (F.functor.obj X) :=
  rfl

/-- The composite of two functors. -/
instance : Mul P.ModuleFunctor where
  mul F G :=
    { functor := F.functor ⋙ G.functor
      pass := fun X Y => G.functor.map (F.pass X Y) ≫ G.pass X (F.functor.obj Y)
      pass_naturality := fun f g => by
        have h := F.pass_naturality f g
        have h' := G.pass_naturality f (F.functor.map g)
        rw [Functor.comp_map, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, h',
          Category.assoc]
        rfl
      pass_assoc := fun X Y Z => by
        have h := congrArg G.functor.map (F.pass_assoc X Y Z)
        have h' := G.pass_assoc X Y (F.functor.obj Z)
        have h'' := G.pass_naturality (𝟙 X) (F.pass Y Z)
        simp only [Functor.map_comp] at h
        rw [← Category.comp_id (𝟙 X), P.product_map_comp]
        simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
        rw [h', reassoc_of% h, reassoc_of% h''] }

theorem mul_functor (F G : P.ModuleFunctor) : (F * G).functor = F.functor ⋙ G.functor :=
  rfl

theorem mul_pass (F G : P.ModuleFunctor) (X Y : C) :
    (F * G).pass X Y = G.functor.map (F.pass X Y) ≫ G.pass X (F.functor.obj Y) :=
  rfl

instance : One P.ModuleFunctor where
  one :=
    { functor := 𝟭 C
      pass := fun X Y => 𝟙 _
      pass_naturality := fun f g => by simp
      pass_assoc := fun X Y Z => by
        simp [← prod_id] }

theorem ext_pass {F G : P.ModuleFunctor} (h : F.functor = G.functor) (h' : F.pass ≍ G.pass) :
    F = G := by
  obtain ⟨F, a, _, _⟩ := F
  obtain ⟨G, b, _, _⟩ := G
  cases h
  cases h'
  rfl

instance : Monoid P.ModuleFunctor where
  one_mul F := ext_pass rfl (heq_of_eq (funext fun X => funext fun Y =>
    (congrArg (· ≫ F.pass X Y) (F.functor.map_id _)).trans (Category.id_comp _)))
  mul_one F := ext_pass rfl (heq_of_eq (funext fun X => funext fun Y => Category.comp_id _))
  mul_assoc F G H := ext_pass rfl (heq_of_eq (funext fun X => funext fun Y =>
    (congrArg (· ≫ H.pass X _) (H.functor.map_comp _ _)).trans (Category.assoc _ _ _)))

end ModuleFunctor

/-- The product of functors, as a functor. -/
def mulFunctor : P.ModuleFunctor × P.ModuleFunctor ⥤ P.ModuleFunctor where
  obj F := F.1 * F.2
  map {F G} α :=
    { nat := α.1.nat ◫ α.2.nat
      app_pass := fun X Y => by
        have h := α.1.app_pass X Y
        have h' := α.2.app_pass X (F.1.functor.obj Y)
        have h'' := G.2.pass_naturality (𝟙 X) (α.1.nat.app Y)
        rw [← Category.comp_id (𝟙 X)]
        simp only [ModuleFunctor.mul_functor, ModuleFunctor.mul_pass, NatTrans.hcomp_app,
          P.product_map_comp, Category.assoc]
        rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, h'', ← α.2.nat.naturality_assoc,
          reassoc_of% h'] }
  map_id F := by
    ext X
    exact (Category.id_comp _).trans (F.2.functor.map_id _)
  map_comp {F G H} α β := by
    ext X
    simp

/-- The involution of the identity of these functors: the one of the values, after the image of the
one of the arguments. -/
def involution : IdInvolution P.ModuleFunctor where
  app F :=
    { nat := { app := fun X => F.functor.map (θ.app X) ≫ θ.app (F.functor.obj X)
               naturality := fun X Y f => by
                rw [← Functor.map_comp_assoc, θ.naturality f, Functor.map_comp_assoc,
                  θ.naturality (F.functor.map f), Category.assoc] }
      app_pass := fun X Y => by
        dsimp only
        rw [← P.product_map_app, Category.assoc, ← θ.naturality, reassoc_of% F.pass_naturality,
          ← P.product_map_app, ← P.product_map_comp, θ.square] }
  naturality {F G} α := by
    ext X
    refine (α.nat.naturality_assoc _ _).symm.trans ?_
    exact (congrArg (_ ≫ ·) (θ.naturality (α.nat.app X))).trans (Category.assoc _ _ _).symm
  square F := by
    ext X
    refine (Category.assoc _ _ _).trans ?_
    rw [← reassoc_of% θ.naturality (F.functor.map (θ.app X)), θ.square, Category.comp_id,
      ← F.functor.map_comp, θ.square]
    exact F.functor.map_id X

/-- The involution of a composite is the product of the involutions. -/
theorem mulFunctor_map_involution (F G : P.ModuleFunctor) :
    P.mulFunctor.map (P.involution.app F ×ₘ P.involution.app G) = P.involution.app (F * G) := by
  ext X
  change (G.functor.map (θ.app (F.functor.obj X)) ≫ θ.app _) ≫
      G.functor.map (F.functor.map (θ.app X) ≫ θ.app (F.functor.obj X)) =
    G.functor.map (F.functor.map (θ.app X)) ≫ θ.app (G.functor.obj (F.functor.obj X))
  rw [Category.assoc, ← θ.naturality, ← Functor.map_comp_assoc, ← θ.naturality, Category.assoc,
    θ.square, Category.comp_id]

/-- The products with an object on the right. -/
def toModule : C ⥤ P.ModuleFunctor where
  obj A :=
    { functor := CategoryTheory.Prod.sectL C A ⋙ P.product
      pass := fun X Y => P.assoc X Y A
      pass_naturality := fun f g => P.assoc_naturality f g (𝟙 A)
      pass_assoc := fun X Y Z => P.pentagon X Y Z A }
  map {A B} f :=
    { nat := { app := fun X => P.product.map (𝟙 X ×ₘ f)
               naturality := fun X Y g => by
                refine (P.product.map_comp _ _).symm.trans (Eq.trans ?_ (P.product.map_comp _ _))
                exact congrArg P.product.map (Prod.ext
                  ((Category.comp_id g).trans (Category.id_comp g).symm)
                  ((Category.id_comp f).trans (Category.comp_id f).symm)) }
      app_pass := fun X Y => by
        have h := P.assoc_naturality (𝟙 X) (𝟙 Y) f
        rwa [← prod_id, P.product.map_id] at h }
  map_id A := by
    ext X
    exact P.product.map_id (X, A)
  map_comp f g := by
    ext X
    exact (congrArg (fun h => P.product.map (h ×ₘ (f ≫ g))) (Category.comp_id (𝟙 X)).symm).trans
      (P.product_map_comp _ _ _ _)

/-- The involution of a product with an object is the one that comes from the object. -/
theorem toModule_map_app (A : C) :
    P.toModule.map (θ.app A) = P.involution.app (P.toModule.obj A) := by
  ext X
  change P.product.map (𝟙 X ×ₘ θ.app A) = P.product.map (θ.app X ×ₘ 𝟙 A) ≫ θ.app _
  rw [← P.product_map_app, ← P.product_map_comp, θ.square, Category.id_comp]

/-- The values at the unit. -/
def atUnit : P.ModuleFunctor ⥤ C where
  obj F := F.functor.obj P.unit
  map α := α.nat.app P.unit

/-- A functor is the product with its value at the unit, up to a natural transformation. -/
def toProduct : 𝟭 P.ModuleFunctor ⟶ P.atUnit ⋙ P.toModule where
  app F :=
    { nat := { app := fun X => F.functor.map (P.unitor X) ≫ F.pass X P.unit
               naturality := fun X Y f => by
                have h := F.pass_naturality f (𝟙 P.unit)
                rw [F.functor.map_id] at h
                change F.functor.map f ≫ F.functor.map (P.unitor Y) ≫ F.pass Y P.unit = _
                rw [← Functor.map_comp_assoc, P.unitor_naturality, Functor.map_comp_assoc, h,
                  ← Category.assoc]
                rfl }
      app_pass := fun X Y => by
        have h := F.pass_assoc X Y P.unit
        have h' := F.pass_naturality (𝟙 X) (P.unitor Y)
        change (F.functor.map (P.unitor _) ≫ F.pass (P.product.obj (X, Y)) P.unit) ≫
          P.assoc X Y (F.functor.obj P.unit) = _
        rw [Category.assoc, h, ← Functor.map_comp_assoc, P.triangle, reassoc_of% h',
          ← P.product_map_comp, Category.comp_id]
        rfl }
  naturality F G α := by
    ext X
    change α.nat.app X ≫ G.functor.map (P.unitor X) ≫ G.pass X P.unit =
      (F.functor.map (P.unitor X) ≫ F.pass X P.unit) ≫ P.product.map (𝟙 X ×ₘ α.nat.app P.unit)
    rw [← α.nat.naturality_assoc, α.app_pass, Category.assoc]

end StatementNotions.WeakProduct
