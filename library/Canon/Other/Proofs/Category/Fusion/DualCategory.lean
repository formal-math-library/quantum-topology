import Canon.Other.Proofs.Category.Fusion.ModuleCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Module functors and the dual category

The right exact module functors between two module categories form a linear category. For a
single module category `M` over `C` it is the dual category of `C` with respect to `M`, a
monoidal category under composition.

## Main definitions

* `Canon.ModuleFunctor k C M N`: right exact `k`-linear module functors and their morphisms.
* `Canon.ModuleFunctor.instMonoidalCategory`: the dual category `C*_M = ModuleFunctor k C M M`,
  with composition as tensor product.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- An object of the category `Fun_C(M, N)`: a right exact `k`-linear module functor from `M` to
`N`, that is a right exact linear functor with natural isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`
compatible with the associativity and unit constraints of the actions.


-/
structure ModuleFunctor (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  /-- The module structure. -/
  [leftLinear : functor.LeftLinear C]
  /-- The underlying functor is additive. -/
  [additive : functor.Additive]
  /-- The underlying functor is linear over the scalars. -/
  [linear : Functor.Linear k functor]
  /-- The underlying functor is right exact. -/
  [rightExact : PreservesFiniteColimits functor]

namespace ModuleFunctor

variable {k C M N}

instance (F : ModuleFunctor k C M N) : F.functor.LeftLinear C :=
  F.leftLinear

instance (F : ModuleFunctor k C M N) : F.functor.Additive :=
  F.additive

instance (F : ModuleFunctor k C M N) : Functor.Linear k F.functor :=
  F.linear

/-- A morphism of module functors: a natural transformation commuting with the isomorphisms
`F (c ⊙ₗ m) ≅ c ⊙ₗ F m`.

-/
@[ext]
structure Hom (F G : ModuleFunctor k C M N) where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  /-- Compatibility with the module structures. -/
  comm : ∀ (c : C) (m : M),
    natTrans.app (c ⊙ₗ m) ≫ δₗ G.functor c m = δₗ F.functor c m ≫ c ⊴ₗ natTrans.app m := by
    cat_disch

attribute [reassoc] Hom.comm

/-- Composites of morphisms of module functors are compatible with the module structures. -/
theorem Hom.comm_comp {F G H : ModuleFunctor k C M N} (α : Hom F G) (β : Hom G H) (c : C) (m : M) :
    (α.natTrans ≫ β.natTrans).app (c ⊙ₗ m) ≫ δₗ H.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (α.natTrans ≫ β.natTrans).app m := by
  rw [NatTrans.comp_app, Category.assoc, β.comm, α.comm_assoc, NatTrans.comp_app,
    actionHomRight_comp]

instance : Category (ModuleFunctor k C M N) where
  Hom F G := Hom F G
  id F := { natTrans := 𝟙 F.functor }
  comp α β := { natTrans := α.natTrans ≫ β.natTrans, comm := Hom.comm_comp α β }

@[ext]
theorem hom_ext {F G : ModuleFunctor k C M N} {α β : F ⟶ G}
    (h : ∀ m, α.natTrans.app m = β.natTrans.app m) : α = β :=
  Hom.ext (NatTrans.ext (funext h))

@[simp]
theorem id_natTrans (F : ModuleFunctor k C M N) : Hom.natTrans (𝟙 F) = 𝟙 F.functor :=
  rfl

@[simp]
theorem comp_natTrans {F G H : ModuleFunctor k C M N} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).natTrans = α.natTrans ≫ β.natTrans :=
  rfl

section Linear

variable [Preadditive C] [Linear k C] [IsBilinearAction k C N] {F G : ModuleFunctor k C M N}

include k in
private theorem actionHomRight_zero (c : C) (n n' : N) :
    c ⊴ₗ (0 : n ⟶ n') = (0 : c ⊙ₗ n ⟶ c ⊙ₗ n') := by
  have h := IsBilinearAction.actionHomRight_smul (R := k) (0 : k) c (0 : n ⟶ n')
  simpa using h

variable (k) in
/-- Acting by an object on the morphisms between two objects, as an additive map. -/
private def actionHomRightHom (c : C) (n n' : N) : (n ⟶ n') →+ (c ⊙ₗ n ⟶ c ⊙ₗ n') where
  toFun f := c ⊴ₗ f
  map_zero' := actionHomRight_zero (k := k) c n n'
  map_add' f g := IsBilinearAction.actionHomRight_add (R := k) c f g

variable (α β : F ⟶ G)

private theorem comm_zero (c : C) (m : M) :
    (0 : F.functor ⟶ G.functor).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (0 : F.functor ⟶ G.functor).app m := by
  simp [actionHomRight_zero (k := k)]

private theorem comm_add (c : C) (m : M) :
    (α.natTrans + β.natTrans).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (α.natTrans + β.natTrans).app m := by
  simp [α.comm, β.comm, IsBilinearAction.actionHomRight_add (R := k)]

private theorem comm_neg (c : C) (m : M) :
    (-α.natTrans).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (-α.natTrans).app m := by
  rw [NatTrans.app_neg, NatTrans.app_neg, Preadditive.neg_comp, α.comm, ← Preadditive.comp_neg]
  exact congrArg _ (map_neg (actionHomRightHom k c (F.functor.obj m) (G.functor.obj m))
    (α.natTrans.app m)).symm

private theorem comm_sub (c : C) (m : M) :
    (α.natTrans - β.natTrans).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (α.natTrans - β.natTrans).app m := by
  rw [NatTrans.app_sub, NatTrans.app_sub, Preadditive.sub_comp, α.comm, β.comm,
    ← Preadditive.comp_sub]
  exact congrArg _ (map_sub (actionHomRightHom k c (F.functor.obj m) (G.functor.obj m))
    (α.natTrans.app m) (β.natTrans.app m)).symm

private theorem comm_nsmul (r : ℕ) (c : C) (m : M) :
    (r • α.natTrans).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (r • α.natTrans).app m := by
  rw [NatTrans.app_nsmul, NatTrans.app_nsmul, Preadditive.nsmul_comp, α.comm,
    ← Preadditive.comp_nsmul]
  exact congrArg _ (map_nsmul (actionHomRightHom k c (F.functor.obj m) (G.functor.obj m)) r
    (α.natTrans.app m)).symm

private theorem comm_zsmul (r : ℤ) (c : C) (m : M) :
    (r • α.natTrans).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (r • α.natTrans).app m := by
  rw [NatTrans.app_zsmul, NatTrans.app_zsmul, Preadditive.zsmul_comp, α.comm,
    ← Preadditive.comp_zsmul]
  exact congrArg _ (map_zsmul (actionHomRightHom k c (F.functor.obj m) (G.functor.obj m)) r
    (α.natTrans.app m)).symm

private theorem comm_smul (r : k) (c : C) (m : M) :
    (r • α.natTrans).app (c ⊙ₗ m) ≫ δₗ G.functor c m =
      δₗ F.functor c m ≫ c ⊴ₗ (r • α.natTrans).app m := by
  simp [α.comm, IsBilinearAction.actionHomRight_smul (R := k)]

instance : Zero (F ⟶ G) :=
  ⟨{ natTrans := 0, comm := comm_zero }⟩

instance : Add (F ⟶ G) :=
  ⟨fun α β => { natTrans := α.natTrans + β.natTrans, comm := comm_add α β }⟩

instance : Neg (F ⟶ G) :=
  ⟨fun α => { natTrans := -α.natTrans, comm := comm_neg α }⟩

instance : Sub (F ⟶ G) :=
  ⟨fun α β => { natTrans := α.natTrans - β.natTrans, comm := comm_sub α β }⟩

instance : SMul ℕ (F ⟶ G) :=
  ⟨fun r α => { natTrans := r • α.natTrans, comm := comm_nsmul α r }⟩

instance : SMul ℤ (F ⟶ G) :=
  ⟨fun r α => { natTrans := r • α.natTrans, comm := comm_zsmul α r }⟩

instance : SMul k (F ⟶ G) :=
  ⟨fun r α => { natTrans := r • α.natTrans, comm := comm_smul α r }⟩

@[simp]
theorem zero_natTrans : Hom.natTrans (0 : F ⟶ G) = 0 :=
  rfl

@[simp]
theorem add_natTrans : (α + β).natTrans = α.natTrans + β.natTrans :=
  rfl

@[simp]
theorem smul_natTrans (r : k) : (r • α).natTrans = r • α.natTrans :=
  rfl

instance (F G : ModuleFunctor k C M N) : AddCommGroup (F ⟶ G) :=
  Function.Injective.addCommGroup Hom.natTrans
    (fun _ _ h => Hom.ext h) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (ModuleFunctor k C M N) where
  add_comp _ _ _ _ _ _ := by ext; simp
  comp_add _ _ _ _ _ _ := by ext; simp

instance (F G : ModuleFunctor k C M N) : Module k (F ⟶ G) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

instance : Linear k (ModuleFunctor k C M N) where
  smul_comp _ _ _ _ _ _ := by ext; simp
  comp_smul _ _ _ _ _ _ := by ext; simp

end Linear

variable (k C M)

/-- The module structure of the identity functor. -/
@[instance_reducible]
def idLeftLinear : (𝟭 M).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The identity module functor. -/
def id : ModuleFunctor k C M M where
  functor := 𝟭 M
  leftLinear := idLeftLinear C M

variable {k C M}
variable {P : Type*} [Category P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]

/-- The module structure of a composite of module functors. -/
@[instance_reducible]
def compLeftLinear (G : M ⥤ N) (F : N ⥤ P) [G.LeftLinear C] [F.LeftLinear C] :
    (G ⋙ F).LeftLinear C where
  μₗ c m := μₗ F c (G.obj m) ≫ F.map (μₗ G c m)
  δₗ c m := F.map (δₗ G c m) ≫ δₗ F c (G.obj m)
  μₗ_naturality_left {c c'} f m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [μₗ_naturality_left_assoc, ← F.map_comp, μₗ_naturality_left, F.map_comp]
  μₗ_naturality_right c m m' f := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [μₗ_naturality_right_assoc, ← F.map_comp, μₗ_naturality_right, F.map_comp]
  μₗ_associativity c c' m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, actionHomRight_comp]
    rw [← F.map_comp, μₗ_associativity, F.map_comp, F.map_comp, μₗ_associativity_assoc,
      ← μₗ_naturality_right_assoc]
  μₗ_unitality m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← F.map_comp, ← μₗ_unitality, ← μₗ_unitality]
  δₗ_naturality_left {c c'} f m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← F.map_comp_assoc, δₗ_naturality_left, F.map_comp_assoc, δₗ_naturality_left]
  δₗ_naturality_right c m m' f := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← F.map_comp_assoc, δₗ_naturality_right, F.map_comp_assoc, δₗ_naturality_right]
  δₗ_associativity c c' m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, actionHomRight_comp]
    rw [δₗ_associativity, ← δₗ_naturality_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc, Category.assoc, δₗ_associativity]
  δₗ_unitality_inv m := by
    simp only [Functor.comp_obj, Functor.comp_map]
    rw [← F.map_comp_assoc, ← δₗ_unitality_inv, ← δₗ_unitality_inv]
  μₗ_comp_δₗ c m := by simp [← Functor.map_comp_assoc]
  δₗ_comp_μₗ c m := by simp [← Functor.map_comp]

/-- The composite `F ∘ G` of module functors, which applies `G` first. -/
def comp (F : ModuleFunctor k C N P) (G : ModuleFunctor k C M N) : ModuleFunctor k C M P where
  functor := G.functor ⋙ F.functor
  leftLinear := compLeftLinear G.functor F.functor
  rightExact :=
    haveI := F.rightExact
    haveI := G.rightExact
    Limits.comp_preservesFiniteColimits _ _

@[simp]
theorem id_δₗ (c : C) (m : M) : δₗ (id k C M).functor c m = 𝟙 (c ⊙ₗ m) :=
  rfl

@[simp]
theorem comp_δₗ (F : ModuleFunctor k C N P) (G : ModuleFunctor k C M N) (c : C) (m : M) :
    δₗ (comp F G).functor c m =
      F.functor.map (δₗ G.functor c m) ≫ δₗ F.functor c (G.functor.obj m) :=
  rfl

/-- The underlying natural isomorphism of a compatible one is compatible. -/
private theorem comm_hom {F G : ModuleFunctor k C M N} {e : F.functor ≅ G.functor}
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.functor c m = δₗ F.functor c m ≫ c ⊴ₗ e.hom.app m)
    (c : C) (m : M) :
    e.hom.app (c ⊙ₗ m) ≫ δₗ G.functor c m = δₗ F.functor c m ≫ c ⊴ₗ e.hom.app m :=
  h c m

/-- The inverse of a compatible natural isomorphism is compatible. -/
private theorem comm_inv {F G : ModuleFunctor k C M N} {e : F.functor ≅ G.functor}
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.functor c m = δₗ F.functor c m ≫ c ⊴ₗ e.hom.app m)
    (c : C) (m : M) :
    e.inv.app (c ⊙ₗ m) ≫ δₗ F.functor c m = δₗ G.functor c m ≫ c ⊴ₗ e.inv.app m := by
  rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), ← Category.assoc, Iso.hom_inv_id_app,
    reassoc_of% h c m, ← actionHomRight_comp, Iso.hom_inv_id_app, actionHomRight_id,
    Category.id_comp, Category.comp_id]

/-- An isomorphism of module functors from a natural isomorphism compatible with the module
structures. -/
@[simps]
def isoMk {F G : ModuleFunctor k C M N} (e : F.functor ≅ G.functor)
    (h : ∀ (c : C) (m : M),
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.functor c m = δₗ F.functor c m ≫ c ⊴ₗ e.hom.app m) :
    F ≅ G where
  hom := { natTrans := e.hom, comm := comm_hom h }
  inv := { natTrans := e.inv, comm := comm_inv h }

/-- Composition of module functors is associative. -/
private def compAssoc (F G H : ModuleFunctor k C M M) : comp (comp F G) H ≅ comp F (comp G H) :=
  isoMk (Functor.associator H.functor G.functor F.functor).symm fun c m => by
    simp only [comp_δₗ]
    simp [comp]

@[simp]
private theorem compAssoc_hom_app (F G H : ModuleFunctor k C M M) (m : M) :
    (compAssoc F G H).hom.natTrans.app m = 𝟙 (F.functor.obj (G.functor.obj (H.functor.obj m))) :=
  rfl

/-- The identity module functor is a left unit for composition. -/
private def idComp (F : ModuleFunctor k C M M) : comp (id k C M) F ≅ F :=
  isoMk (Iso.refl _) fun c m => by
    simp only [comp_δₗ, id_δₗ]
    simp [comp, id]

@[simp]
private theorem idComp_hom_app (F : ModuleFunctor k C M M) (m : M) :
    (idComp F).hom.natTrans.app m = 𝟙 (F.functor.obj m) :=
  rfl

/-- The identity module functor is a right unit for composition. -/
private def compId (F : ModuleFunctor k C M M) : comp F (id k C M) ≅ F :=
  isoMk (Iso.refl _) fun c m => by
    simp only [comp_δₗ, id_δₗ]
    simp [comp, id]

@[simp]
private theorem compId_hom_app (F : ModuleFunctor k C M M) (m : M) :
    (compId F).hom.natTrans.app m = 𝟙 (F.functor.obj m) :=
  rfl

private theorem comm_whiskerLeft (F : ModuleFunctor k C M M) {G H : ModuleFunctor k C M M}
    (β : G ⟶ H) (c : C) (m : M) :
    (Functor.whiskerRight β.natTrans F.functor).app (c ⊙ₗ m) ≫ δₗ (comp F H).functor c m =
      δₗ (comp F G).functor c m ≫ c ⊴ₗ (Functor.whiskerRight β.natTrans F.functor).app m := by
  change F.functor.map (β.natTrans.app (c ⊙ₗ m)) ≫
      F.functor.map (δₗ H.functor c m) ≫ δₗ F.functor c (H.functor.obj m) =
    (F.functor.map (δₗ G.functor c m) ≫ δₗ F.functor c (G.functor.obj m)) ≫
      c ⊴ₗ F.functor.map (β.natTrans.app m)
  rw [← F.functor.map_comp_assoc, β.comm, F.functor.map_comp_assoc, δₗ_naturality_right,
    Category.assoc]

private theorem comm_whiskerRight {F G : ModuleFunctor k C M M} (α : F ⟶ G)
    (H : ModuleFunctor k C M M) (c : C) (m : M) :
    (Functor.whiskerLeft H.functor α.natTrans).app (c ⊙ₗ m) ≫ δₗ (comp G H).functor c m =
      δₗ (comp F H).functor c m ≫ c ⊴ₗ (Functor.whiskerLeft H.functor α.natTrans).app m := by
  change α.natTrans.app (H.functor.obj (c ⊙ₗ m)) ≫
      G.functor.map (δₗ H.functor c m) ≫ δₗ G.functor c (H.functor.obj m) =
    (F.functor.map (δₗ H.functor c m) ≫ δₗ F.functor c (H.functor.obj m)) ≫
      c ⊴ₗ α.natTrans.app (H.functor.obj m)
  rw [← α.natTrans.naturality_assoc, α.comm, Category.assoc]

/-- The dual category `C*_M` of a monoidal category `C` with respect to a module category `M`: the
category of right exact module endofunctors of `M` and their morphisms, monoidal with tensor
product `F ⊗ G` the composite `F ∘ G`, which applies `G` first, and unit the identity functor.


-/
instance instMonoidalCategory : MonoidalCategory (ModuleFunctor k C M M) where
  tensorObj F G := comp F G
  tensorUnit := id k C M
  whiskerLeft F G H β :=
    { natTrans := Functor.whiskerRight β.natTrans F.functor, comm := comm_whiskerLeft F β }
  whiskerRight {F G} α H :=
    { natTrans := Functor.whiskerLeft H.functor α.natTrans, comm := comm_whiskerRight α H }
  associator := compAssoc
  leftUnitor := idComp
  rightUnitor := compId
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := by ext; simp [comp]
  tensorHom_comp_tensorHom _ _ _ _ := by ext; simp [comp]
  whiskerLeft_id _ _ := by ext; simp [comp]
  id_whiskerRight _ _ := by ext; simp [comp]
  associator_naturality _ _ _ := by ext; simp [comp]
  leftUnitor_naturality _ := by ext; simp [comp, id]
  rightUnitor_naturality _ := by ext; simp [comp, id]
  pentagon _ _ _ _ := by ext; simp [comp]
  triangle _ _ := by ext; simp [comp, id]

end ModuleFunctor

end Canon
