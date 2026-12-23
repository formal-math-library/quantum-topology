/-
Every bimodule endofunctor of the regular bimodule category is tensoring with a central
object.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEnd

/-!
# The bimodule endofunctors of the regular bimodule form the centre

For a bimodule endofunctor `F` of the regular bimodule category of `C`, the object `F (𝟙_ C)`
has a half-braiding made of the two lineators at the unit object, and `F` is isomorphic to
tensoring with it.  A bimodule transformation is given by its component at the unit object.
So `TensorCat.RegularEnd.ofCenter` is an equivalence from the Drinfeld centre
(`TensorCat.RegularEnd.equivalence`).
-/

noncomputable section

namespace TensorCat.RegularEnd

open CategoryTheory CategoryTheory.Limits MonoidalCategory DrinfeldCenter
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

variable (F : BimoduleFunctor k C C C C)

/-- The isomorphism `F U ≅ F 1 ⊗ U` from the right lineator at the unit object. -/
def rightIso (U : C) : F.toFunctor.obj U ≅ F.toFunctor.obj (𝟙_ C) ⊗ U :=
  F.toFunctor.mapIso (λ_ U).symm ≪≫ (Functor.RightLinear.μᵣIso F.toFunctor (𝟙_ C) U).symm

/-- The isomorphism `F U ≅ U ⊗ F 1` from the left lineator at the unit object. -/
def leftIso (U : C) : F.toFunctor.obj U ≅ U ⊗ F.toFunctor.obj (𝟙_ C) :=
  F.toFunctor.mapIso (ρ_ U).symm ≪≫ (Functor.LeftLinear.μₗIso F.toFunctor U (𝟙_ C)).symm

/-- The isomorphism `F U ≅ F 𝟙 ⊗ U` from the right lineator. -/
theorem rightIso_hom (U : C) :
    (rightIso F U).hom = F.toFunctor.map (λ_ U).inv ≫ δᵣ F.toFunctor (𝟙_ C) U :=
  rfl

/-- The isomorphism `F U ≅ U ⊗ F 𝟙` from the left lineator. -/
theorem leftIso_hom (U : C) :
    (leftIso F U).hom = F.toFunctor.map (ρ_ U).inv ≫ δₗ F.toFunctor U (𝟙_ C) :=
  rfl

/-- The isomorphism from the right lineator is natural. -/
@[reassoc]
theorem rightIso_naturality {U U' : C} (f : U ⟶ U') :
    F.toFunctor.map f ≫ (rightIso F U').hom =
      (rightIso F U).hom ≫ F.toFunctor.obj (𝟙_ C) ◁ f := by
  simp only [rightIso_hom, Category.assoc, ← Functor.map_comp_assoc,
    leftUnitor_inv_naturality]
  rw [Functor.map_comp_assoc]
  congr 1
  exact δᵣ_naturality_right F.toFunctor (𝟙_ C) f

/-- The isomorphism from the left lineator is natural. -/
@[reassoc]
theorem leftIso_naturality {U U' : C} (f : U ⟶ U') :
    F.toFunctor.map f ≫ (leftIso F U').hom =
      (leftIso F U).hom ≫ f ▷ F.toFunctor.obj (𝟙_ C) := by
  simp only [leftIso_hom, Category.assoc, ← Functor.map_comp_assoc,
    rightUnitor_inv_naturality]
  rw [Functor.map_comp_assoc]
  congr 1
  exact δₗ_naturality_left F.toFunctor f (𝟙_ C)

/-- The right lineator in terms of the isomorphisms `F U ≅ F 1 ⊗ U`. -/
theorem δᵣ_comp_rightIso (U U' : C) :
    δᵣ F.toFunctor U U' ≫ (rightIso F U).hom ▷ U' =
      (rightIso F (U ⊗ U')).hom ≫ (α_ _ _ _).inv := by
  have h := δᵣ_associativity F.toFunctor (𝟙_ C) U U'
  simp only [rightIso_hom, comp_whiskerRight, Category.assoc] at *
  have h2 := δᵣ_naturality_left F.toFunctor (λ_ U).inv U'
  change δᵣ F.toFunctor U U' ≫ F.toFunctor.map (λ_ U).inv ▷ U' ≫
      δᵣ F.toFunctor (𝟙_ C) U ▷ U' = _
  change F.toFunctor.map ((λ_ U).inv ▷ U') ≫ δᵣ F.toFunctor (𝟙_ C ⊗ U) U' =
    δᵣ F.toFunctor U U' ≫ F.toFunctor.map (λ_ U).inv ▷ U' at h2
  change δᵣ F.toFunctor (𝟙_ C) (U ⊗ U') ≫ (α_ _ _ _).inv =
    F.toFunctor.map (α_ (𝟙_ C) U U').inv ≫ δᵣ F.toFunctor (𝟙_ C ⊗ U) U' ≫
      δᵣ F.toFunctor (𝟙_ C) U ▷ U' at h
  rw [h, ← Functor.map_comp_assoc,
    show (λ_ (U ⊗ U')).inv ≫ (α_ (𝟙_ C) U U').inv = (λ_ U).inv ▷ U' by monoidal, reassoc_of% h2]

/-- The left lineator in terms of the isomorphisms `F U ≅ U ⊗ F 1`. -/
theorem δₗ_comp_leftIso (U U' : C) :
    δₗ F.toFunctor U U' ≫ U ◁ (leftIso F U').hom =
      (leftIso F (U ⊗ U')).hom ≫ (α_ _ _ _).hom := by
  have h := δₗ_associativity F.toFunctor U U' (𝟙_ C)
  simp only [leftIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc] at *
  have h2 := δₗ_naturality_right F.toFunctor U (ρ_ U').inv
  change δₗ F.toFunctor U U' ≫ U ◁ F.toFunctor.map (ρ_ U').inv ≫
      U ◁ δₗ F.toFunctor U' (𝟙_ C) = _
  change F.toFunctor.map (U ◁ (ρ_ U').inv) ≫ δₗ F.toFunctor U (U' ⊗ 𝟙_ C) =
    δₗ F.toFunctor U U' ≫ U ◁ F.toFunctor.map (ρ_ U').inv at h2
  change δₗ F.toFunctor (U ⊗ U') (𝟙_ C) ≫ (α_ _ _ _).hom =
    F.toFunctor.map (α_ U U' (𝟙_ C)).hom ≫ δₗ F.toFunctor U (U' ⊗ 𝟙_ C) ≫
      U ◁ δₗ F.toFunctor U' (𝟙_ C) at h
  rw [h, ← Functor.map_comp_assoc,
    show (ρ_ (U ⊗ U')).inv ≫ (α_ U U' (𝟙_ C)).hom = U ◁ (ρ_ U').inv by monoidal, reassoc_of% h2]

/-- The middle associativity at the unit object, in terms of the two isomorphisms. -/
theorem δᵣ_comp_leftIso (U U' : C) :
    δᵣ F.toFunctor U U' ≫ (leftIso F U).hom ▷ U' ≫ (α_ _ _ _).hom =
      δₗ F.toFunctor U U' ≫ U ◁ (rightIso F U').hom := by
  have h := F.middle U (𝟙_ C) U'
  have h1 := δᵣ_naturality_left F.toFunctor (ρ_ U).inv U'
  have h2 := δₗ_naturality_right F.toFunctor U (λ_ U').inv
  change F.toFunctor.map (α_ U (𝟙_ C) U').hom ≫ δₗ F.toFunctor U (𝟙_ C ⊗ U') ≫
      U ◁ δᵣ F.toFunctor (𝟙_ C) U' =
    δᵣ F.toFunctor (U ⊗ 𝟙_ C) U' ≫ δₗ F.toFunctor U (𝟙_ C) ▷ U' ≫ (α_ _ _ _).hom at h
  change F.toFunctor.map ((ρ_ U).inv ▷ U') ≫ δᵣ F.toFunctor (U ⊗ 𝟙_ C) U' =
    δᵣ F.toFunctor U U' ≫ F.toFunctor.map (ρ_ U).inv ▷ U' at h1
  change F.toFunctor.map (U ◁ (λ_ U').inv) ≫ δₗ F.toFunctor U (𝟙_ C ⊗ U') =
    δₗ F.toFunctor U U' ≫ U ◁ F.toFunctor.map (λ_ U').inv at h2
  simp only [leftIso_hom, rightIso_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← reassoc_of% h1, ← h, ← reassoc_of% h2, ← Functor.map_comp_assoc,
    show (ρ_ U).inv ▷ U' ≫ (α_ U (𝟙_ C) U').hom = U ◁ (λ_ U').inv by monoidal]

/-- The half-braiding on `F 1`. -/
def halfBraidingOfEnd : HalfBraiding (F.toFunctor.obj (𝟙_ C)) where
  β U := (rightIso F U).symm ≪≫ leftIso F U
  monoidal U U' := by
    simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [Iso.inv_comp_eq, ← Category.assoc _ (α_ _ _ _).inv, ← δᵣ_comp_rightIso, Category.assoc,
      hom_inv_whiskerRight_assoc, reassoc_of% δᵣ_comp_leftIso, whiskerLeft_hom_inv_assoc,
      ← Category.assoc, δₗ_comp_leftIso]
    simp
  naturality {U U'} f := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← cancel_epi (rightIso F U).hom, ← rightIso_naturality_assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, leftIso_naturality]

/-- The central object of a bimodule endofunctor. -/
def toCenter : DrinfeldCenter C :=
  DrinfeldCenter.mk (F.toFunctor.obj (𝟙_ C)) (halfBraidingOfEnd F)

section Linear

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]

/-- A bimodule endofunctor is isomorphic to tensoring with its central object. -/
def toCenterIso : F ≅ centerMul k (toCenter F) where
  hom := ⟨{ app := fun m => (rightIso F m).hom
            naturality := fun m m' g => rightIso_naturality F g }, by
    constructor
    · intro c m
      change δₗ F.toFunctor c m ≫ c ◁ (rightIso F m).hom =
        (rightIso F (c ⊗ m)).hom ≫ (α_ _ _ _).inv ≫
          ((rightIso F c).inv ≫ (leftIso F c).hom) ▷ m ≫ (α_ _ _ _).hom
      rw [← Category.assoc _ (α_ _ _ _).inv, ← δᵣ_comp_rightIso, comp_whiskerRight,
        Category.assoc, Category.assoc, hom_inv_whiskerRight_assoc, δᵣ_comp_leftIso]
    · intro m d
      exact δᵣ_comp_rightIso F m d⟩
  inv := ⟨{ app := fun m => (rightIso F m).inv
            naturality := fun m m' g => by
              change F.toFunctor.obj (𝟙_ C) ◁ g ≫ (rightIso F m').inv =
                (rightIso F m).inv ≫ F.toFunctor.map g
              rw [Iso.comp_inv_eq, Category.assoc, rightIso_naturality, Iso.inv_hom_id_assoc] }, by
    constructor
    · intro c m
      change ((α_ _ _ _).inv ≫ ((rightIso F c).inv ≫ (leftIso F c).hom) ▷ m ≫ (α_ _ _ _).hom) ≫
          c ◁ (rightIso F m).inv =
        (rightIso F (c ⊗ m)).inv ≫ δₗ F.toFunctor c m
      rw [← cancel_epi (rightIso F (c ⊗ m)).hom, Iso.hom_inv_id_assoc, Category.assoc,
        ← Category.assoc _ (α_ _ _ _).inv, ← δᵣ_comp_rightIso, comp_whiskerRight]
      simp only [Category.assoc, hom_inv_whiskerRight_assoc]
      rw [reassoc_of% δᵣ_comp_leftIso, whiskerLeft_hom_inv]
      exact Category.comp_id _
    · intro m d
      change (α_ _ _ _).inv ≫ (rightIso F m).inv ▷ d =
        (rightIso F (m ⊗ d)).inv ≫ δᵣ F.toFunctor m d
      rw [← cancel_epi (rightIso F (m ⊗ d)).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
        ← δᵣ_comp_rightIso, Category.assoc, hom_inv_whiskerRight]
      exact Category.comp_id _⟩
  hom_inv_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (rightIso F m).hom_inv_id))
  inv_hom_id := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (rightIso F m).inv_hom_id))

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)] [Preadditive C] [Linear k C] in
/-- A natural family `X ⊗ m ⟶ Y ⊗ m` compatible with the associators is right whiskering by
the morphism read off at the unit object. -/
theorem eq_whiskerRight_of_module {X Y : C} (n : ∀ m : C, X ⊗ m ⟶ Y ⊗ m)
    (hnat : ∀ {m m' : C} (g : m ⟶ m'), X ◁ g ≫ n m' = n m ≫ Y ◁ g)
    (hmod : ∀ m d : C, (α_ X m d).inv ≫ n m ▷ d = n (m ⊗ d) ≫ (α_ Y m d).inv) (m : C) :
    n m = ((ρ_ X).inv ≫ n (𝟙_ C) ≫ (ρ_ Y).hom) ▷ m := by
  rw [comp_whiskerRight, comp_whiskerRight,
    show (ρ_ X).inv ▷ m = X ◁ (λ_ m).inv ≫ (α_ X (𝟙_ C) m).inv by monoidal, Category.assoc,
    reassoc_of% hmod, reassoc_of% hnat]
  simp

/-- A bimodule transformation between tensorings with central objects is right whiskering by
the morphism read off at the unit object. -/
theorem app_eq_whiskerRight {z z' : DrinfeldCenter C} (η : centerMul k z ⟶ centerMul k z')
    (m : C) :
    η.1.app m = ((ρ_ ((forget C).obj z)).inv ≫ η.1.app (𝟙_ C) ≫
      (ρ_ ((forget C).obj z')).hom) ▷ m :=
  eq_whiskerRight_of_module (fun m => η.1.app m) (fun g => η.1.naturality g)
    (fun m d => η.2.2 m d) m

instance : (ofCenter (C := C) k).Faithful where
  map_injective {z z'} _ _ h :=
    DrinfeldCenter.hom_ext <| (whiskerRight_iff _ _).1
      (congrArg (fun η : centerMul k z ⟶ centerMul k z' => η.1.app (𝟙_ C)) h)

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)] [Preadditive C] [Linear k C] in
/-- A morphism whose whiskering commutes with the swaps commutes with the half-braidings. -/
theorem comm_of_swap {z z' : DrinfeldCenter C} (f : (forget C).obj z ⟶ (forget C).obj z') (U : C)
    (h : (swapIso z U (𝟙_ C)).hom ≫ U ◁ (f ▷ 𝟙_ C) =
      f ▷ (U ⊗ 𝟙_ C) ≫ (swapIso z' U (𝟙_ C)).hom) :
    f ▷ U ≫ (halfBraiding z' U).hom = (halfBraiding z U).hom ≫ U ◁ f := by
  refine (whiskerRight_iff _ _).1 ?_
  simp only [swapIso_hom, associator_inv_naturality_left_assoc, Category.assoc,
    cancel_epi, ← associator_naturality_middle] at h
  rw [comp_whiskerRight, comp_whiskerRight, ← cancel_mono (α_ U ((forget C).obj z') (𝟙_ C)).hom,
    Category.assoc, Category.assoc]
  exact h.symm

instance : (ofCenter (C := C) k).Full where
  map_surjective {z z'} η := by
    refine ⟨DrinfeldCenter.homMk ((ρ_ ((forget C).obj z)).inv ≫ η.1.app (𝟙_ C) ≫
      (ρ_ ((forget C).obj z')).hom) fun U => comm_of_swap _ U ?_,
      BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (app_eq_whiskerRight η m).symm))⟩
    exact ((congrArg (fun t => (swapIso z U (𝟙_ C)).hom ≫ U ◁ t)
      (app_eq_whiskerRight η (𝟙_ C))).symm.trans (η.2.1 U (𝟙_ C))).trans
      (congrArg (· ≫ (swapIso z' U (𝟙_ C)).hom) (app_eq_whiskerRight η (U ⊗ 𝟙_ C)))

instance : (ofCenter (C := C) k).EssSurj where
  mem_essImage G := ⟨toCenter G, ⟨(toCenterIso G).symm⟩⟩

instance : (ofCenter (C := C) k).IsEquivalence where

/-- The centre is equivalent to the category of bimodule endofunctors of the regular
bimodule category. -/
def equivalence : DrinfeldCenter C ≌ BimoduleFunctor k C C C C :=
  (ofCenter k).asEquivalence

end Linear

end TensorCat.RegularEnd
