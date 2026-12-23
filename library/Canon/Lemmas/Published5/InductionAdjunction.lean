/-
The adjunctions between induction and the functor that forgets the equivariant structure.
-/
import Canon.Lemmas.TensorCat.GroupAction
import Canon.Published5.Induction

/-!
# Induction is adjoint to forgetting the equivariant structure

For an action `T` of a finite group on an additive monoidal category, morphisms of equivariant
objects from `Y` to `Ind X` are the morphisms from `Y` to `X`, and those from `Ind X` to `Y` are the
morphisms from `X` to `Y`.

* `Published5.forgetAdjInduction`: induction is right adjoint to the forgetful functor.
* `Published5.inductionAdjForget`: induction is left adjoint to the forgetful functor.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

omit [Finite G] [Preadditive C] [HasFiniteBiproducts C] [∀ g, (T.F g).Additive] in
/-- The structure isomorphism of an equivariant object at the unit element. -/
theorem equivariant_u_one (Y : Equivariant T) : (Y.u 1).hom = T.unitIso.hom.app Y.obj := by
  have h1 {g g' : G} (hg : g = g') : (Y.u g).hom =
      eqToHom (congrArg (fun m => (T.F m).obj Y.obj) hg) ≫ (Y.u g').hom := by
    subst hg
    simp
  have h := Y.comm 1 1
  rw [h1 (one_mul 1), ← Category.assoc, cancel_mono] at h
  apply (T.F 1).map_injective
  rw [h, T.map_unitIso_hom_app, NatTrans.comp_app, T.congrIso_hom_app]

/-- The morphism of equivariant objects from `Y` to `Ind X` given by a morphism from `Y` to `X`. -/
def toInduction {Y : Equivariant T} {X : C} (f : Y.obj ⟶ X) : Y ⟶ inductionObj T X :=
  ⟨biproduct.lift fun g => (Y.u g).inv ≫ (T.F g).map f, isHom_inductionObj _ fun h g => by
    have h1 : (Y.u h).hom ≫ (Y.u (h * g)).inv =
        (T.F h).map (Y.u g).inv ≫ (T.γ h g).hom.app Y.obj := by
      rw [Iso.comp_inv_eq, Category.assoc, ← Y.comm, ← Functor.map_comp_assoc, Iso.inv_hom_id]
      simp
    rw [biproduct.lift_π, biproduct.lift_π, reassoc_of% h1, Functor.map_comp, Category.assoc]
    exact congrArg _ ((T.γ h g).hom.naturality f).symm⟩

/-- A morphism `f` out of the direct sum of the translates of `X` is a morphism of equivariant
objects when its component at `h * g` is determined by the translate by `h` of its component at
`g`. -/
theorem isHom_of_ι {Y : Equivariant T} {X : C} (f : (⨁ fun g => (T.F g).obj X) ⟶ Y.obj)
    (hf : ∀ h g, (T.F h).map (biproduct.ι (fun g => (T.F g).obj X) g ≫ f) ≫ (Y.u h).hom =
      (T.γ h g).hom.app X ≫ biproduct.ι (fun g => (T.F g).obj X) (h * g) ≫ f) :
    Equivariant.IsHom (inductionObj T X) Y f := fun h => map_biproduct_hom_ext (T.F h) fun g => by
  rw [← Functor.map_comp_assoc, hf]
  exact (map_ι_inductionShift_assoc T X h g f).symm

/-- The morphism of equivariant objects from `Ind X` to `Y` given by a morphism from `X` to `Y`. -/
def fromInduction {Y : Equivariant T} {X : C} (f : X ⟶ Y.obj) : inductionObj T X ⟶ Y :=
  ⟨biproduct.desc fun g => (T.F g).map f ≫ (Y.u g).hom, isHom_of_ι _ fun h g => by
    rw [biproduct.ι_desc, biproduct.ι_desc, Functor.map_comp, Category.assoc, Y.comm]
    exact (T.γ h g).hom.naturality_assoc f _⟩

/-- The components of the morphism to `Ind X`. -/
@[reassoc]
theorem toInduction_π {Y : Equivariant T} {X : C} (f : Y.obj ⟶ X) (g : G) :
    (toInduction f).1 ≫ biproduct.π (fun g => (T.F g).obj X) g = (Y.u g).inv ≫ (T.F g).map f :=
  biproduct.lift_π _ _

/-- The components of the morphism from `Ind X`. -/
@[reassoc]
theorem ι_fromInduction {Y : Equivariant T} {X : C} (f : X ⟶ Y.obj) (g : G) :
    biproduct.ι (fun g => (T.F g).obj X) g ≫ (fromInduction f).1 = (T.F g).map f ≫ (Y.u g).hom :=
  biproduct.ι_desc _ _

/-- The projection from `Ind X` to `X`. -/
def inductionCounit (X : C) : (⨁ fun g => (T.F g).obj X) ⟶ X :=
  biproduct.π (fun g => (T.F g).obj X) 1 ≫ T.unitIso.hom.app X

/-- The morphism to `Ind X` given by `f`, followed by the projection to `X`, is `f`. -/
theorem toInduction_counit {Y : Equivariant T} {X : C} (f : Y.obj ⟶ X) :
    (toInduction f).1 ≫ inductionCounit X = f := by
  rw [inductionCounit, toInduction_π_assoc, Iso.inv_comp_eq, equivariant_u_one]
  exact T.unitIso.hom.naturality f

/-- A morphism of equivariant objects to `Ind X` is determined by its composite with the projection
to `X`. -/
theorem toInduction_comp_counit {Y : Equivariant T} {X : C} (φ : Y ⟶ inductionObj T X) :
    toInduction (φ.1 ≫ inductionCounit X) = φ :=
  Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    have h1 : (T.F g).map φ.1 ≫ (inductionShift T X g).hom = (Y.u g).hom ≫ φ.1 := φ.2 g
    rw [toInduction_π, Iso.inv_comp_eq, inductionCounit, ← reassoc_of% h1]
    have h2 : (inductionShift T X g).hom ≫ biproduct.π (fun g => (T.F g).obj X) g =
        (T.F g).map (biproduct.π (fun g => (T.F g).obj X) 1 ≫ T.unitIso.hom.app X) := by
      rw [← biproduct.π_comp_eqToHom (fun g => (T.F g).obj X) (mul_one g), inductionShift_π_assoc,
        T.γ_app_one, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Functor.map_comp]
    rw [h2, Functor.map_comp])

/-- The inclusion of `X` in `Ind X`. -/
def inductionInclusion (X : C) : X ⟶ ⨁ fun g => (T.F g).obj X :=
  T.unitIso.inv.app X ≫ biproduct.ι (fun g => (T.F g).obj X) 1

/-- The inclusion of `X` followed by the morphism from `Ind X` given by `f` is `f`. -/
theorem inclusion_fromInduction {Y : Equivariant T} {X : C} (f : X ⟶ Y.obj) :
    inductionInclusion X ≫ (fromInduction f).1 = f := by
  have h1 := T.unitIso.hom.naturality f
  rw [inductionInclusion, Category.assoc, ι_fromInduction, equivariant_u_one, h1]
  exact T.unitIso.inv_hom_id_app_assoc X f

/-- A morphism of equivariant objects from `Ind X` is determined by its restriction to `X`. -/
theorem fromInduction_inclusion {Y : Equivariant T} {X : C} (φ : inductionObj T X ⟶ Y) :
    fromInduction (inductionInclusion X ≫ φ.1) = φ :=
  Equivariant.hom_ext (biproduct.hom_ext' _ _ fun g => by
    have h1 : (T.F g).map φ.1 ≫ (Y.u g).hom = (inductionShift T X g).hom ≫ φ.1 := φ.2 g
    have h2 : (T.F g).map (biproduct.ι (fun g => (T.F g).obj X) 1) ≫ (inductionShift T X g).hom =
        (T.F g).map (T.unitIso.hom.app X) ≫ biproduct.ι (fun g => (T.F g).obj X) g := by
      rw [map_ι_inductionShift, T.γ_app_one, Category.assoc,
        biproduct.eqToHom_comp_ι (fun g => (T.F g).obj X) (mul_one g).symm]
    have h3 : (T.F g).map (T.unitIso.inv.app X) ≫ (T.F g).map (T.unitIso.hom.app X) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      exact (T.F g).map_id X
    rw [ι_fromInduction, Functor.map_comp, Category.assoc, h1, inductionInclusion,
      Functor.map_comp, Category.assoc, reassoc_of% h2, reassoc_of% h3])

/-- The morphisms to the induced objects are natural in `X`. -/
theorem toInduction_comp {Y : Equivariant T} {X X' : C} (f : Y.obj ⟶ X) (g : X ⟶ X') :
    toInduction (f ≫ g) = toInduction f ≫ (induction T).map g :=
  Equivariant.hom_ext (biproduct.hom_ext _ _ fun h => by
    change _ = ((toInduction f).1 ≫ biproduct.map fun h => (T.F h).map g) ≫ _
    rw [Category.assoc, biproduct.map_π, toInduction_π, toInduction_π_assoc, Functor.map_comp])

/-- The morphisms from the induced objects are natural in `X`. -/
theorem comp_fromInduction {Y : Equivariant T} {X X' : C} (f : X ⟶ X') (g : X' ⟶ Y.obj) :
    fromInduction (f ≫ g) = (induction T).map f ≫ fromInduction g :=
  Equivariant.hom_ext (biproduct.hom_ext' _ _ fun h => by
    change _ = _ ≫ (biproduct.map fun h => (T.F h).map f) ≫ (fromInduction g).1
    rw [biproduct.ι_map_assoc, ι_fromInduction, ι_fromInduction, Functor.map_comp, Category.assoc])

/-- Induction is right adjoint to the functor that forgets the equivariant structure. -/
def forgetAdjInduction : Equivariant.forget T ⊣ induction T :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ X :=
        { toFun f := toInduction f
          invFun φ := φ.1 ≫ inductionCounit X
          left_inv f := toInduction_counit f
          right_inv φ := toInduction_comp_counit φ }
      homEquiv_naturality_left_symm _ _ := Category.assoc _ _ _
      homEquiv_naturality_right f g := toInduction_comp f g }

/-- Induction is left adjoint to the functor that forgets the equivariant structure. -/
def inductionAdjForget : induction T ⊣ Equivariant.forget T :=
  Adjunction.mkOfHomEquiv
    { homEquiv X _ :=
        { toFun φ := inductionInclusion X ≫ φ.1
          invFun f := fromInduction f
          left_inv φ := fromInduction_inclusion φ
          right_inv f := inclusion_fromInduction f }
      homEquiv_naturality_left_symm f g := comp_fromInduction f g
      homEquiv_naturality_right _ _ := (Category.assoc _ _ _).symm }

end Published5

end
