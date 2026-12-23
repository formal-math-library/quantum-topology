import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Local
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Restriction

/-!
# Maps from the restriction of a sheaf to an object, extended by zero

The maps from the restriction of a sheaf `K` to an object `X` of a site, extended by zero, to a
sheaf `L` are the maps between the restrictions of `K` and `L` to `X`.

## Main definitions

* `WebsterWilliamson.restrictedMapsEquiv`: the bijection.
-/

open CategoryTheory Limits MonoidalCategory Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {X : C}

section

variable {K L : Cᵒᵖ ⥤ ModuleCat.{0} R} (β : (Over.forget X).op ⋙ K ⟶ (Over.forget X).op ⋙ L)

/-- A map between the restrictions to `X`, on an object over `X`. -/
def restrictedApp {Y : C} (f : Y ⟶ X) : K.obj (op Y) →ₗ[R] L.obj (op Y) :=
  (β.app (op (Over.mk f))).hom

theorem restrictedApp_map {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (k : K.obj (op Y)) :
    restrictedApp β (g ≫ f) (K.map g.op k) = L.map g.op (restrictedApp β f k) :=
  ConcreteCategory.congr_hom (β.naturality (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op) k

/-- The map from the tensor product with the linear combinations of the maps to `X` that a map
between the restrictions to `X` defines, on an object. -/
def tensorLift (Y : C) : ((Y ⟶ X) →₀ R) ⊗[R] K.obj (op Y) →ₗ[R] L.obj (op Y) :=
  TensorProduct.lift (Finsupp.linearCombination R fun f : Y ⟶ X ↦ restrictedApp β f)

theorem tensorLift_single_tmul {Y : C} (f : Y ⟶ X) (k : K.obj (op Y)) :
    tensorLift β Y (Finsupp.single f 1 ⊗ₜ k) = restrictedApp β f k := by
  simp [tensorLift]

theorem map_single_tmul {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (k : K.obj (op Y)) :
    ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K).map g.op
      ((Finsupp.single f 1 : (Y ⟶ X) →₀ R) ⊗ₜ[R] k) =
        (Finsupp.single (g ≫ f) 1 : (Z ⟶ X) →₀ R) ⊗ₜ[R] K.map g.op k :=
  congrArg (fun a : (Z ⟶ X) →₀ R ↦ a ⊗ₜ[R] K.map g.op k) Finsupp.mapDomain_single

variable (X K L)

/-- The maps from the tensor product of a presheaf with the linear combinations of the maps to `X`
are the maps between the restrictions to `X`. -/
def tensorMapsEquiv : ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K ⟶ L) ≃ₗ[R]
    ((Over.forget X).op ⋙ K ⟶ (Over.forget X).op ⋙ L) where
  toFun α :=
    { app Y := ModuleCat.ofHom ((α.app (op Y.unop.left)).hom ∘ₗ TensorProduct.mk R
        ((Y.unop.left ⟶ X) →₀ R) (K.obj (op Y.unop.left)) (Finsupp.single Y.unop.hom 1))
      naturality Y Z g := ModuleCat.hom_ext (LinearMap.ext fun k ↦ by
        refine Eq.trans (congrArg (α.app (op Z.unop.left)) ?_)
          (ConcreteCategory.congr_hom (α.naturality g.unop.left.op) _)
        refine Eq.trans ?_ (map_single_tmul Y.unop.hom g.unop.left k).symm
        rw [Over.w]
        rfl) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun β :=
    { app Y := ModuleCat.ofHom (tensorLift β Y.unop)
      naturality Y Z g := ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun f ↦
        LinearMap.ext_ring (LinearMap.ext fun k ↦
          (congrArg (tensorLift β Z.unop) (map_single_tmul f g.unop k)).trans
            ((tensorLift_single_tmul β _ _).trans ((restrictedApp_map β f g.unop k).trans
              (congrArg (L.map g) (tensorLift_single_tmul β f k).symm)))))) }
  left_inv _ := NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext
    (Finsupp.lhom_ext' fun f ↦ LinearMap.ext_ring (LinearMap.ext fun k ↦
      tensorLift_single_tmul _ f k))))
  right_inv β := NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext (LinearMap.ext fun k ↦
    tensorLift_single_tmul β Y.unop.hom k))

end

variable [EssentiallySmall.{0} C] {J : GrothendieckTopology C} (K L : Sheaf J (ModuleCat.{0} R))

variable (X) in
/-- The maps from the restriction of a sheaf to `X`, extended by zero, to a sheaf are the maps
between the restrictions to `X`. -/
def restrictedMapsEquiv : (((extendedRestriction J R).obj X).obj K ⟶ L) ≃ₗ[R]
    ((Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ L.obj) :=
  (linearHomEquiv (sheafificationAdjunction J _) R ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K.obj)
    L).trans (tensorMapsEquiv X K.obj L.obj)

variable {K L}

/-- The map between the restrictions to `X` sends a section `s` over an object `Y` to the value at
the tensor product of the map from `Y` to `X` with `s`. -/
theorem restrictedApp_restrictedMapsEquiv (ψ : ((extendedRestriction J R).obj X).obj K ⟶ L) {Y : C}
    (f : Y ⟶ X) (s : K.obj.obj (op Y)) : restrictedApp (restrictedMapsEquiv X K L ψ) f s =
      ψ.hom.app (op Y) ((toSheafify J ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ K.obj)).app (op Y)
        ((Finsupp.single f 1 : (Y ⟶ X) →₀ R) ⊗ₜ[R] s)) :=
  congr(($((sheafificationAdjunction J (ModuleCat.{0} R)).homEquiv_unit (f := ψ))).app (op Y)
    ((Finsupp.single f 1 : (Y ⟶ X) →₀ R) ⊗ₜ[R] s))

theorem restrictedApp_extendedRestriction_map {K' : Sheaf J (ModuleCat.{0} R)} (φ : K ⟶ K')
    (ψ : ((extendedRestriction J R).obj X).obj K' ⟶ L) {Y : C} (f : Y ⟶ X) (s : K.obj.obj (op Y)) :
    restrictedApp (restrictedMapsEquiv X K L (((extendedRestriction J R).obj X).map φ ≫ ψ)) f s =
      restrictedApp (restrictedMapsEquiv X K' L ψ) f (φ.hom.app (op Y) s) := by
  rw [restrictedApp_restrictedMapsEquiv, restrictedApp_restrictedMapsEquiv]
  exact congrArg (ψ.hom.app (op Y)) (sheafify_app_toSheafify
    ((yoneda.obj X ⋙ ModuleCat.free R) ◁ φ.hom) ((Finsupp.single f 1 : (Y ⟶ X) →₀ R) ⊗ₜ[R] s))

theorem restrictedApp_extendedRestriction_map_app {X' : C} (g : X ⟶ X')
    (ψ : ((extendedRestriction J R).obj X').obj K ⟶ L) {Y : C} (f : Y ⟶ X) (s : K.obj.obj (op Y)) :
    restrictedApp (restrictedMapsEquiv X K L (((extendedRestriction J R).map g).app K ≫ ψ)) f s =
      restrictedApp (restrictedMapsEquiv X' K L ψ) (f ≫ g) s := by
  rw [restrictedApp_restrictedMapsEquiv, restrictedApp_restrictedMapsEquiv]
  refine congrArg (ψ.hom.app (op Y)) ((sheafify_app_toSheafify
    (Functor.whiskerRight (yoneda.map g) (ModuleCat.free R) ▷ K.obj)
      ((Finsupp.single f 1 : (Y ⟶ X) →₀ R) ⊗ₜ[R] s)).trans ?_)
  exact congrArg (fun a : (Y ⟶ X') →₀ R ↦ (toSheafify J ((yoneda.obj X' ⋙ ModuleCat.free R) ⊗
    K.obj)).app (op Y) (a ⊗ₜ[R] s)) Finsupp.mapDomain_single

theorem extendedRestriction_hom_eq_zero
    (h : ∀ ⦃Y : C⦄, (Y ⟶ X) → ∀ s : L.obj.obj (op Y), s = 0)
    (f : ((extendedRestriction J R).obj X).obj K ⟶ L) : f = 0 :=
  (restrictedMapsEquiv X K L).map_eq_zero_iff.1 (NatTrans.ext (funext fun Y ↦
    ModuleCat.hom_ext (LinearMap.ext fun _ ↦ h Y.unop.hom _)))

end WebsterWilliamson
