import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreCone
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedEndomorphisms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# The cohomology ring of a space

The cohomology ring of a space is the graded algebra of endomorphisms of all degrees of its constant
sheaf.  Continuous maps induce algebra maps.
-/

universe w u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal DirectSum

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- A left adjoint of a linear functor is linear. -/
theorem linear_of_adjunction {k C D : Type*} [Ring k] [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [G.Linear k] (adj : F ⊣ G) : F.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).injective
    simp [Adjunction.homEquiv_unit]

variable {k : Type u} [CommRing k] {X Y Z : TopCat.{u}}

/-- The multiplication of morphisms of sheaves by scalars. -/
@[implicit_reducible]
def sheafLinear (k : Type u) [CommRing k] (X : TopCat.{u}) :
    Linear k (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  inferInstanceAs (Linear k (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)))

attribute [local instance] sheafLinear endGRing endGAlgebra

instance (f : X ⟶ Y) : (pushforward (ModuleCat.{u} k) f).Linear k where
  map_smul _ _ := rfl

instance (f : X ⟶ Y) : (pullback (ModuleCat.{u} k) f).Linear k :=
  linear_of_adjunction (pullbackPushforwardAdjunction (ModuleCat.{u} k) f)

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

instance (n : ℤ) : (shiftFunctor (DPlus k X) n).Linear k where
  map_smul {A B} f r := by
    apply DerivedCategory.Plus.ι.map_injective
    rw [← cancel_mono ((DerivedCategory.Plus.ι.commShiftIso n).hom.app B),
      Functor.commShiftIso_hom_naturality, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      Linear.comp_smul, Linear.smul_comp, Functor.commShiftIso_hom_naturality]

instance (f : X ⟶ Y) : (inverseImagePlus k f).Linear k where
  map_smul a r := by
    apply DerivedCategory.Plus.ι.map_injective
    exact (pullback (ModuleCat.{u} k) f).mapDerivedCategory.map_smul r a.hom

variable (k) in
/-- The constant sheaf on the point, in degree zero. -/
def pointPlus : DPlus k (TopCat.of PUnit.{u + 1}) :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1})) (ModuleCat.{u} k)).obj
      (ModuleCat.of k k))

variable (k) in
/-- The constant sheaf on a space, as the inverse image from the point. -/
def constantPlus (X : TopCat.{u}) : DPlus k X :=
  (inverseImagePlus k (toPoint X)).obj (pointPlus k)

/-- The inverse image of the constant sheaf is the constant sheaf. -/
def pullConstantIso (f : X ⟶ Y) :
    (inverseImagePlus k f).obj (constantPlus k Y) ≅ constantPlus k X :=
  (inverseImagePlusCompIso f (toPoint Y)).app (pointPlus k)

/-- The inverse images of the constant sheaf compose. -/
theorem pullConstantIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (inverseImagePlus k f).map (pullConstantIso g).hom ≫ (pullConstantIso f).hom =
      (inverseImagePlusCompIso f g).hom.app (constantPlus k Z) ≫ (pullConstantIso (f ≫ g)).hom :=
  inverseImagePlusCompIso_assoc f g (toPoint Z) (pointPlus k)

variable (k) in
/-- The cohomology group of a space in degree `n`: the endomorphisms of degree `n` of the constant
sheaf. -/
abbrev CohomologyClass (X : TopCat.{u}) (n : ℤ) : Type _ :=
  ShiftedHom (constantPlus k X) (constantPlus k X) n

variable (k) in
/-- The cohomology ring of a space. -/
abbrev CohomologyRing (X : TopCat.{u}) : Type _ :=
  ⨁ n : ℤ, CohomologyClass k X n

/-- The inverse image of a cohomology class. -/
def pullClass (f : X ⟶ Y) {n : ℤ} (a : CohomologyClass k Y n) : CohomologyClass k X n :=
  transport (inverseImagePlus k f) (pullConstantIso f) a

theorem pullClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) {n : ℤ} (a : CohomologyClass k Z n) :
    pullClass (f ≫ g) a = pullClass f (pullClass g a) :=
  (transport_transport (inverseImagePlusCompIso f g) _ _ _ (pullConstantIso_comp f g) a).symm

theorem pullClass_id {n : ℤ} (a : CohomologyClass k X n) : pullClass (𝟙 X) a = a := by
  have h {b c : CohomologyClass k X n} (h : pullClass (𝟙 X) b = pullClass (𝟙 X) c) : b = c := by
    have : (inverseImagePlus k (𝟙 X)).Faithful :=
      Functor.Faithful.of_iso (inverseImagePlusIdIso k X).symm
    apply (inverseImagePlus k (𝟙 X)).map_injective
    rw [← cancel_mono (((inverseImagePlus k (𝟙 X)).commShiftIso n).hom.app (constantPlus k X) ≫
      (shiftFunctor (DPlus k X) n).map (pullConstantIso (𝟙 X)).hom)]
    simpa [pullClass, transport, ShiftedHom.map] using h
  exact h (pullClass_comp (𝟙 X) (𝟙 X) a).symm

variable (k) in
/-- The map between cohomology rings induced by a continuous map. -/
def cohomologyMap (f : X ⟶ Y) : CohomologyRing k Y →ₐ[k] CohomologyRing k X :=
  transportHom k (inverseImagePlus k f) (pullConstantIso f)

@[simp]
theorem cohomologyMap_of (f : X ⟶ Y) {n : ℤ} (a : CohomologyClass k Y n) :
    cohomologyMap k f (DirectSum.of (CohomologyClass k Y) n a) =
      DirectSum.of (CohomologyClass k X) n (pullClass f a) :=
  transportHom_of ..

end StatementNotions.WebsterWilliamson
