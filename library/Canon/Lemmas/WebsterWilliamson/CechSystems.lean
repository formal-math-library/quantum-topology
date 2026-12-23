import Canon.Lemmas.CategoryTheory.Sites.CechContraction
import Canon.Lemmas.WebsterWilliamson.PowerSystems

/-!
# Projective systems of sheaves on a Čech nerve

Let `Y` be a presheaf of nonempty sets on a site. The inverse image on the Čech nerve of `Y` is
fully faithful on bounded below derived categories of projective systems of sheaves of modules over
the quotients by the powers of a number.

## Main results

* `WebsterWilliamson.Adic.full_and_faithful_mapDerivedPlus_mapPowerSystem`: a contraction gives such
  a result.
* `WebsterWilliamson.Adic.full_and_faithful_mapDerivedPlus_pullbackSheaf`: the result.
-/

open CategoryTheory Limits CechSite

noncomputable section

namespace WebsterWilliamson.Adic

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] (c : ℕ) {G H : A ⥤ B}
  [G.Additive] [H.Additive] (τ : G ⟶ H)

/-- The transformation of functors of systems that a transformation of functors gives. -/
def mapPowerSystemTrans : mapPowerSystem c G ⟶ mapPowerSystem c H where
  app K := ObjectProperty.homMk (Functor.whiskerLeft K.obj τ)
  naturality _ _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ τ.naturality _))

variable {τ} {K : PowerSystem A c}

/-- A map of systems is an epimorphism if it is one on each member. -/
theorem epi_mapPowerSystemTrans_app (h : ∀ m, Epi (τ.app (K.obj.obj m))) :
    Epi ((mapPowerSystemTrans c τ).app K) :=
  (ObjectProperty.ι _).epi_of_epi_map
    (@NatTrans.epi_of_epi_app _ _ _ _ _ _ (Functor.whiskerLeft K.obj τ) h)

/-- A map of systems is an isomorphism if it is one on each member. -/
theorem isIso_mapPowerSystemTrans_app (h : ∀ m, IsIso (τ.app (K.obj.obj m))) :
    IsIso ((mapPowerSystemTrans c τ).app K) :=
  @isIso_of_fully_faithful _ _ _ _ (ObjectProperty.ι _) _ _ _ _ _
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ (Functor.whiskerLeft K.obj τ) h)

end

section

universe v u v' u'

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{0} A] [IsGrothendieckAbelian.{0} B] {a : A ⥤ B} [a.Additive]
  [PreservesFiniteLimits a] [PreservesFiniteColimits a] [a.Full] [a.Faithful] {D T : B ⥤ B}
  {S : B ⥤ A} [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D] [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] [S.Additive] [PreservesFiniteLimits S]
  [PreservesFiniteColimits S] (ε : D ⟶ 𝟭 B) (α : D ⟶ T)
  (β : S ⋙ a ⟶ T) (hε : ∀ X, Epi (ε.app (a.obj X))) (hα : ∀ X, IsIso (α.app (a.obj X)))
  (hβ : ∀ X, IsIso (β.app (a.obj X)))

include hε hα hβ

/-- An exact and fully faithful functor with a right adjoint and a contraction gives a fully
faithful functor of bounded below derived categories of projective systems. -/
theorem full_and_faithful_mapDerivedPlus_mapPowerSystem {F : B ⥤ A} (adj : a ⊣ F) (c : ℕ) :
    (mapPowerSystem c a).mapDerivedPlus.Full ∧ (mapPowerSystem c a).mapDerivedPlus.Faithful :=
  have := adj.right_adjoint_additive
  (powerSystemAdjunction c adj).full_and_faithful_mapDerivedPlus_of_contraction
    (D := mapPowerSystem c D) (T := mapPowerSystem c T) (S := mapPowerSystem c S)
    (a := mapPowerSystem c a)
    (mapPowerSystemTrans c ε) (mapPowerSystemTrans c α) (mapPowerSystemTrans c β)
    (fun _ ↦ epi_mapPowerSystemTrans_app c fun _ ↦ hε _)
    (fun _ ↦ isIso_mapPowerSystemTrans_app c fun _ ↦ hα _)
    fun _ ↦ isIso_mapPowerSystemTrans_app c fun _ ↦ hβ _

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (Y : Cᵒᵖ ⥤ Type)
  [∀ c, Nonempty (Y.obj c)] (J : GrothendieckTopology C) (R : Type) [CommRing R] (c : ℕ)

/-- The inverse image on the Čech nerve of a presheaf of nonempty sets is fully faithful on bounded
below derived categories of projective systems of sheaves of modules. -/
theorem full_and_faithful_mapDerivedPlus_pullbackSheaf :
    (mapPowerSystem c (pullbackSheaf Y J (ModuleCat.{0} R))).mapDerivedPlus.Full ∧
      (mapPowerSystem c (pullbackSheaf Y J (ModuleCat.{0} R))).mapDerivedPlus.Faithful :=
  full_and_faithful_mapDerivedPlus_mapPowerSystem (copiesFold J R) (copiesToCones J R)
    (pointsToCones J R) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
      ((proj Y).sheafAdjunctionCocontinuous _ _ _) c

end WebsterWilliamson.Adic
