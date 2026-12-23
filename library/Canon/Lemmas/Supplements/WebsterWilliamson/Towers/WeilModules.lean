import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Weil sheaves of modules

Over a finite field, a Weil sheaf on a quotient stack is a sheaf over the algebraic closure with an
isomorphism with its inverse image under the Frobenius automorphism. The Weil sheaves of modules
over a ring `R` form an abelian category, and its projective systems are the Weil systems.

## Main definitions

* `WebsterWilliamson.WeilModule S F R`: the Weil sheaves of `R`-modules.
* `WebsterWilliamson.WeilModule.systemEquivalence S F R`: the Weil systems are the projective
  systems of Weil sheaves.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The inverse image of sheaves under the Frobenius automorphism. -/
abbrev frobeniusSheafPullback : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (LisseEtale.conj
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).sheafPushforwardContinuous _ _ _

instance : (frobeniusSheafPullback S F R).Additive where

/-- The Weil sheaves of `R`-modules: the sheaves over the algebraic closure with an isomorphism with
their inverse image under the Frobenius automorphism. -/
def WeilModule : Type 1 :=
  ObjectProperty.FullSubcategory fun V : Endofunctor.Algebra (frobeniusSheafPullback S F R) ↦
    IsIso V.str
  deriving Category, Preadditive

namespace WeilModule

variable {S F R} in
theorem hom_ext {V W : WeilModule S F R} {f g : V ⟶ W} (h : f.hom.f = g.hom.f) : f = g :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext h)

/-- The underlying sheaf of a Weil sheaf. -/
def forget : WeilModule S F R ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  ObjectProperty.ι _ ⋙ Endofunctor.Algebra.forget _

/-- A Weil system as a projective system of Weil sheaves. -/
def ofSystem : WeilSystem S F R ⥤ ℕᵒᵖ ⥤ WeilModule S F R where
  obj V :=
    { obj m := ⟨⟨V.obj.a.obj m, V.obj.str.app m⟩,
        have := V.property
        inferInstanceAs (IsIso (V.obj.str.app m))⟩
      map f := ObjectProperty.homMk ⟨V.obj.a.map f, V.obj.str.naturality f⟩
      map_id m := hom_ext (V.obj.a.map_id m)
      map_comp f g := hom_ext (V.obj.a.map_comp f g) }
  map f :=
    { app m := ObjectProperty.homMk ⟨f.hom.f.app m, congr(($(f.hom.h)).app m)⟩
      naturality _ _ g := hom_ext (f.hom.f.naturality g) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A projective system of Weil sheaves as a Weil system. -/
def toSystem : (ℕᵒᵖ ⥤ WeilModule S F R) ⥤ WeilSystem S F R where
  obj V := ⟨⟨V ⋙ forget S F R, { app m := (V.obj m).obj.str, naturality _ _ f := (V.map f).hom.h }⟩,
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m ↦ (V.obj m).property⟩
  map f := ObjectProperty.homMk
    ⟨Functor.whiskerRight f (forget S F R), NatTrans.ext (funext fun m ↦ (f.app m).hom.h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Weil systems are the projective systems of Weil sheaves. -/
def systemEquivalence : WeilSystem S F R ≌ ℕᵒᵖ ⥤ WeilModule S F R where
  functor := ofSystem S F R
  inverse := toSystem S F R
  unitIso := .refl _
  counitIso := .refl _
  functor_unitIso_comp _ := rfl

/-- The value at a terminal object is left adjoint to the constant functors. -/
def evaluationAdjunction {J C : Type*} [Category* J] [Category* C] {T : J} (hT : IsTerminal T) :
    (evaluation J C).obj T ⊣ Functor.const J where
  unit :=
    { app V :=
        { app j := V.map (hT.from j)
          naturality i j f := (V.map_comp _ _).symm.trans
            ((congrArg V.map (hT.comp_from f)).trans (Category.comp_id _).symm) }
      naturality V W f := NatTrans.ext (funext fun j ↦ (f.naturality _).symm) }
  counit := { app X := 𝟙 X }
  left_triangle_components V := by
    dsimp
    rw [hT.hom_ext (hT.from T) (𝟙 T), V.map_id, Category.comp_id]
  right_triangle_components X := by
    ext
    simp

/-- The first member of a Weil system. -/
def first : WeilSystem S F R ⥤ WeilModule S F R :=
  ofSystem S F R ⋙ (evaluation _ _).obj (op 0)

/-- The Weil sheaves as constant systems. -/
def const : WeilModule S F R ⥤ WeilSystem S F R :=
  Functor.const _ ⋙ toSystem S F R

/-- The first member is left adjoint to the constant systems. -/
def firstAdjunction : first S F R ⊣ const S F R :=
  (systemEquivalence S F R).toAdjunction.comp
    (evaluationAdjunction (terminalOpOfInitial (isInitialBot : IsInitial (⊥ : ℕ))))

instance : IsIso (firstAdjunction S F R).counit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun V ↦
    have h : (firstAdjunction S F R).counit.app V = 𝟙 V :=
      hom_ext ((Category.id_comp _).trans (Category.id_comp _))
    h ▸ IsIso.id V

instance : Reflective (const S F R) where
  toFull := (firstAdjunction S F R).fullyFaithfulROfIsIsoCounit.full
  toFaithful := (firstAdjunction S F R).fullyFaithfulROfIsIsoCounit.faithful
  L := first S F R
  adj := firstAdjunction S F R

instance : (forget S F R).Faithful where
  map_injective h := hom_ext h

instance : (forget S F R).ReflectsIsomorphisms where
  reflects {V W} f hf := by
    have : IsIso f.hom.f := hf
    have : IsIso f.hom := Endofunctor.Algebra.iso_of_iso f.hom
    exact (ObjectProperty.isIso_hom_iff f).1 this

instance : HasFiniteLimits (WeilModule S F R) where
  out _ _ _ := hasLimitsOfShape_of_reflective (const S F R)

instance : HasFiniteColimits (WeilModule S F R) where
  out _ _ _ := hasColimitsOfShape_of_reflective (const S F R)

instance : PreservesFiniteLimits (forget S F R) where
  preservesFiniteLimits J _ _ :=
    inferInstanceAs (PreservesLimitsOfShape J (const S F R ⋙ forgetSystem S F R ⋙
      (evaluation _ _).obj (op 0)))

instance : PreservesFiniteLimits (first S F R) where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J (first S F R ⋙ forget S F R) :=
      inferInstanceAs (PreservesLimitsOfShape J (forgetSystem S F R ⋙ (evaluation _ _).obj (op 0)))
    have := reflectsLimitsOfShape_of_reflectsIsomorphisms (J := J) (G := forget S F R)
    exact preservesLimitsOfShape_of_reflects_of_preserves (first S F R) (forget S F R)

instance : (first S F R).Additive where

instance : (const S F R).Additive where

instance : Abelian (WeilModule S F R) :=
  abelianOfAdjunction (const S F R) (first S F R) (asIso (firstAdjunction S F R).counit)
    (firstAdjunction S F R)

instance : (forget S F R).Additive where

instance : PreservesFiniteColimits (forget S F R) where
  preservesFiniteColimits J _ _ := ⟨fun {D} ↦ by
    have : PreservesColimit (D ⋙ const S F R) (first S F R) :=
      have := (firstAdjunction S F R).isLeftAdjoint
      inferInstance
    have : PreservesColimit (D ⋙ const S F R) (first S F R ⋙ forget S F R) :=
      inferInstanceAs (PreservesColimit _ (forgetSystem S F R ⋙ (evaluation _ _).obj (op 0)))
    have h := colimit.isColimit (D ⋙ const S F R)
    have : PreservesColimit (D ⋙ const S F R ⋙ first S F R) (forget S F R) :=
      preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves (first S F R) h)
        (isColimitOfPreserves (first S F R ⋙ forget S F R) h)
    exact preservesColimit_of_iso_diagram (forget S F R)
      (Functor.isoWhiskerLeft D (asIso (firstAdjunction S F R).counit))⟩

end WeilModule

end WebsterWilliamson
