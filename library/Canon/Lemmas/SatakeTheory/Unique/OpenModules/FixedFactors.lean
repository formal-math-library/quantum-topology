import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.Counit
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.Decomposition
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.RightAdjoint

/-!
# Maps from external products with a fixed module

Over a smooth affine scheme maps of quasi-coherent D-modules are known from their composites with
the maps from the differential operators.  So a left adjoint functor that is bijective on the maps
from the differential operators, after composition with a fixed map, is so on the maps from all
quasi-coherent D-modules.  This applies to the external products with a fixed coherent module, which
are not coherent.

## Main results

* `SatakeTheory.bijective_map_comp_of_freeDModule`: maps from a left adjoint functor.
* `SatakeTheory.bijective_externalProduct_map_of_isAffine`: maps of external products with one module.
* `SatakeTheory.externalProduct_hom_eq_zero_of_isAffine`: external products with different modules.
-/

noncomputable section

universe v u₁ u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake Limits
  Opposite

namespace SatakeTheory

/-- Maps between values of a functor on a full subcategory. -/
theorem bijective_map_ι_comp {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C}
    {G : C ⥤ D} {A B : P.FullSubcategory}
    (h : Function.Bijective (G.map : (A.obj ⟶ B.obj) → _)) :
    Function.Bijective ((P.ι ⋙ G).map : (A ⟶ B) → _) :=
  h.comp (P.fullyFaithfulι.map_bijective A B)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsAffine X.left] {B C : DModule X}

/-- The D-module of differential operators, as a quasi-coherent one. -/
@[reducible] def freeDModule (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] : DModule X :=
  ⟨operatorModule X, isQuasicoherentDModule_unit⟩

/-- A map of quasi-coherent D-modules on an affine scheme is an isomorphism if it is bijective on
the maps from the differential operators. -/
theorem isIso_of_bijective_freeDModule (g : B ⟶ C)
    (h : Function.Bijective fun f : freeDModule X ⟶ B => f ≫ g) : IsIso g := by
  have : ((forgetAction X).obj B.obj).IsQuasicoherent := B.property
  have : ((forgetAction X).obj C.obj).IsQuasicoherent := C.property
  have hX := isAffineOpen_top X.left
  have e (M : DModule X) := (bijective_unit_hom_app_top M.obj).comp
    ((isQuasicoherentDModule X).fullyFaithfulι.homEquiv (X := freeDModule X) (Y := M)).bijective
  have : IsIso ((isQuasicoherentDModule X).ι.map g) :=
    LanglandsSatake.isIso_of_isLocalizingOn g.hom fun x =>
      ⟨⊤, hX, trivial, Scheme.Modules.isLocalizingOn_of_isAffineOpen hX,
        Scheme.Modules.isLocalizingOn_of_isAffineOpen hX,
        (Function.Bijective.of_comp_iff _ (e B)).1 ((e C).comp h)⟩
  exact isIso_of_reflects_iso g (isQuasicoherentDModule X).ι

/-- **Maps from a left adjoint functor** are known from those from the differential operators. -/
theorem bijective_map_comp_of_freeDModule {D : Type u₁} [Category.{v} D] (Y : DModule X ⥤ D)
    [Y.IsLeftAdjoint] {K : D} (u : Y.obj B ⟶ K)
    (h : Function.Bijective fun f : freeDModule X ⟶ B => Y.map f ≫ u) (A : DModule X) :
    Function.Bijective fun f : A ⟶ B => Y.map f ≫ u := by
  let a := Adjunction.ofIsLeftAdjoint Y
  let g := a.homEquiv _ _ u
  have key (A : DModule X) : (fun f : A ⟶ B => f ≫ g) =
      a.homEquiv _ _ ∘ fun f : A ⟶ B => Y.map f ≫ u :=
    funext fun f => (a.homEquiv_naturality_left f u).symm
  have : IsIso g := isIso_of_bijective_freeDModule g
    ((key _).symm ▸ (a.homEquiv _ _).bijective.comp h)
  refine (Function.Bijective.of_comp_iff' (a.homEquiv _ _).bijective _).1 ?_
  rw [← key]
  exact (asIso g).homToEquiv.bijective

/-- **Maps between values of a left adjoint functor** are known from those from the value at the
differential operators. -/
theorem bijective_map_of_freeDModule {D : Type u₁} [Category.{v} D] (Y : DModule X ⥤ D)
    [Y.IsLeftAdjoint] (h : Function.Bijective (Y.map : (freeDModule X ⟶ B) → _)) (A : DModule X) :
    Function.Bijective (Y.map : (A ⟶ B) → _) := by
  have h' := bijective_map_comp_of_freeDModule Y (𝟙 (Y.obj B)) (by simpa using h) A
  simpa using h'

attribute [local instance] smooth_prod

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact Y.hom]
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **Maps of external products with a fixed coherent module** whose endomorphisms are the scalars
are those of the first factors. -/
theorem bijective_externalProduct_map_of_isAffine (hN : IsCoherentDModule N)
    (hk : ∀ f : N ⟶ N, ∃ r : k, f = r • 𝟙 N) (h0 : ¬ IsZero N) (A B : DModule X) :
    Function.Bijective (((isQuasicoherentDModule X).ι ⋙ (externalProduct X Y).flip.obj N).map :
      (A ⟶ B) → _) := by
  have : IsNoetherian X.left := { LocallyOfFiniteType.isLocallyNoetherian X.hom with }
  have := isLeftAdjoint_externalProduct_flip (X := X) N
  have h : Function.Bijective (((externalProduct X Y).flip.obj N).map :
      ((freeDModule X).obj ⟶ B.obj) → _) :=
    bijective_externalProduct_map (isCoherentDModule_operatorModule X) hN B.property hk h0
  exact bijective_map_of_freeDModule _ (bijective_map_ι_comp h) A

/-- If there are no maps from a coherent module `N` to `N'` there are none between their external
products with modules on an affine scheme. -/
theorem externalProduct_hom_eq_zero_of_isAffine (hN : IsCoherentDModule N)
    (hN' : isQuasicoherentDModule Y N') (h0 : ∀ f : N ⟶ N', f = 0) (A B : DModule X)
    (g : ((externalProduct X Y).obj A.obj).obj N ⟶ ((externalProduct X Y).obj B.obj).obj N') :
    g = 0 := by
  have : IsNoetherian X.left := { LocallyOfFiniteType.isLocallyNoetherian X.hom with }
  have := isLeftAdjoint_externalProduct_flip (X := X) N
  let F := (isQuasicoherentDModule X).ι ⋙ (externalProduct X Y).flip.obj N
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := DModule X)
  have h := bijective_map_comp_of_freeDModule F
    (0 : F.obj Z ⟶ ((externalProduct X Y).obj B.obj).obj N') ⟨fun f f' _ => hZ.eq_of_tgt f f',
      fun g => ⟨0, (externalProduct_hom_eq_zero (isCoherentDModule_operatorModule X) hN B.property
        hN' h0 _).trans (externalProduct_hom_eq_zero (isCoherentDModule_operatorModule X) hN
          B.property hN' h0 g).symm⟩⟩ A
  obtain ⟨f, rfl⟩ := h.2 g
  exact comp_zero

end SatakeTheory
