import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.SmoothExternal

/-!
# Comparisons of D-modules with crystals that keep external products

Let the derived categories of D-modules on smooth separated schemes of finite type be compared with
crystals such that the crystals of external products of complexes are the tensor products of the
pullbacks of the crystals, naturally in both complexes.  This file reads off what it says about
D-modules in one degree.

## Main definitions and results

* `SatakeTheory.externalSheaf`, `SatakeTheory.externalCrystal`: external products of sheaves.
* `SatakeTheory.KeepsExternalProducts`: compatibility with external products of complexes.
* `SatakeTheory.KeepsExternalProducts.nonempty_module_iso`: D-modules, naturally in both.
* `SatakeTheory.KeepsExternalProducts.nonempty_flip_iso`: one of the D-modules is fixed.
* `SatakeTheory.KeepsExternalProducts.takesExternalProducts`: objects.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory SSet
open DerivedCategory (singleFunctor)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory)
open LanglandsSpectral (colourPullback isSymmetricMonoidalFunctor_pullback sheafColours sheafTensor
  toSheafColours)

noncomputable section

namespace SatakeTheory

section

variable {A B C D K 𝒞 A₁ A₂ 𝒜 B₁ B₂ ℬ : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* K] [Category* 𝒞] [Category* A₁] [Category* A₂] [Category* 𝒜]
  [Category* B₁] [Category* B₂] [Category* ℬ]

/-- Restrict a description of a functor of pairs along functors in both variables. -/
def pairsIso {P : A ⥤ A₁} {Q : B ⥤ B₁} {S : A₁ × B₁ ⥤ C} {F : A × B ⥤ D} {R : D ⥤ C} {V : C ⥤ K}
    {W : K ⥤ 𝒞} {U₁ : A₁ ⥤ 𝒜} {U₂ : B₁ ⥤ ℬ} {T : 𝒜 × ℬ ⥤ 𝒞} (s : P.prod Q ⋙ S ≅ F ⋙ R)
    (j : S ⋙ V ⋙ W ≅ U₁.prod U₂ ⋙ T) : F ⋙ R ⋙ V ⋙ W ≅ (P ⋙ U₁).prod (Q ⋙ U₂) ⋙ T :=
  Functor.isoWhiskerRight s.symm (V ⋙ W) ≪≫ Functor.isoWhiskerLeft (P.prod Q) j

variable {F : A ⥤ B ⥤ C} {R : C ⥤ D} {V : D ⥤ K} {W : K ⥤ 𝒞} {P₁ : A ⥤ A₁} {P₂ : A₁ ⥤ A₂}
  {P₃ : A₂ ⥤ 𝒜} {Q₁ : B ⥤ B₁} {Q₂ : B₁ ⥤ B₂} {Q₃ : B₂ ⥤ ℬ}

/-- The values of a functor of pairs. -/
def pairsAppIso {T : 𝒜 × ℬ ⥤ 𝒞}
    (j : Functor.uncurry.obj F ⋙ R ⋙ V ⋙ W ≅ (P₁ ⋙ P₂ ⋙ P₃).prod (Q₁ ⋙ Q₂ ⋙ Q₃) ⋙ T) (M : A)
    (N : B) : W.obj (V.obj (R.obj ((F.obj M).obj N))) ≅
      T.obj (P₃.obj (P₂.obj (P₁.obj M)), Q₃.obj (Q₂.obj (Q₁.obj N))) :=
  j.app (M, N)

/-- Fix the second argument in a description of a functor of pairs by tensor products. -/
def pairsFlipIso [MonoidalCategory 𝒞] {p : 𝒜 ⥤ 𝒞} {q : ℬ ⥤ 𝒞}
    (j : Functor.uncurry.obj F ⋙ R ⋙ V ⋙ W ≅
      (P₁ ⋙ P₂ ⋙ P₃).prod (Q₁ ⋙ Q₂ ⋙ Q₃) ⋙ p.prod q ⋙ tensor 𝒞) (N : B) :
    F.flip.obj N ⋙ R ⋙ V ⋙ W ≅
      P₁ ⋙ P₂ ⋙ P₃ ⋙ p ⋙ tensorRight (q.obj (Q₃.obj (Q₂.obj (Q₁.obj N)))) :=
  NatIso.ofComponents (fun M => j.app (M, N)) fun {M M'} f => by
    have h := j.hom.naturality ((f, 𝟙 N) : (M, N) ⟶ (M', N))
    simpa using h

end

variable {k : Type u} [Field k] [CharZero k] {Y Z W : Prestack k}

/-- Pullback of sheaves, in the monoidal categories of sheaves. -/
def toSheafColoursIso (φ : W ⟶ Y) :
    (hoFunctor.map (underlyingPullback φ)).toFunctor ⋙ toSheafColours W ≅
      toSheafColours Y ⋙ colourPullback φ :=
  (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)).symm

/-- The external product of sheaves: the tensor product of the pullbacks. -/
def externalSheaf (φ : W ⟶ Y) (ψ : W ⟶ Z) : sheafColours Y × sheafColours Z ⥤ sheafColours W :=
  (colourPullback φ).prod (colourPullback ψ) ⋙ tensor (sheafColours W)

variable (φ : W ⟶ Y) (ψ : W ⟶ Z) {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
  {G : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {T : (QCoh W : SSet.{u + 1}) _⦋0⦌}

/-- External products of sheaves are tensor products of the pullbacks. -/
theorem isTensorOf_pullback_hoObj
    (i : (toSheafColours W).obj (hoObj T) ≅ (externalSheaf φ ψ).obj
      ((toSheafColours Y).obj (hoObj F), (toSheafColours Z).obj (hoObj G))) :
    IsTensorOf (qcohProj W)
      ![((underlyingPullback φ).app _ F).1, ((underlyingPullback ψ).app _ G).1] T.1 :=
  (Operators.isTensorOf_pair_iff (C := sheafTensor W)).2 ⟨i ≪≫
    (((toSheafColoursIso φ).app (hoObj F)).symm ⊗ᵢ ((toSheafColoursIso ψ).app (hoObj G)).symm)⟩

/-- External products of sheaves are tensor products of the pullbacks, for sheaves up to
isomorphism. -/
theorem isTensorOf_pullback {a : hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    {b : hoFunctor.obj (QCoh Z : SSet.{u + 1})} {c : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    (f : hoObj F ≅ a) (g : hoObj G ≅ b) (t : hoObj T ≅ c) (j : (toSheafColours W).obj c ≅
      (externalSheaf φ ψ).obj ((toSheafColours Y).obj a, (toSheafColours Z).obj b)) :
    IsTensorOf (qcohProj W)
      ![((underlyingPullback φ).app _ F).1, ((underlyingPullback ψ).app _ G).1] T.1 :=
  isTensorOf_pullback_hoObj φ ψ ((toSheafColours W).mapIso t ≪≫ j ≪≫ (externalSheaf φ ψ).mapIso
    (Iso.prod ((toSheafColours Y).mapIso f.symm) ((toSheafColours Z).mapIso g.symm)))

/-- The values of functors that keep external products are tensor products of the pullbacks. -/
theorem isTensorOf_pullback_values {A B C D A₁ B₁ : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* A₁] [Category* B₁] {P : A ⥤ B ⥤ C} {R : C ⥤ D}
    {V : D ⥤ hoFunctor.obj (QCoh W : SSet.{u + 1})} {P₁ : A ⥤ A₁} {Q₁ : B ⥤ B₁}
    {P₂ : A₁ ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    {Q₂ : B₁ ⥤ hoFunctor.obj (QCoh Z : SSet.{u + 1})} {M : A} {N : B}
    (f : hoObj F ≅ P₂.obj (P₁.obj M)) (g : hoObj G ≅ Q₂.obj (Q₁.obj N))
    (t : hoObj T ≅ V.obj (R.obj ((P.obj M).obj N)))
    (j : Functor.uncurry.obj P ⋙ R ⋙ V ⋙ toSheafColours W ≅
      (P₁ ⋙ P₂ ⋙ toSheafColours Y).prod (Q₁ ⋙ Q₂ ⋙ toSheafColours Z) ⋙ externalSheaf φ ψ) :
    IsTensorOf (qcohProj W)
      ![((underlyingPullback φ).app _ F).1, ((underlyingPullback ψ).app _ G).1] T.1 :=
  isTensorOf_pullback φ ψ f g t (pairsAppIso j M N)

/-- The external product of crystals on two schemes. -/
@[reducible] def externalCrystal (X Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    sheafColours (schemePrestack X.obj).deRham × sheafColours (schemePrestack Y.obj).deRham ⥤
      sheafColours (schemePrestack (smoothProd X Y).obj).deRham :=
  externalSheaf (Y := (schemePrestack X.obj).deRham) (Z := (schemePrestack Y.obj).deRham)
    (W := (schemePrestack (smoothProd X Y).obj).deRham) ((schemeDeRham k).map prod.fst)
    ((schemeDeRham k).map prod.snd)

attribute [local instance] smooth_of_fullSubcategory

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

variable (E) in
/-- Crystals of external products of complexes are external products of crystals, naturally in both
complexes. -/
structure KeepsExternalProducts : Prop where
  /-- The external product of two complexes. -/
  nonempty_iso (X Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    Nonempty (smoothExternal X Y ⋙ E (smoothProd X Y) ⋙ toSheafColours _ ≅
      (E X ⋙ toSheafColours _).prod (E Y ⋙ toSheafColours _) ⋙ externalCrystal X Y)

namespace KeepsExternalProducts

variable (h : KeepsExternalProducts E) {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  {m n r : ℤ}

include h

/-- **Crystals of external products of D-modules are external products of crystals**, naturally in
both D-modules. -/
theorem nonempty_module_iso (X Y : (smoothSeparatedFiniteType k).FullSubcategory) (e : m + n = r) :
    Nonempty (Functor.uncurry.obj (smoothExternalDModule X Y) ⋙
        singleFunctor (DModule (smoothProd X Y).obj) r ⋙ E (smoothProd X Y) ⋙ toSheafColours _ ≅
      (singleFunctor _ m ⋙ E X ⋙ toSheafColours _).prod
        (singleFunctor _ n ⋙ E Y ⋙ toSheafColours _) ⋙ externalCrystal X Y) :=
  (h.nonempty_iso X Y).map fun j => pairsIso (smoothExternalSingleIso X Y e) j

/-- The crystals of the external products with one D-module, naturally in the other. -/
theorem nonempty_flip_iso (e : m + n = r) (N : DModule Y.obj) :
    Nonempty ((smoothExternalDModule X Y).flip.obj N ⋙
        singleFunctor (DModule (smoothProd X Y).obj) r ⋙ E (smoothProd X Y) ⋙ toSheafColours _ ≅
      singleFunctor _ m ⋙ E X ⋙ toSheafColours _ ⋙
        colourPullback (X := (schemePrestack (smoothProd X Y).obj).deRham)
          (Y := (schemePrestack X.obj).deRham) ((schemeDeRham k).map prod.fst) ⋙
        tensorRight ((colourPullback (X := (schemePrestack (smoothProd X Y).obj).deRham)
          (Y := (schemePrestack Y.obj).deRham) ((schemeDeRham k).map prod.snd)).obj
            ((toSheafColours _).obj ((E Y).obj ((singleFunctor _ n).obj N))))) :=
  (h.nonempty_module_iso X Y e).map fun j => pairsFlipIso j N

/-- The crystal of the external product of two D-modules. -/
theorem nonempty_obj_iso (M : DModule X.obj) (N : DModule Y.obj) (e : m + n = r) :
    Nonempty ((toSheafColours _).obj ((E (smoothProd X Y)).obj
        ((singleFunctor _ r).obj (((smoothExternalDModule X Y).obj M).obj N))) ≅
      (externalCrystal X Y).obj ((toSheafColours _).obj ((E X).obj ((singleFunctor _ m).obj M)),
        (toSheafColours _).obj ((E Y).obj ((singleFunctor _ n).obj N)))) :=
  (h.nonempty_module_iso X Y e).map fun j => pairsAppIso j M N

/-- The crystals of external products are tensor products of pullbacks. -/
theorem takesExternalProducts : TakesExternalProducts E := by
  refine ⟨fun {X Y} M N m n F G T ⟨f⟩ ⟨g⟩ ht => ?_⟩
  rw [show externalDModule M N = ((smoothExternalDModule X Y).obj M).obj N from rfl] at ht
  obtain ⟨t⟩ := ht
  obtain ⟨j⟩ := h.nonempty_module_iso X Y (m := m) (n := n) rfl
  exact isTensorOf_pullback_values (Y := (schemePrestack X.obj).deRham)
    (Z := (schemePrestack Y.obj).deRham) (W := (schemePrestack (smoothProd X Y).obj).deRham) _ _ f g
    t j

end KeepsExternalProducts

end SatakeTheory

end
