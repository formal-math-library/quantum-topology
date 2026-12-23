import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSquare
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SingleMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Target
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived

/-!
# Maps from objects that represent the sections of presheaves

Let `G` be a functor to presheaves of modules, and let objects `P X` represent the sections of its
values over the objects `X` of a category. Then the presheaf of the maps from the objects `P X` to a
complex is the cohomology of the right derived functor of `G`.

## Main results

* `WebsterWilliamson.nonempty_mapsTo_iso`
* `WebsterWilliamson.nonempty_sheafify_mapsTo_iso`
* `WebsterWilliamson.nonempty_mapsSheaf_represented_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {D : Type*} [Category* D] [Abelian D]
  [Linear R D] [HasDerivedCategory D] [EnoughInjectives D] [LocallySmall.{0} (Plus D)]
  [HasDerivedCategory (Cᵒᵖ ⥤ ModuleCat.{0} R)] {G : D ⥤ Cᵒᵖ ⥤ ModuleCat.{0} R} [G.Additive]
  [G.Linear R] {P : C ⥤ D} {e : ∀ X, (G.obj (P.obj X)).obj (op X)}

/-- The maps from the objects that represent the sections of the values of a functor `G` to a
complex are the cohomology of the right derived functor of `G`. -/
theorem nonempty_mapsTo_iso
    (he : ∀ X I, Function.Bijective fun f : P.obj X ⟶ I ↦ (G.map f).app (op X) (e X))
    (hP : ∀ {X Y : C} (a : X ⟶ Y),
      (G.obj (P.obj Y)).map a.op (e Y) = (G.map (P.map a)).app (op X) (e X)) :
    Nonempty (mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj (P ⋙ Plus.singleFunctor D 0).op ≅
      G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0) := by
  let H := G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ 0
  let c (X : C) : (H.obj ((Plus.singleFunctor D 0).obj (P.obj X))).obj (op X) :=
    ((derivedSingleClass G 0).app (P.obj X)).app (op X) (e X)
  have hc {X Y : C} (a : X ⟶ Y) : (H.obj ((Plus.singleFunctor D 0).obj (P.obj Y))).map a.op (c Y) =
      (H.map ((Plus.singleFunctor D 0).map (P.map a))).app (op X) (c X) := by
    have h₁ := congr($(((derivedSingleClass G 0).app (P.obj Y)).naturality a.op) (e Y))
    have h₂ := congr(($((derivedSingleClass G 0).naturality (P.map a))).app (op X) (e X))
    exact h₁.symm.trans
      ((congrArg (((derivedSingleClass G 0).app (P.obj Y)).app (op X)) (hP a)).trans h₂)
  let φ (M : Plus D) (X : C) :
      ((Plus.singleFunctor D 0).obj (P.obj X) ⟶ M) →ₗ[R] (H.obj M).obj (op X) :=
    { toFun f := (H.map f).app (op X) (c X)
      map_add' f g := congr(($(H.map_add (f := f) (g := g))).app (op X) (c X))
      map_smul' r f := congr(($(H.map_smul r f)).app (op X) (c X)) }
  have hφ (M : Plus D) (X : C) : Function.Bijective (φ M X) :=
    bijective_map_derivedSingleClass (G := G) (j := 0) ((evaluation _ _).obj (op X)) (he X) M
  let ψ (M : Plus D) (X : C) := (mapsToEquiv R).symm.trans (.ofBijective (φ M X) (hφ M X))
  have hψ {M : Plus D} {X : C} (f : (Plus.singleFunctor D 0).obj (P.obj X) ⟶ M) :
      ψ M X (mapsToEquiv R f) = φ M X f :=
    congrArg (φ M X) ((mapsToEquiv R).symm_apply_apply f)
  refine ⟨NatIso.ofComponents (fun M ↦ NatIso.ofComponents (fun X ↦ (ψ M X.unop).toModuleIso)
    fun {X Y} a ↦ mapsTo_ext R fun f ↦ ?_) fun {M M'} g ↦ NatTrans.ext (funext fun X ↦
      mapsTo_ext R fun f ↦ ?_)⟩
  · let g := (Plus.singleFunctor D 0).map (P.map a.unop)
    refine (congrArg (ψ M Y.unop) (map_mapsToEquiv g f)).trans ((hψ (g ≫ f)).trans ?_)
    refine congr(($(H.map_comp g f)).app Y (c Y.unop)).trans
      ((congrArg ((H.map f).app Y) (hc a.unop).symm).trans
        (congr($((H.map f).naturality a) (c X.unop)).trans ?_))
    exact congrArg ((H.obj M).map a) (hψ f).symm
  · refine (congrArg (ψ M' X.unop) (map_app_mapsToEquiv g f)).trans ((hψ (f ≫ g)).trans ?_)
    exact congr(($(H.map_comp f g)).app X (c X.unop)).trans
      (congrArg ((H.map g).app X) (hψ f).symm)

/-- The cohomology of the right derived functor of an exact functor. -/
def homologyExactIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] (n : ℤ) :
    T.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ n ≅ Plus.homologyFunctor _ n ⋙ T :=
  Functor.isoWhiskerRight (rightDerivedExactIso T) _ ≪≫ T.mapDerivedPlusHomologyIso n

section Sheaf

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {A : Type*} [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  [EnoughInjectives A] [LocallySmall.{0} (Plus A)] {T : A ⥤ Sheaf J (ModuleCat.{0} R)}
  [T.Additive] [T.Linear R] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Let objects `P X` represent the sections over `X` of the values of an exact functor `T`. Then
the sheaf of the maps from these objects to a complex is the value of `T` on its cohomology. -/
theorem nonempty_sheafify_mapsTo_iso {P : C ⥤ A} {e : ∀ X, (T.obj (P.obj X)).obj.obj (op X)}
    (he : ∀ X I, Function.Bijective fun f : P.obj X ⟶ I ↦ (T.map f).hom.app (op X) (e X))
    (hP : ∀ {X Y : C} (a : X ⟶ Y), (T.obj (P.obj Y)).obj.map a.op (e Y) =
      (T.map (P.map a)).hom.app (op X) (e X)) :
    Nonempty ((mapsTo R ⋙ (Functor.whiskeringLeft _ _ _).obj (P ⋙ Plus.singleFunctor _ 0).op) ⋙
      presheafToSheaf J _ ≅ Plus.homologyFunctor _ 0 ⋙ T) := by
  let := HasDerivedCategory.standard (Cᵒᵖ ⥤ ModuleCat.{0} R)
  let := HasDerivedCategory.standard (Sheaf J (ModuleCat.{0} R))
  let G := T ⋙ sheafToPresheaf J (ModuleCat.{0} R)
  obtain ⟨i₁⟩ := nonempty_mapsTo_iso (G := G) (P := P) he hP
  let i₂ := derivedSquareIso (𝟭 _) (presheafToSheaf J _) (F' := G) (F := T)
    (Functor.isoWhiskerLeft T (asIso (sheafificationAdjunction J _).counit) ≪≫ T.rightUnitor ≪≫
      T.leftUnitor.symm)
  exact ⟨Functor.isoWhiskerRight i₁ (presheafToSheaf J _) ≪≫
    Functor.isoWhiskerLeft G.rightDerivedFunctorPlus
      ((presheafToSheaf J (ModuleCat.{0} R)).mapDerivedPlusHomologyIso 0).symm ≪≫
    Functor.isoWhiskerRight (i₂ ≪≫ Functor.isoWhiskerRight (Functor.mapDerivedPlusId _)
      T.rightDerivedFunctorPlus) (Plus.homologyFunctor _ 0) ≪≫ homologyExactIso T 0⟩

/-- Let the objects `E X K` represent the sections over `X` of the values of an exact functor `T`.
Then the sheaf of the maps from these objects to a complex is the value of `T` on its cohomology. -/
theorem nonempty_mapsSheaf_represented_iso {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
    [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)] {K : A}
    {e : ∀ X, (T.obj ((E.obj X).obj K)).obj.obj (op X)}
    (he : ∀ X I, Function.Bijective fun f : (E.obj X).obj K ⟶ I ↦ (T.map f).hom.app (op X) (e X))
    (hE : ∀ {X Y : C} (a : X ⟶ Y), (T.obj ((E.obj Y).obj K)).obj.map a.op (e Y) =
      (T.map ((E.map a).app K)).hom.app (op X) (e X)) :
    Nonempty ((mapsSheaf J R (derivedFamily E)).flip.obj (op ((Plus.singleFunctor _ 0).obj K)) ≅
      Plus.homologyFunctor _ 0 ⋙ T) := by
  obtain ⟨i⟩ := nonempty_sheafify_mapsTo_iso (P := E.flip.obj K) he hE
  exact ⟨mapsSheafSingleIso E K J ≪≫ i⟩

end Sheaf

end WebsterWilliamson
