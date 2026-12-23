/-
Bifunctors applied to alternating Čech complexes.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso
import Canon.Lemmas.Algebra.Homology.Map2CochainComplex
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AlternatingCech.TotalBicomplex

/-!
# Bifunctors applied to alternating Čech complexes

If a bifunctor `S` applied to the values of `Φ` agrees, naturally, with `Φ'` applied to a
bifunctor `T`, then applying `S` to an alternating Čech complex of `Φ` and to a second complex
gives the alternating Čech complex of `Φ'` of the bifunctor `T` applied to the two complexes.

## Main results

* `KernelCalculus.CategoryTheory.AlternatingCech.map₂TotalOnIso`
* `KernelCalculus.CategoryTheory.AlternatingCech.descendTotalOnMap₂Iso`: the same on derived
  categories. -/

universe w w₁ w₂ w₃ w₄ w₅ w₆ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.CategoryTheory.AlternatingCech

open _root_.CategoryTheory.AlternatingCech

section General

variable {ι : Type w} [LinearOrder ι] {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  {A : Type u₂} [Category.{v₂} A] [Preadditive A] [HasFiniteProducts A]
  {B : Type u₃} [Category.{v₃} B] [Preadditive B]
  {E' : Type u₄} [Category.{v₄} E'] [Preadditive E']
  {A' : Type u₅} [Category.{v₅} A'] [Preadditive A'] [HasFiniteProducts A']

section AppliedTo

variable (S : A ⥤ B ⥤ A') [S.Additive] [∀ X, (S.obj X).Additive]

/-- A bifunctor with a complex in the second variable. -/
def appliedTo (L : CochainComplex B ℤ) : A ⥤ CochainComplex A' ℤ where
  obj a := ((S.obj a).mapHomologicalComplex (up ℤ)).obj L
  map f := (NatTrans.mapHomologicalComplex (S.map f) (up ℤ)).app L
  map_id a := HomologicalComplex.hom_ext _ _ fun q => NatTrans.congr_app (S.map_id a) (L.X q)
  map_comp f g := HomologicalComplex.hom_ext _ _ fun q =>
    NatTrans.congr_app (S.map_comp f g) (L.X q)

instance (L : CochainComplex B ℤ) : (appliedTo S L).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun q =>
    NatTrans.congr_app S.map_add (L.X q)

end AppliedTo

/-- Four commutative squares in a row. -/
theorem comp_four_squares {C : Type*} [Category C] {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : C}
    {a : X₀ ⟶ X₁} {g₁ : X₁ ⟶ X₂} {pr₀ : X₀ ⟶ Y₀} {pr₁ : X₁ ⟶ Y₁} {pr₂ : X₂ ⟶ Y₂}
    {g₂ : Y₁ ⟶ Y₂} {b : Y₀ ⟶ Y₁} {μ₁ : Y₀ ⟶ Z₀} {μ₂ : Y₁ ⟶ Z₁} {μ₃ : Y₂ ⟶ Z₂}
    {d₁ : Z₀ ⟶ Z₁} {d₂ : Z₁ ⟶ Z₂} {d : Z₀ ⟶ Z₂} (h₁ : g₁ ≫ pr₂ = pr₁ ≫ g₂)
    (h₂ : a ≫ pr₁ = pr₀ ≫ b) (h₃ : g₂ ≫ μ₃ = μ₂ ≫ d₂) (h₄ : b ≫ μ₂ = μ₁ ≫ d₁)
    (h₅ : d = d₁ ≫ d₂) : (a ≫ g₁) ≫ pr₂ ≫ μ₃ = (pr₀ ≫ μ₁) ≫ d := by
  subst h₅
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₃, reassoc_of% h₂, reassoc_of% h₄]

variable {Φ : E ⥤ Finset ι ⥤ A} [Φ.Additive] {Φ' : E' ⥤ Finset ι ⥤ A'} [Φ'.Additive]
  {S : A ⥤ B ⥤ A'} [S.Additive] [∀ X, (S.obj X).Additive]
  {T : E ⥤ B ⥤ E'} [T.Additive] [∀ X, (T.obj X).Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  (μ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj S ⋙ flipFunctor _ _ _ ≅
    T ⋙ (Functor.whiskeringRight _ _ _).obj Φ')

/-- The comparison of the values at a set, in one degree of the first complex. -/
def bifunctorValueIso (L : CochainComplex B ℤ) (M : E) (s : Finset ι) :
    (appliedTo S L).obj ((Φ.obj M).obj s) ≅
      ((system Φ').obj ((appliedTo T L).obj M)).obj s :=
  HomologicalComplex.Hom.isoOfComponents (fun q => ((μ.app M).app (L.X q)).app s)
    fun q q' _ => (NatTrans.congr_app ((μ.app M).hom.naturality (L.d q q')) s).symm

/-- The comparison of the systems of bicomplexes. -/
def bifunctorSystemIso (K : CochainComplex E ℤ) (L : CochainComplex B ℤ) :
    (system Φ).obj K ⋙ (appliedTo S L).mapHomologicalComplex (up ℤ) ≅
      (system (system Φ')).obj
        (((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) :=
  NatIso.ofComponents
    (fun s => HomologicalComplex.Hom.isoOfComponents
      (fun p => bifunctorValueIso μ L (K.X p) s)
      fun p p' _ => HomologicalComplex.hom_ext _ _ fun q =>
        (NatTrans.congr_app (NatTrans.congr_app (μ.hom.naturality (K.d p p')) (L.X q)) s).symm)
    fun {_ _} h => HomologicalComplex.hom_ext _ _ fun p => HomologicalComplex.hom_ext _ _ fun q =>
      ((μ.app (K.X p)).app (L.X q)).hom.naturality h

/-- The comparison of bicomplexes. -/
def bifunctorCechIso (K : CochainComplex E ℤ) (L : CochainComplex B ℤ) :
    ((S.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj ((totalOn Φ hU).obj K)).obj L ≅
      (totalOn (system Φ') hU).obj
        (((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) :=
  mapTotalIso (appliedTo S L) hU ((system Φ).obj K) ≪≫
    (totalFunctor hU).mapIso (bifunctorSystemIso μ K L)

/-- The typed form of the comparison in one degree. -/
def bifunctorCechHom (K : CochainComplex E ℤ) (L : CochainComplex B ℤ) (n : ℤ) :
    (appliedTo S L).obj (obj ((system Φ).obj K) U n) ⟶
      obj ((system (system Φ')).obj
        (((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L)) U n :=
  (bifunctorCechIso hU μ K L).hom.f n

lemma bifunctorCechHom_proj (K : CochainComplex E ℤ) (L : CochainComplex B ℤ) (n : ℤ)
    (s : Finset ι) (p : ℤ) :
    bifunctorCechHom hU μ K L n ≫ proj ((system (system Φ')).obj
        (((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L)) U n s p =
      (appliedTo S L).map (proj ((system Φ).obj K) U n s p) ≫
        (bifunctorValueIso μ L (K.X p) s).hom :=
  (Category.assoc _ _ _).trans ((whisker_eq _ (mapObj_proj _ n s p)).trans
    ((Category.assoc _ _ _).symm.trans (eq_whisker (mapObjIso_hom_proj _ _ n s p) _)))

lemma bifunctorCechIso_natural {K K' : CochainComplex E ℤ} (f : K ⟶ K')
    {L L' : CochainComplex B ℤ} (g : L ⟶ L') :
    (((S.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).map ((totalOn Φ hU).map f)).app L ≫
        ((S.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj ((totalOn Φ hU).obj K')).map g) ≫
        (bifunctorCechIso hU μ K' L').hom =
      (bifunctorCechIso hU μ K L).hom ≫ (totalOn (system Φ') hU).map
        (((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).map f).app L ≫
          ((T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K').map g) := by
  refine HomologicalComplex.hom_ext _ _ fun n => hom_ext fun s _ p _ => ?_
  refine ((Category.assoc _ _ _).trans
      (whisker_eq _ (bifunctorCechHom_proj hU μ K' L' n s p))).trans
    (Eq.trans ?_ ((Category.assoc _ _ _).trans ((whisker_eq _ (mapObj_proj _ n s p)).trans
      ((Category.assoc _ _ _).symm.trans
        (eq_whisker (bifunctorCechHom_proj hU μ K L n s p) _)))).symm)
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  show ((S.map (mapObj U ((system Φ).map f) n)).app (L.X q) ≫
      (S.obj (obj ((system Φ).obj K') U n)).map (g.f q)) ≫
        (S.map (proj ((system Φ).obj K') U n s p)).app (L'.X q) ≫
          ((μ.hom.app (K'.X p)).app (L'.X q)).app s =
    ((S.map (proj ((system Φ).obj K) U n s p)).app (L.X q) ≫
      ((μ.hom.app (K.X p)).app (L.X q)).app s) ≫
        (Φ'.map ((T.map (f.f p)).app (L.X q) ≫ (T.obj (K'.X p)).map (g.f q))).app s
  exact comp_four_squares
    (g₂ := (S.obj ((Φ.obj (K'.X p)).obj s)).map (g.f q))
    (b := (S.map ((Φ.map (f.f p)).app s)).app (L.X q))
    (μ₂ := ((μ.hom.app (K'.X p)).app (L.X q)).app s)
    (((S.map (proj ((system Φ).obj K') U n s p)).naturality (g.f q)))
    ((NatTrans.congr_app ((S.map_comp _ _).symm.trans ((congrArg S.map
      (mapObj_proj ((system Φ).map f) n s p)).trans (S.map_comp _ _))) (L.X q)))
    (NatTrans.congr_app ((μ.hom.app (K'.X p)).naturality (g.f q)) s)
    (NatTrans.congr_app (NatTrans.congr_app (μ.hom.naturality (f.f p)) (L.X q)) s)
    (NatTrans.congr_app (Φ'.map_comp _ _) s)

/-- The comparison of bicomplexes, natural in both complexes. -/
def bifunctorCechNatIso :
    totalOn Φ hU ⋙ S.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ≅
      T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
        (Functor.whiskeringRight _ _ _).obj (totalOn (system Φ') hU) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents (fun L => bifunctorCechIso hU μ K L)
      fun {L L'} g => by
        have h := bifunctorCechIso_natural hU μ (𝟙 K) g
        simpa using h)
    fun {K K'} f => NatTrans.ext <| funext fun L => by
      have h := bifunctorCechIso_natural hU μ f (𝟙 L)
      simpa using h

variable [∀ X : HomologicalComplex₂ E' (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  [∀ X : HomologicalComplex₂ A' (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ' ⋙ (evaluation (Finset ι) A').obj s)]

/-- **A bifunctor applied to an alternating Čech complex and a second complex.** -/
def map₂TotalOnIso :
    totalOn Φ hU ⋙ S.map₂CochainComplex ≅
      T.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj (totalOn Φ' hU) :=
  Functor.isoWhiskerLeft _ (Functor.map₂CochainComplexIsoTotal S).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (bifunctorCechNatIso hU μ) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.mapBifunctorHomologicalComplex (up ℤ) (up ℤ))
      (Functor.whiskeringRightObjCompIso _ _ ≪≫
        (Functor.whiskeringRight (CochainComplex B ℤ) _ _).mapIso (bicomplexTotalIso Φ' hU) ≪≫
        (Functor.whiskeringRightObjCompIso _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.map₂CochainComplexIsoTotal T)
      ((Functor.whiskeringRight _ _ _).obj (totalOn Φ' hU))

end General

section Derived

variable {ι : Type w} [LinearOrder ι] {E : Type u₁} [Category.{v₁} E] [Abelian E]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] {B : Type u₃} [Category.{v₃} B] [Abelian B]
  {F : Type u₄} [Category.{v₄} F] [Abelian F] {F' : Type u₆} [Category.{v₆} F'] [Abelian F']
  {A' : Type u₅} [Category.{v₅} A'] [Abelian A']
  [HasDerivedCategory.{w₁} E] [HasDerivedCategory.{w₂} A] [HasDerivedCategory.{w₃} B]
  [HasDerivedCategory.{w₄} F] [HasDerivedCategory.{w₅} F'] [HasDerivedCategory.{w₆} A']
  [∀ X : HomologicalComplex₂ F (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  [∀ X : HomologicalComplex₂ F' (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  [∀ X : HomologicalComplex₂ A' (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  {Φ : E ⥤ Finset ι ⥤ A} [Φ.Additive] {Φ' : F' ⥤ Finset ι ⥤ A'} [Φ'.Additive]
  {S : A ⥤ B ⥤ A'} [S.Additive] [∀ X, (S.obj X).Additive]
  {T : E ⥤ B ⥤ F} [T.Additive] [∀ X, (T.obj X).Additive]
  {R : F ⥤ F'} [R.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) R]
  [(T ⋙ (Functor.whiskeringRight _ _ _).obj R).Additive]
  [∀ X, ((T ⋙ (Functor.whiskeringRight _ _ _).obj R).obj X).Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
  (μ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj S ⋙ flipFunctor _ _ _ ≅
    (T ⋙ (Functor.whiskeringRight _ _ _).obj R) ⋙ (Functor.whiskeringRight _ _ _).obj Φ')
  (S' : DerivedCategory A ⥤ DerivedCategory B ⥤ DerivedCategory A')
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (S.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) S']
  (T' : DerivedCategory E ⥤ DerivedCategory B ⥤ DerivedCategory F)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso E (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (T.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) T']
  {R' : DerivedCategory F ⥤ DerivedCategory F'}
  (sq : DerivedCategory.Q ⋙ R' ≅ R.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)

/-- **A bifunctor applied to an alternating Čech complex, on derived categories.** -/
def descendTotalOnMap₂Iso :
    CochainComplex.descend (totalOn Φ hU) ⋙ S' ≅
      (T' ⋙ (Functor.whiskeringRight _ _ _).obj R') ⋙
        (Functor.whiskeringRight _ _ _).obj (CochainComplex.descend (totalOn Φ' hU)) :=
  letI : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso E (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
      ((totalOn Φ hU ⋙ S.map₂CochainComplex) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (CochainComplex.descend (totalOn Φ hU) ⋙ S') :=
    ⟨Functor.isoWhiskerRight (CochainComplex.descendFactors (totalOn Φ hU))
        (S' ⋙ (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q) ≪≫
      Functor.isoWhiskerLeft (totalOn Φ hU)
        (Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
          (HomologicalComplex.quasiIso A (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
          (S.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) S')⟩
  letI := Localization.Lifting₂.compSquare (L₁ := DerivedCategory.Q) (L₂ := DerivedCategory.Q)
    (HomologicalComplex.quasiIso E (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ)) sq
    T.map₂CochainComplex T'
  letI := Localization.Lifting₂.compSquare (L₁ := DerivedCategory.Q) (L₂ := DerivedCategory.Q)
    (HomologicalComplex.quasiIso E (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    (CochainComplex.descendFactors (totalOn Φ' hU))
    (T.map₂CochainComplex ⋙
      (Functor.whiskeringRight _ _ _).obj (R.mapHomologicalComplex (up ℤ)))
    (T' ⋙ (Functor.whiskeringRight _ _ _).obj R')
  Localization.lift₂NatIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso E (up ℤ)) (HomologicalComplex.quasiIso B (up ℤ))
    ((totalOn Φ hU ⋙ S.map₂CochainComplex) ⋙
      (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (((T.map₂CochainComplex ⋙
          (Functor.whiskeringRight _ _ _).obj (R.mapHomologicalComplex (up ℤ))) ⋙
        (Functor.whiskeringRight _ _ _).obj (totalOn Φ' hU)) ⋙
      (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (map₂TotalOnIso hU μ ≪≫
      Functor.isoWhiskerRight (Functor.map₂CochainComplexCompIso T R) _) _)

end Derived

end KernelCalculus.CategoryTheory.AlternatingCech

end
