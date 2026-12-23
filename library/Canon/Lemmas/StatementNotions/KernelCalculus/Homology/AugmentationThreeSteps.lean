/-
Augmentations of three steps on complexes and changes of the variables.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AugmentTwice
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AugmentationTermwise

/-!
# Augmentations of three steps keep changes of the variables

Two totalised augmentations with a step between them that is a functor applied term by term give
a map out of the composite of the three steps.  If the augmentations respect changes of the
variables in degree zero and the middle step does so, then so does this map.

## Main definitions and results

* `KernelCalculus.FloerLinks.termwiseMap`
* `KernelCalculus.FloerLinks.augmentThreeSteps`, `KernelCalculus.FloerLinks.ThreeStepsSquare`
* `KernelCalculus.FloerLinks.augmentThreeSteps_twist`,
  `KernelCalculus.FloerLinks.threeStepsSquare_augment` -/

open CategoryTheory Category Limits ComplexShape HomologicalComplex₂
  KernelCalculus.HomologicalComplex₂

noncomputable section

namespace KernelCalculus.FloerLinks

open KernelCalculus

/-- Exchanges of three steps followed by comparisons of the steps that carry them. -/
theorem carries_threeSteps {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {q T₁ : A ⥤ B} {E W : B ⥤ C} {Δ T₂ : C ⥤ D} {S : A ⥤ A} {S₁ : B ⥤ B}
    {S₂ : C ⥤ C} {S₃ : D ⥤ D} (α : q ⟶ T₁) (γ : E ⟶ W) (β : Δ ⟶ T₂)
    (d₁ : ∀ z, q.obj (S.obj z) ⟶ S₁.obj (q.obj z))
    (d₁' : ∀ z, T₁.obj (S.obj z) ⟶ S₁.obj (T₁.obj z))
    (d₂ : ∀ u, E.obj (S₁.obj u) ⟶ S₂.obj (E.obj u)) (d₂' : S₁ ⋙ W ⟶ W ⋙ S₂)
    (d₃ : S₂ ⋙ Δ ⟶ Δ ⋙ S₃) (d₃' : ∀ v, T₂.obj (S₂.obj v) ⟶ S₃.obj (T₂.obj v)) (M : A)
    (h₁ : d₁ M ≫ S₁.map (α.app M) = α.app (S.obj M) ≫ d₁' M)
    (h₂ : ∀ u, d₂ u ≫ S₂.map (γ.app u) = γ.app (S₁.obj u) ≫ d₂'.app u)
    (h₃ : ∀ v, d₃.app v ≫ S₃.map (β.app v) = β.app (S₂.obj v) ≫ d₃' v) :
    (Δ.map (E.map (d₁ M) ≫ d₂ (q.obj M)) ≫ d₃.app (E.obj (q.obj M))) ≫
        S₃.map (Δ.map (γ.app (q.obj M)) ≫ Δ.map (W.map (α.app M)) ≫ β.app (W.obj (T₁.obj M))) =
      (Δ.map (γ.app (q.obj (S.obj M))) ≫ Δ.map (W.map (α.app (S.obj M))) ≫
          β.app (W.obj (T₁.obj (S.obj M)))) ≫
        T₂.map (W.map (d₁' M) ≫ d₂'.app (T₁.obj M)) ≫ d₃' (W.obj (T₁.obj M)) := by
  have hn := d₃.naturality (γ.app (q.obj M) ≫ W.map (α.app M))
  have hγ := γ.naturality (d₁ M)
  have hd := d₂'.naturality (α.app M)
  have hW := congrArg W.map h₁
  dsimp at hn hd
  have key : (E.map (d₁ M) ≫ d₂ (q.obj M)) ≫ S₂.map (γ.app (q.obj M) ≫ W.map (α.app M)) =
      γ.app (q.obj (S.obj M)) ≫ W.map (α.app (S.obj M)) ≫ W.map (d₁' M) ≫
        d₂'.app (T₁.obj M) := by
    rw [S₂.map_comp, Category.assoc, reassoc_of% (h₂ (q.obj M)), ← hd, reassoc_of% hγ]
    rw [← W.map_comp_assoc (d₁ M), h₁, W.map_comp, Category.assoc]
  rw [← Δ.map_comp_assoc (γ.app (q.obj M)), S₃.map_comp, Category.assoc, ← reassoc_of% hn, h₃,
    ← Δ.map_comp_assoc, key]
  simp only [Functor.map_comp, Category.assoc]
  have hβ := β.naturality (W.map (d₁' M) ≫ d₂'.app (T₁.obj M))
  dsimp at hβ
  rw [Functor.map_comp, Functor.map_comp] at hβ
  simp only [Category.assoc] at hβ
  rw [reassoc_of% hβ]

/-- A map that carries one exchange to a second, continued by one that carries that to a third. -/
theorem carries_trans {D : Type*} [Category* D] {S : D ⥤ D} {a b c a' b' c' : D}
    {X : a' ⟶ S.obj a} {Y : b' ⟶ S.obj b} {Z : c' ⟶ S.obj c} {f : a ⟶ b} {f' : a' ⟶ b'}
    {g : b ⟶ c} {g' : b' ⟶ c'} {h : a ⟶ c} {h' : a' ⟶ c'} (h₁ : X ≫ S.map f = f' ≫ Y)
    (h₂ : Y ≫ S.map g = g' ≫ Z) (e : h = f ≫ g) (e' : h' = f' ≫ g') :
    X ≫ S.map h = h' ≫ Z := by
  subst e e'
  rw [S.map_comp, reassoc_of% h₁, h₂, Category.assoc]

section Termwise

variable {E Z : Type*} [Category* E] [Preadditive E] [Category* Z] [Preadditive Z]
  {F : E ⥤ Z} [F.Additive] {T : E ⥤ E} [T.Additive] {T₁ : Z ⥤ Z} [T₁.Additive]

/-- A map of composites of functors, term by term. -/
def termwiseMap (t : T ⋙ F ⟶ F ⋙ T₁) :
    T.mapHomologicalComplex (up ℤ) ⋙ F.mapHomologicalComplex (up ℤ) ⟶
      F.mapHomologicalComplex (up ℤ) ⋙ T₁.mapHomologicalComplex (up ℤ) :=
  NatTrans.mapHomologicalComplex t (up ℤ)

end Termwise

section Flip

variable {A B A₂ C : Type*} [Category* A] [Category* B] [Category* A₂] [Category* C]
  {R : A ⥤ A} {H : B ⥤ B} {H₂ : C ⥤ C} {F₁ : A ⥤ B} {E : B ⥤ A₂ ⥤ C} {P : A₂} {F₂ : C ⥤ B}
  {G : A ⥤ B}

/-- A comparison with three steps at an object, typed by the values of the bifunctor. -/
def flipApp (e : F₁ ⋙ E.flip.obj P ⋙ F₂ ≅ G) (N : A) :
    F₂.obj ((E.obj (F₁.obj N)).obj P) ⟶ G.obj N :=
  e.hom.app N

/-- Twists of two steps at an object, typed by the values of the bifunctor. -/
def flipTwist (tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ H) (twV : H ⋙ E.flip.obj P ⟶ E.flip.obj P ⋙ H₂) (N : A) :
    (E.obj (F₁.obj (R.obj N))).obj P ⟶ H₂.obj ((E.obj (F₁.obj N)).obj P) :=
  (E.flip.obj P).map (tw₁.app N) ≫ twV.app (F₁.obj N)

/-- A square of twists of three steps at an object, stated with the typed comparisons. -/
def FlipSquare (tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ H) (twV : H ⋙ E.flip.obj P ⟶ E.flip.obj P ⋙ H₂)
    (tw₂ : H₂ ⋙ F₂ ⟶ F₂ ⋙ H) (e : F₁ ⋙ E.flip.obj P ⋙ F₂ ≅ G) (t : R ⋙ G ≅ G ⋙ H) (N : A) :
    Prop :=
  flipApp e (R.obj N) ≫ t.hom.app N =
    (F₂.map (flipTwist tw₁ twV N) ≫ tw₂.app ((E.obj (F₁.obj N)).obj P)) ≫ H.map (flipApp e N)

/-- A square stated with the typed comparisons is one of three steps. -/
theorem FlipSquare.steps {tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ H}
    {twV : H ⋙ E.flip.obj P ⟶ E.flip.obj P ⋙ H₂} {tw₂ : H₂ ⋙ F₂ ⟶ F₂ ⋙ H}
    {e : F₁ ⋙ E.flip.obj P ⋙ F₂ ≅ G} {t : R ⋙ G ≅ G ⋙ H} {N : A}
    (h : FlipSquare tw₁ twV tw₂ e t N) :
    (F₂.map ((E.flip.obj P).map (tw₁.app N) ≫ twV.app (F₁.obj N)) ≫
        tw₂.app ((E.flip.obj P).obj (F₁.obj N))) ≫ H.map (e.hom.app N) =
      e.hom.app (R.obj N) ≫ t.hom.app N :=
  h.symm

end Flip

section Square

variable {A W₁ A₂ V B : Type*} [Category* A] [Category* W₁] [Category* A₂] [Category* V]
  [Category* B] {TA : A ⥤ A} {TW : W₁ ⥤ W₁} {TV : V ⥤ V} {TB : B ⥤ B} {q : A ⥤ W₁}
  {E : W₁ ⥤ A₂ ⥤ V} {a : A₂} {Δ : V ⥤ B} {G : A ⥤ B}

/-- A map out of three steps, the middle one a bifunctor at an object, carries the exchanges of the
steps to an exchange of its codomain. -/
def ThreeStepsSquare (d₁ : TA ⋙ q ⟶ q ⋙ TW)
    (d₂ : TW ⋙ E ⟶ E ⋙ (Functor.whiskeringRight A₂ V V).obj TV) (d₃ : TV ⋙ Δ ⟶ Δ ⋙ TB)
    (η : q ⋙ E.flip.obj a ⋙ Δ ⟶ G) (t : TA ⋙ G ⟶ G ⋙ TB) (M : A) : Prop :=
  (Δ.map ((E.flip.obj a).map (d₁.app M) ≫ (d₂.app (q.obj M)).app a) ≫
      d₃.app ((E.flip.obj a).obj (q.obj M))) ≫ TB.map (η.app M) =
    η.app (TA.obj M) ≫ t.app M

/-- A bifunctor exchange at an object is compared with one term by term. -/
def MiddleSquare (d₂ : TW ⋙ E ⟶ E ⋙ (Functor.whiskeringRight A₂ V V).obj TV) {W : W₁ ⥤ V}
    (γ : E.flip.obj a ≅ W) (d' : TW ⋙ W ⟶ W ⋙ TV) : Prop :=
  ∀ u, (d₂.app u).app a ≫ TV.map (γ.hom.app u) = γ.hom.app (TW.obj u) ≫ d'.app u

end Square

universe v u v' u'

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]
  {C : Type*} [Category* C] [Abelian C]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {R : A ⥤ A} [R.Additive] {H : B ⥤ B} [H.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H] {H₂ : C ⥤ C} [H₂.Additive]

/-- In degree zero an augmentation carries a change of the variable to one of its target. -/
def KeepsInDegreeZero {A B : Type*} [Category* A] [Category* B] [Limits.HasZeroMorphisms B]
    [Limits.HasZeroObject B] {R : A ⥤ A} {H : B ⥤ B} [H.PreservesZeroMorphisms]
    {Φ : A ⥤ CochainComplex B ℤ} {F : A ⥤ B}
    (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0)
    (σ : R ⋙ Φ ≅ Φ ⋙ H.mapHomologicalComplex (up ℤ)) (tw : R ⋙ F ⟶ F ⋙ H) : Prop :=
  ∀ M, (σ.hom.app M).f 0 ≫
      H.map ((τ.app M).f 0 ≫ (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj M)).hom) =
    ((τ.app (R.obj M)).f 0 ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 (F.obj (R.obj M))).hom) ≫ tw.app M

/-- **A totalised augmentation carries the totalised change of the variable.** -/
theorem totalAugmentation_transport_app {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {F : A ⥤ B}
    [F.Additive] (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0)
    (σ : R ⋙ Φ ≅ Φ ⋙ H.mapHomologicalComplex (up ℤ)) (tw : R ⋙ F ⟶ F ⋙ H)
    (hσ : KeepsInDegreeZero τ σ tw)
    (N : CochainComplex A ℤ) :
    (((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso σ (up ℤ)) _ ≪≫ totalisationMapIso H Φ).hom.app N) ≫
        (H.mapHomologicalComplex (up ℤ)).map ((totalAugmentation τ).app N) =
      (totalAugmentation τ).app ((R.mapHomologicalComplex (up ℤ)).obj N) ≫
        (termwiseMap tw).app N :=
  HomologicalComplex.hom_ext _ _ fun n => totalAugmentation_transport τ R H σ tw hσ N n

variable {Φ₁ : A ⥤ CochainComplex B ℤ} [Φ₁.Additive] {F₁ : A ⥤ B} [F₁.Additive]
  (τ₁ : Φ₁ ⟶ F₁ ⋙ HomologicalComplex.single B (up ℤ) 0) {V : B ⥤ C} [V.Additive]
  {M₂ : CochainComplex B ℤ ⥤ CochainComplex C ℤ} (γ : M₂ ≅ V.mapHomologicalComplex (up ℤ))
  {Φ₂ : C ⥤ CochainComplex B ℤ} [Φ₂.Additive] {F₂ : C ⥤ B} [F₂.Additive]
  (τ₂ : Φ₂ ⟶ F₂ ⋙ HomologicalComplex.single B (up ℤ) 0) {G : A ⥤ B} [G.Additive]
  (e : F₁ ⋙ V ⋙ F₂ ≅ G)

/-- Two totalised augmentations around a step that is a functor applied term by term. -/
def augmentThreeSteps :
    totalisation Φ₁ ⋙ M₂ ⋙ totalisation Φ₂ ⟶ G.mapHomologicalComplex (up ℤ) :=
  (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight γ _)).hom ≫ augmentTwice τ₁ V τ₂ ≫
    (Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) (up ℤ)) ≪≫
      Functor.mapHomologicalComplexCompIso e (up ℤ)).hom

/-- The map, step by step. -/
theorem augmentThreeSteps_app (M : CochainComplex A ℤ) :
    (augmentThreeSteps τ₁ γ τ₂ e).app M =
      ((totalisation Φ₂).map (γ.hom.app ((totalisation Φ₁).obj M)) ≫
        (totalisation Φ₂).map
            ((V.mapHomologicalComplex (up ℤ)).map ((totalAugmentation τ₁).app M)) ≫
          (totalAugmentation τ₂).app
            ((V.mapHomologicalComplex (up ℤ)).obj ((F₁.mapHomologicalComplex (up ℤ)).obj M))) ≫
        (Functor.isoWhiskerLeft _ (Functor.mapHomologicalComplexCompIso (Iso.refl _) (up ℤ)) ≪≫
          Functor.mapHomologicalComplexCompIso e (up ℤ)).hom.app M := by
  exact (Category.assoc _ _ _).symm

/-- **The map carries changes of the variables of the three steps to that of the composite.** -/
theorem augmentThreeSteps_twist
    (σ₁ : R ⋙ Φ₁ ≅ Φ₁ ⋙ H.mapHomologicalComplex (up ℤ)) (tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ H)
    (hσ₁ : KeepsInDegreeZero τ₁ σ₁ tw₁)
    (σ₂ : H₂ ⋙ Φ₂ ≅ Φ₂ ⋙ H.mapHomologicalComplex (up ℤ)) (tw₂ : H₂ ⋙ F₂ ⟶ F₂ ⋙ H)
    (hσ₂ : KeepsInDegreeZero τ₂ σ₂ tw₂)
    (d : ∀ u, M₂.obj ((H.mapHomologicalComplex (up ℤ)).obj u) ⟶
      (H₂.mapHomologicalComplex (up ℤ)).obj (M₂.obj u)) (twV : H ⋙ V ⟶ V ⋙ H₂)
    (hd : ∀ u, d u ≫ (H₂.mapHomologicalComplex (up ℤ)).map (γ.hom.app u) =
      γ.hom.app ((H.mapHomologicalComplex (up ℤ)).obj u) ≫ (termwiseMap twV).app u)
    (t : R ⋙ G ≅ G ⋙ H)
    (he : ∀ N, (F₂.map (V.map (tw₁.app N) ≫ twV.app (F₁.obj N)) ≫ tw₂.app (V.obj (F₁.obj N))) ≫
        H.map (e.hom.app N) = e.hom.app (R.obj N) ≫ t.hom.app N)
    (M : CochainComplex A ℤ) :
    ((totalisation Φ₂).map (M₂.map (((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
            (Functor.mapHomologicalComplexCompIso σ₁ (up ℤ)) _ ≪≫
              totalisationMapIso H Φ₁).hom.app M) ≫ d ((totalisation Φ₁).obj M)) ≫
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
            (Functor.mapHomologicalComplexCompIso σ₂ (up ℤ)) _ ≪≫
              totalisationMapIso H Φ₂).hom.app (M₂.obj ((totalisation Φ₁).obj M))) ≫
        (H.mapHomologicalComplex (up ℤ)).map ((augmentThreeSteps τ₁ γ τ₂ e).app M) =
      (augmentThreeSteps τ₁ γ τ₂ e).app ((R.mapHomologicalComplex (up ℤ)).obj M) ≫
        (squareMap t).app M := by
  refine carries_trans (S := H.mapHomologicalComplex (up ℤ))
    (a' := (totalisation Φ₁ ⋙ M₂ ⋙ totalisation Φ₂).obj ((R.mapHomologicalComplex (up ℤ)).obj M))
    (carries_threeSteps (S := R.mapHomologicalComplex (up ℤ)) (S₁ := H.mapHomologicalComplex (up ℤ))
      (S₂ := H₂.mapHomologicalComplex (up ℤ)) (S₃ := H.mapHomologicalComplex (up ℤ))
      (totalAugmentation τ₁) γ.hom (totalAugmentation τ₂) _
      (termwiseMap tw₁).app d (termwiseMap twV) _ (termwiseMap tw₂).app M
      (totalAugmentation_transport_app τ₁ σ₁ tw₁ hσ₁ M) hd
      (totalAugmentation_transport_app τ₂ σ₂ tw₂ hσ₂))
    ?_ (augmentThreeSteps_app τ₁ γ τ₂ e M) (augmentThreeSteps_app τ₁ γ τ₂ e _)
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have h := he (M.X n)
  simp [termwiseMap, squareMap] at h ⊢
  erw [CategoryTheory.Functor.map_id, id_comp, id_comp]
  exact h

/-- **The map gives a square of three steps when the middle step is a bifunctor at an object**,
also in degree zero, where the square of the steps is stated with typed comparisons. -/
theorem threeStepsSquare_augment {A₂ : Type*} [Category* A₂] {a : A₂}
    {E : CochainComplex B ℤ ⥤ A₂ ⥤ CochainComplex C ℤ} {A₀ : Type*} [Category* A₀]
    {E₀ : B ⥤ A₀ ⥤ C} {P : A₀} [(E₀.flip.obj P).Additive]
    (e₀ : F₁ ⋙ E₀.flip.obj P ⋙ F₂ ≅ G)
    (γ₀ : E.flip.obj a ≅ (E₀.flip.obj P).mapHomologicalComplex (up ℤ))
    (σ₁ : R ⋙ Φ₁ ≅ Φ₁ ⋙ H.mapHomologicalComplex (up ℤ)) (tw₁ : R ⋙ F₁ ⟶ F₁ ⋙ H)
    (hσ₁ : KeepsInDegreeZero τ₁ σ₁ tw₁)
    (σ₂ : H₂ ⋙ Φ₂ ≅ Φ₂ ⋙ H.mapHomologicalComplex (up ℤ)) (tw₂ : H₂ ⋙ F₂ ⟶ F₂ ⋙ H)
    (hσ₂ : KeepsInDegreeZero τ₂ σ₂ tw₂)
    (d : H.mapHomologicalComplex (up ℤ) ⋙ E ⟶
      E ⋙ (Functor.whiskeringRight A₂ _ _).obj (H₂.mapHomologicalComplex (up ℤ)))
    (twV : H ⋙ E₀.flip.obj P ⟶ E₀.flip.obj P ⋙ H₂)
    (hd : MiddleSquare d γ₀ (termwiseMap twV)) (t : R ⋙ G ≅ G ⋙ H)
    (he : ∀ N, FlipSquare tw₁ twV tw₂ e₀ t N) (M : CochainComplex A ℤ) :
    ThreeStepsSquare
      (Iso.hom (X := R.mapHomologicalComplex (up ℤ) ⋙ totalisation Φ₁)
        (Y := totalisation Φ₁ ⋙ H.mapHomologicalComplex (up ℤ))
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso σ₁ (up ℤ)) _ ≪≫ totalisationMapIso H Φ₁)) d
      (Iso.hom (X := H₂.mapHomologicalComplex (up ℤ) ⋙ totalisation Φ₂)
        (Y := totalisation Φ₂ ⋙ H.mapHomologicalComplex (up ℤ))
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (Functor.mapHomologicalComplexCompIso σ₂ (up ℤ)) _ ≪≫ totalisationMapIso H Φ₂))
      (augmentThreeSteps τ₁ γ₀ τ₂ e₀) (squareMap t) M :=
  augmentThreeSteps_twist τ₁ γ₀ τ₂ e₀ σ₁ tw₁ hσ₁ σ₂ tw₂ hσ₂ _ twV hd t
    (fun N => (he N).steps) M

end KernelCalculus.FloerLinks

end
