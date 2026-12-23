import Canon.Lemmas.Algebra.Homology.TopRowSections
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne

section Natural

variable {A A₁ A₂ A₃ D : Type*} [Category* A] [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* D]

/-- A natural endomorphism inserted into a composite. -/
def insertTransformation {F₁ : A ⥤ A₁} {F₂ : A₁ ⥤ A₂} {F₃ : A₂ ⥤ A₃} {Φ : A₃ ⥤ A₃} {R : A₃ ⥤ D}
    {T : A ⥤ D} (t : ∀ N, N ⟶ Φ.obj N)
    (ht : ∀ {N N' : A₃} (φ : N ⟶ N'), φ ≫ t N' = t N ≫ Φ.map φ)
    (e : F₁ ⋙ F₂ ⋙ F₃ ⋙ Φ ⋙ R ⟶ T) : F₁ ⋙ F₂ ⋙ F₃ ⋙ R ⟶ T where
  app M := R.map (t (F₃.obj (F₂.obj (F₁.obj M)))) ≫ e.app M
  naturality M N φ := by
    have h := e.naturality φ
    dsimp only [Functor.comp_map, Functor.comp_obj] at h ⊢
    rw [← Category.assoc, ← R.map_comp, ht, R.map_comp, Category.assoc, h, Category.assoc]

end Natural

section Total

variable {A A' D : Type*} [Category* A] [Category* A'] [Category* D] [HasZeroMorphisms A]
  [Preadditive D] {J : A ⥤ A'} {Φ : A' ⥤ CochainComplex D ℤ} {R : A ⥤ D}
  [R.PreservesZeroMorphisms] [(J ⋙ Φ).PreservesZeroMorphisms]
  [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- A map into the degree zero of columns without degree one gives a map to the total complex. -/
def columnInclusion (t : R ⟶ J ⋙ Φ ⋙ HomologicalComplex.eval _ _ 0)
    (hz : ∀ M, IsZero ((Φ.obj (J.obj M)).X 1)) :
    R.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℤ) where
  app K :=
    { f := fun i => t.app (K.X i) ≫ HomologicalComplex₂.ιTotal
        (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (ComplexShape.up ℤ) i 0 i
        (add_zero i)
      comm' := fun i j h => by
        let B : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
          ((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
        have hz' : B.d₂ (ComplexShape.up ℤ) i 0 j = 0 := by
          rw [B.d₂_eq' _ _ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl),
            (hz (K.X i)).eq_of_tgt ((B.X i).d 0 1) 0]
          exact (congrArg (_ • ·) zero_comp).trans (smul_zero _)
        have h₁ : B.ιTotal (ComplexShape.up ℤ) i 0 i (add_zero i) ≫
            (B.total (ComplexShape.up ℤ)).d i j = (B.d i j).f 0 ≫
              B.ιTotal (ComplexShape.up ℤ) j 0 j (add_zero j) := by
          rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
            HomologicalComplex₂.ι_D₂, hz', add_zero,
            B.d₁_eq _ (show (ComplexShape.up ℤ).Rel i j from h) _ _ (add_zero j)]
          exact one_smul ℤ _
        change (t.app (K.X i) ≫ B.ιTotal _ i 0 i _) ≫ (B.total (ComplexShape.up ℤ)).d i j =
          R.map (K.d i j) ≫ t.app (K.X j) ≫ B.ιTotal _ j 0 j _
        rw [Category.assoc, h₁, ← Category.assoc, ← Category.assoc, t.naturality]
        rfl }
  naturality K L φ := HomologicalComplex.hom_ext _ _ fun i => by
    change R.map (φ.f i) ≫ t.app (L.X i) ≫ _ = (t.app (K.X i) ≫ _) ≫ _
    rw [← Category.assoc, t.naturality, Category.assoc, Category.assoc]
    exact congrArg (t.app (K.X i) ≫ ·) (HomologicalComplex₂.ιTotal_map
      (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
      (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) (ComplexShape.up ℤ) i 0 i
      (add_zero i)).symm

end Total

section Columns

variable {A A₁ A₂ B D : Type*} [Category* A] [Category* A₁] [Category* A₂] [Category* B] [Category* D]
  [HasZeroMorphisms A] [HasZeroMorphisms A₂] [HasZeroMorphisms B] [HasZeroMorphisms D]
  {F₁ : A ⥤ A₁} {F₂ : A₁ ⥤ A₂} {G : A₂ ⥤ D} {R : A ⥤ B} {Q : B ⥤ D} {ι : Type*}
  {c : ComplexShape ι} {hF : (F₁ ⋙ F₂).PreservesZeroMorphisms} {hG : G.PreservesZeroMorphisms}
  {hR : R.PreservesZeroMorphisms} {hQ : Q.PreservesZeroMorphisms}

/-- A natural map in each degree followed by the image of a natural map of complexes. -/
def columnSquare (α : F₁ ⋙ F₂ ⋙ G ⟶ R ⋙ Q) {T : HomologicalComplex A c ⥤ HomologicalComplex B c}
    (β : R.mapHomologicalComplex c ⟶ T) :
    (F₁ ⋙ F₂).mapHomologicalComplex c ⋙ G.mapHomologicalComplex c ⟶
      T ⋙ Q.mapHomologicalComplex c where
  app K :=
    { f := fun i => α.app (K.X i) ≫ Q.map ((β.app K).f i)
      comm' := fun i j h => by
        change (α.app (K.X i) ≫ Q.map ((β.app K).f i)) ≫ Q.map ((T.obj K).d i j) =
          G.map (F₂.map (F₁.map (K.d i j))) ≫ α.app (K.X j) ≫ Q.map ((β.app K).f j)
        rw [Category.assoc, ← Q.map_comp, (β.app K).comm i j, Q.map_comp, ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ _) (α.naturality (K.d i j)).symm }
  naturality K L φ := HomologicalComplex.hom_ext _ _ fun i => by
    change G.map (F₂.map (F₁.map (φ.f i))) ≫ α.app (L.X i) ≫ Q.map ((β.app L).f i) =
      (α.app (K.X i) ≫ Q.map ((β.app K).f i)) ≫ Q.map ((T.map φ).f i)
    have h := congr(($(β.naturality φ)).f i)
    rw [Category.assoc, ← Q.map_comp]
    refine Eq.trans ?_ (congrArg (fun z => α.app (K.X i) ≫ Q.map z) h)
    change _ = α.app (K.X i) ≫ Q.map (R.map (φ.f i) ≫ (β.app L).f i)
    rw [Q.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (α.naturality (φ.f i))

/-- A natural map of terms as a map of complexes. -/
def squareComplex {F₂ : A ⥤ A₂} {G : A₂ ⥤ D} {R₁ : A ⥤ A₁} {R₂ : A₁ ⥤ B} {Q : B ⥤ D}
    {h₂ : F₂.PreservesZeroMorphisms} {hG : G.PreservesZeroMorphisms}
    {hR : (R₁ ⋙ R₂).PreservesZeroMorphisms} {hQ : Q.PreservesZeroMorphisms}
    (α : F₂ ⋙ G ⟶ R₁ ⋙ R₂ ⋙ Q) (K : HomologicalComplex A c) :
    (G.mapHomologicalComplex c).obj ((F₂.mapHomologicalComplex c).obj K) ⟶
      (Q.mapHomologicalComplex c).obj (((R₁ ⋙ R₂).mapHomologicalComplex c).obj K) where
  f i := α.app (K.X i)
  comm' i j _ := (α.naturality (K.d i j)).symm

end Columns

section Unit

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] {I : A ⥤ B} {F : B ⥤ A}
  (η : 𝟭 A ⟶ I ⋙ F) {R : A ⥤ D}

/-- A natural map out of `F ⋙ R`, read through the unit of an adjunction. -/
def throughUnit {T : B ⥤ D} (t : F ⋙ R ⟶ T) : R ⟶ I ⋙ T where
  app M := R.map (η.app M) ≫ t.app (I.obj M)
  naturality M N f := by
    change R.map f ≫ R.map (η.app N) ≫ t.app (I.obj N) =
      (R.map (η.app M) ≫ t.app (I.obj M)) ≫ T.map (I.map f)
    have h : f ≫ η.app N = η.app M ≫ F.map (I.map f) := η.naturality f
    rw [← Category.assoc, ← R.map_comp, h, R.map_comp, Category.assoc, Category.assoc]
    exact congrArg (R.map (η.app M) ≫ ·) (t.naturality (I.map f))

variable [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms D]
  [I.PreservesZeroMorphisms] [R.PreservesZeroMorphisms] [(F ⋙ R).PreservesZeroMorphisms]
  {ι : Type*} {c : ComplexShape ι}

/-- A natural map of complexes out of `F ⋙ R`, read through the unit of an adjunction. -/
def throughUnitComplex {T : HomologicalComplex B c ⥤ HomologicalComplex D c}
    (t : (F ⋙ R).mapHomologicalComplex c ⟶ T) :
    R.mapHomologicalComplex c ⟶ I.mapHomologicalComplex c ⋙ T where
  app M :=
    { f := fun a => R.map (η.app (M.X a)) ≫ (t.app ((I.mapHomologicalComplex c).obj M)).f a
      comm' := fun a b h => by
        have e := (t.app ((I.mapHomologicalComplex c).obj M)).comm a b
        have h : M.d a b ≫ η.app (M.X b) = η.app (M.X a) ≫ F.map (I.map (M.d a b)) :=
          η.naturality (M.d a b)
        change (R.map (η.app (M.X a)) ≫ _) ≫ _ = R.map (M.d a b) ≫ R.map (η.app (M.X b)) ≫ _
        rw [Category.assoc, ← Category.assoc (R.map (M.d a b)), ← R.map_comp, h, R.map_comp,
          Category.assoc]
        exact congrArg (R.map (η.app (M.X a)) ≫ ·) e }
  naturality M N f := HomologicalComplex.hom_ext _ _ fun a => by
    have e := congr(($(t.naturality ((I.mapHomologicalComplex c).map f))).f a)
    have h : f.f a ≫ η.app (N.X a) = η.app (M.X a) ≫ F.map (I.map (f.f a)) :=
      η.naturality (f.f a)
    change R.map (f.f a) ≫ R.map (η.app (N.X a)) ≫ _ = (R.map (η.app (M.X a)) ≫ _) ≫ _
    rw [← Category.assoc, ← R.map_comp, h, R.map_comp, Category.assoc, Category.assoc]
    exact congrArg (R.map (η.app (M.X a)) ≫ ·) e

end Unit

section UnitColumn

variable {A B B' D : Type*} [Category* A] [Category* B] [Category* B'] [Category* D]
  [HasZeroMorphisms A] [HasZeroMorphisms B] [Preadditive D] {I : A ⥤ B} {F : B ⥤ A}
  (η : 𝟭 A ⟶ I ⋙ F) {R : A ⥤ D} {J : B ⥤ B'} {Φ : B' ⥤ CochainComplex D ℤ}
  [I.PreservesZeroMorphisms] [R.PreservesZeroMorphisms] [(F ⋙ R).PreservesZeroMorphisms]
  [(J ⋙ Φ).PreservesZeroMorphisms]
  [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- A map through the unit of an adjunction into a total complex with degrees at most zero becomes
a quasi-isomorphism if each column resolves its source. -/
theorem quasiIso_map_throughUnitComplex (G : D ⥤ Ab.{w}) [G.Additive]
    (t : F ⋙ R ⟶ J ⋙ Φ ⋙ HomologicalComplex.eval _ _ 0)
    (hz : ∀ M, IsZero ((Φ.obj (J.obj M)).X 1)) (M : CochainComplex A ℤ) (a₀ : ℤ) (ha₀ : a₀ ≤ 0)
    (hK : ∀ (M : A) (q : ℤ), (q < a₀ ∨ 0 < q) → IsZero ((Φ.obj (J.obj (I.obj M))).X q))
    (hq : ∀ (M : A) (χ : (HomologicalComplex.single Ab.{w} (ComplexShape.up ℤ) 0).obj
        (G.obj (R.obj M)) ⟶
          (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Φ.obj (J.obj (I.obj M)))),
      χ.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
        G.map ((throughUnit η t).app M) → QuasiIso χ) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((throughUnitComplex η (columnInclusion t hz)).app M)) := by
  refine HomologicalComplex₂.quasiIso_of_topRow G
    (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) a₀ (fun p => hK (M.X p)) _ ha₀
    (fun p => G.map ((throughUnit η t).app (M.X p))) (fun p => ?_) (fun p => ?_)
    fun p => hq (M.X p)
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map
      ((throughUnit η t).naturality (M.d p (p + 1))).symm).trans (G.map_comp _ _))
  · exact (congrArg G.map (Category.assoc _ _ _).symm).trans (G.map_comp _ _)

variable {T : B ⥤ D} {hT : T.PreservesZeroMorphisms}

omit [R.PreservesZeroMorphisms] [(F ⋙ R).PreservesZeroMorphisms] in
/-- A map into a total complex with degrees at most zero, through the sections of a map into the
degree zero of its columns, is a quasi-isomorphism if each column resolves its source. -/
theorem quasiIso_of_columnInclusion {G : D ⥤ Ab.{w}} [G.Additive] {E : B ⥤ Ab.{w}}
    {hE : E.PreservesZeroMorphisms} (t : T ⟶ J ⋙ Φ ⋙ HomologicalComplex.eval _ _ 0)
    (hz : ∀ M, IsZero ((Φ.obj (J.obj M)).X 1)) (s : ∀ N, E.obj N ⟶ G.obj (T.obj N))
    (hs : ∀ {N N' : B} (f : N ⟶ N'), E.map f ≫ s N' ≫ G.map (t.app N') =
      (s N ≫ G.map (t.app N)) ≫ G.map ((Φ.map (J.map f)).f 0))
    (M : CochainComplex A ℤ) (a₀ : ℤ) (ha₀ : a₀ ≤ 0)
    (hK : ∀ (M : A) (q : ℤ), (q < a₀ ∨ 0 < q) → IsZero ((Φ.obj (J.obj (I.obj M))).X q))
    (φ : (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          HomologicalComplex₂.totalFunctor _ _ _ (ComplexShape.up ℤ)).obj
            ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (hφ : ∀ a, φ.f a = s (I.obj (M.X a)) ≫ G.map (((columnInclusion t hz).app
      ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).f a))
    (hq : ∀ (M : A) (χ : (HomologicalComplex.single Ab.{w} (ComplexShape.up ℤ) 0).obj
        (E.obj (I.obj M)) ⟶
          (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Φ.obj (J.obj (I.obj M)))),
      χ.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
        s (I.obj M) ≫ G.map (t.app (I.obj M)) → QuasiIso χ) :
    QuasiIso φ := by
  refine HomologicalComplex₂.quasiIso_of_topRow G
    (((J ⋙ Φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((I.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) a₀ (fun p => hK (M.X p)) φ ha₀
    (fun p => s (I.obj (M.X p)) ≫ G.map (t.app (I.obj (M.X p))))
    (fun p => (hs (I.map (M.d p (p + 1)))).symm) (fun p => ?_) fun p => hq (M.X p)
  exact (hφ p).trans ((congrArg (_ ≫ ·) (G.map_comp _ _)).trans (Category.assoc _ _ _).symm)

end UnitColumn

section UnitSquare

variable {A B A₁ A₂ D E : Type*} [Category* A] [Category* B] [Category* A₁] [Category* A₂]
  [Category* D] [Category* E] [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms A₂]
  [HasZeroMorphisms D] [HasZeroMorphisms E] {I : A ⥤ B} {F : B ⥤ A} (η : 𝟭 A ⟶ I ⋙ F)
  {T₀ : A ⥤ A₂} {G : A₂ ⥤ E} {R₁ : A ⥤ A₁} {R₂ : A₁ ⥤ D} {Q : D ⥤ E}
  [I.PreservesZeroMorphisms] [F.PreservesZeroMorphisms]
  [T₀.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [(R₁ ⋙ R₂).PreservesZeroMorphisms]
  [Q.PreservesZeroMorphisms] {h₁ : (F ⋙ T₀).PreservesZeroMorphisms}
  [(F ⋙ R₁ ⋙ R₂).PreservesZeroMorphisms] {ι : Type*} {c : ComplexShape ι}

/-- A square of complexes at an induced complex, after the unit. -/
theorem map_unit_comp_columnSquare (α : T₀ ⋙ G ⟶ R₁ ⋙ R₂ ⋙ Q)
    (α' : F ⋙ T₀ ⋙ G ⟶ (F ⋙ R₁ ⋙ R₂) ⋙ Q) (hα : ∀ N, α'.app N = α.app (F.obj N))
    {T : HomologicalComplex B c ⥤ HomologicalComplex D c}
    (β : (F ⋙ R₁ ⋙ R₂).mapHomologicalComplex c ⟶ T) (K : HomologicalComplex A c)
    (u : K ⟶ (F.mapHomologicalComplex c).obj ((I.mapHomologicalComplex c).obj K))
    (hu : ∀ i, u.f i = η.app (K.X i)) :
    (G.mapHomologicalComplex c).map ((T₀.mapHomologicalComplex c).map u) ≫
        (columnSquare (hF := h₁) (hG := inferInstance) (hR := inferInstance) (hQ := inferInstance)
          α' β).app ((I.mapHomologicalComplex c).obj K) =
      squareComplex α K ≫ (Q.mapHomologicalComplex c).map ((throughUnitComplex η β).app K) :=
  HomologicalComplex.hom_ext _ _ fun i => by
    let J := (I.mapHomologicalComplex c).obj K
    change G.map (T₀.map (u.f i)) ≫ α'.app (I.obj (K.X i)) ≫ Q.map ((β.app J).f i) =
      α.app (K.X i) ≫ Q.map (R₂.map (R₁.map (η.app (K.X i))) ≫ (β.app J).f i)
    rw [hα, hu, Q.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (α.naturality (η.app (K.X i)))

end UnitSquare

section FullSubcategory

variable {C A : Type*} [Category* C] [Category* A] [HasZeroMorphisms A] (P : ObjectProperty A)
  {ι : Type*} {c : ComplexShape ι}

/-- A functor to complexes with terms in a full subcategory, as a functor to complexes of it. -/
def liftTerms (T : C ⥤ HomologicalComplex A c) (h : ∀ K m, P ((T.obj K).X m)) :
    C ⥤ HomologicalComplex P.FullSubcategory c where
  obj K :=
    { X := fun m => ⟨_, h K m⟩
      d := fun i j => ObjectProperty.homMk ((T.obj K).d i j)
      shape := fun i j h => InducedCategory.hom_ext ((T.obj K).shape i j h)
      d_comp_d' := fun i j l _ _ => InducedCategory.hom_ext ((T.obj K).d_comp_d i j l) }
  map φ :=
    { f := fun m => ObjectProperty.homMk ((T.map φ).f m)
      comm' := fun i j _ => InducedCategory.hom_ext ((T.map φ).comm i j) }
  map_id K := HomologicalComplex.hom_ext _ _ fun m => InducedCategory.hom_ext
    congr($(T.map_id K).f m)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun m => InducedCategory.hom_ext
    congr($(T.map_comp φ ψ).f m)

end FullSubcategory

section Square

variable {A A₁ A₂ M S B : Type*} [Category* A] [Category* A₁] [Category* A₂] [Category* M]
  [Category* S] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms A₁] [HasZeroMorphisms A₂]
  [HasZeroMorphisms M] [HasZeroMorphisms S] [HasZeroMorphisms B] {P : ObjectProperty S}
  {Q : ObjectProperty B} {ι : Type*}
  {c : ComplexShape ι} {F₁ : A ⥤ A₁} {F₂ : A₁ ⥤ A₂} {H : A₂ ⥤ Q.FullSubcategory}
  {h₁ : F₁.PreservesZeroMorphisms} {h₂ : F₂.PreservesZeroMorphisms}
  {h₁₂ : (F₁ ⋙ F₂).PreservesZeroMorphisms} {hH : H.PreservesZeroMorphisms}
  {hι : (H ⋙ Q.ι).PreservesZeroMorphisms} {K : HomologicalComplex A₂ c ⥤ HomologicalComplex A₂ c}
  {T : HomologicalComplex A c ⥤ HomologicalComplex M c}
  {L : HomologicalComplex M c ⥤ HomologicalComplex M c} {R : M ⥤ S} {G : S ⥤ B}
  {hR : R.PreservesZeroMorphisms} {hRG : (R ⋙ G).PreservesZeroMorphisms}
  {hG : ∀ N : P.FullSubcategory, Q ((P.ι ⋙ G).obj N)}
  {hQ : (Q.lift (P.ι ⋙ G) hG).PreservesZeroMorphisms}
  {hT : ∀ N m, P (((T ⋙ L ⋙ R.mapHomologicalComplex c).obj N).X m)}

/-- A natural map of underlying complexes as one of complexes in full subcategories. -/
def liftSquare (η : (F₁ ⋙ F₂).mapHomologicalComplex c ⋙ K ⋙ (H ⋙ Q.ι).mapHomologicalComplex c ⟶
      T ⋙ L ⋙ (R ⋙ G).mapHomologicalComplex c) :
    F₁.mapHomologicalComplex c ⋙ F₂.mapHomologicalComplex c ⋙ K ⋙ H.mapHomologicalComplex c ⟶
      liftTerms P (T ⋙ L ⋙ R.mapHomologicalComplex c) hT ⋙
        (Q.lift (P.ι ⋙ G) hG).mapHomologicalComplex c where
  app N :=
    { f := fun m => ObjectProperty.homMk ((η.app N).f m)
      comm' := fun i j _ => InducedCategory.hom_ext ((η.app N).comm i j) }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun m => InducedCategory.hom_ext
    congr(($(η.naturality φ)).f m)

/-- The terms of a lifted square after a map of complexes. -/
theorem map_comp_liftSquare (η : (F₁ ⋙ F₂).mapHomologicalComplex c ⋙ K ⋙
      (H ⋙ Q.ι).mapHomologicalComplex c ⟶ T ⋙ L ⋙ (R ⋙ G).mapHomologicalComplex c)
    {N : HomologicalComplex A c} {N₁ : HomologicalComplex A₁ c}
    (u : N₁ ⟶ (F₁.mapHomologicalComplex c).obj N) {N' : HomologicalComplex M c}
    (e : ((H ⋙ Q.ι).mapHomologicalComplex c).obj (K.obj ((F₂.mapHomologicalComplex c).obj N₁)) ⟶
      ((R ⋙ G).mapHomologicalComplex c).obj N') (b : N' ⟶ L.obj (T.obj N))
    (h : ((H ⋙ Q.ι).mapHomologicalComplex c).map (K.map ((F₂.mapHomologicalComplex c).map u)) ≫
      η.app N = e ≫ ((R ⋙ G).mapHomologicalComplex c).map b) (i : ι) :
    (((F₂.mapHomologicalComplex c ⋙ K ⋙ H.mapHomologicalComplex c).map u ≫
      (liftSquare (h₁ := h₁) (h₂ := h₂) (hH := hH) (hG := hG) (hQ := hQ) (hT := hT) η).app N).f i).hom =
        e.f i ≫ G.map (((R.mapHomologicalComplex c).map b).f i) :=
  congr(($h).f i)

end Square

end SatakeTheory.RankOne
