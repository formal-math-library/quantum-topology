import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InverseImageMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.Slices
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SystemHom

/-!
# The complex `Hom(K, L)` of Weil sheaves and of sheaves on the charts

The category of Weil sheaves on a quotient stack is equivalent to that of the sheaves on the charts.
The complex `Hom(K, L)` of Weil sheaves is the one of the sheaves on the charts.

## Main definitions

* `WebsterWilliamson.Weil.homSystemIso S F R`: the isomorphism, natural in `K` and `L`.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.Weil

section Conjugation

variable {A₀ A B : Type*} [Category* A₀] [Category* A] [Category* B] {E : A₀ ⥤ A} {T : A ⥤ B}
  {U : A₀ ⥤ B} {P : B ⥤ B} {H₀ : A₀ᵒᵖ × A₀ ⥤ A₀} {H : Bᵒᵖ × B ⥤ B} (α : E ⋙ T ≅ U)
  (e : H₀ ⋙ U ≅ U.op.prod U ⋙ H) (β : H ⋙ P ≅ P.op.prod P ⋙ H) {φ : T ⋙ P ≅ T} {θ : U ⋙ P ⟶ U}

/-- Functors of two variables that correspond to each other under `U`, where `U` is the composition
of `E` and `T`. -/
def pairsIso : H₀ ⋙ U ≅ E.op.prod E ⋙ T.op.prod T ⋙ H :=
  e ≪≫ Functor.isoWhiskerRight (NatIso.prod (NatIso.op α) α.symm) H

/-- This isomorphism commutes with the conjugation by `φ`, if `α` and `e` commute with `θ`. -/
theorem pairsIso_conjugation
    (hα : ∀ K, P.map (α.hom.app K) ≫ θ.app K = φ.hom.app (E.obj K) ≫ α.hom.app K)
    (he : ∀ K L, P.map (e.hom.app (op K, L)) ≫ β.hom.app (op (U.obj K), U.obj L) ≫
        H.map (Prod.mkHom (𝟙 _) (θ.app L)) =
      θ.app (H₀.obj (op K, L)) ≫ e.hom.app (op K, L) ≫ H.map (Prod.mkHom (θ.app K).op (𝟙 _))) :
    Functor.whiskerRight (pairsIso α e).hom P ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (E.op.prod E) (conjugation β φ).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft H₀ θ ≫ (pairsIso α e).hom := by
  refine NatTrans.ext (funext fun ⟨⟨K⟩, L⟩ ↦ ?_)
  have h₁ := β.hom.naturality (Prod.mkHom (α.hom.app K).op (α.inv.app L))
  have h₂ : P.map (α.inv.app L) ≫ φ.hom.app (E.obj L) = θ.app L ≫ α.inv.app L :=
    (cancel_mono (α.hom.app L)).1 (by
      rw [Category.assoc, ← hα, ← P.map_comp_assoc]
      simp)
  have h₃ : H.map (Prod.mkHom (θ.app K).op (𝟙 _)) ≫
      H.map (Prod.mkHom (φ.inv.app (E.obj K) ≫ P.map (α.hom.app K)).op (α.inv.app L)) =
        H.map (Prod.mkHom (α.hom.app K).op (α.inv.app L)) := by
    refine (H.map_comp _ _).symm.trans (congrArg H.map (Prod.hom_ext ?_ (Category.id_comp _)))
    refine op_comp.symm.trans (congrArg Quiver.Hom.op ((Category.assoc ..).trans ?_))
    exact (congrArg (φ.inv.app (E.obj K) ≫ ·) (hα K)).trans (φ.inv_hom_id_app_assoc _ _)
  refine (congrArg _ (Category.id_comp _)).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine Eq.trans ?_ (congrArg (θ.app (H₀.obj (op K, L)) ≫ e.hom.app (op K, L) ≫ ·) h₃)
  rw [← reassoc_of% he]
  refine (congrArg (· ≫ _) (P.map_comp _ _)).trans ((Category.assoc ..).trans ?_)
  refine congrArg (P.map (e.hom.app (op K, L)) ≫ ·)
    (((reassoc_of% h₁) _).trans (congrArg (β.hom.app _ ≫ ·) ?_))
  exact (H.map_comp _ _).symm.trans ((congrArg H.map (Prod.hom_ext
    (op_comp.symm.trans (Category.id_comp _).symm) h₂)).trans (H.map_comp _ _))

theorem app_comp_of_whisker {C D : Type*} [Category* C] [Category* D] {E : C ⥤ A} {G : A ⥤ B}
    {φ : G ⋙ P ⟶ G} {G₀ : C ⥤ D} {U : D ⥤ B} {θ : U ⋙ P ⟶ U} {e : G₀ ⋙ U ⟶ E ⋙ G}
    (h : Functor.whiskerRight e P ≫ (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft E φ =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G₀ θ ≫ e) (X : C) :
    P.map (e.app X) ≫ φ.app (E.obj X) = θ.app (G₀.obj X) ≫ e.app X := by
  simpa using congr_app h X

end Conjugation

section Sites

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {T : GrothendieckTopology D} {R : Type}
  [CommRing R] {u : C ⥤ D} {c : C ⥤ C} [u.IsContinuous J T] [c.IsContinuous J J]
  [∀ X, (Over.post (X := X) u).IsEquivalence] [∀ X, (Over.post (X := X) c).IsEquivalence]
  {A : Type*} [Category* A] {E : CochainComplex (Sheaf T (ModuleCat.{0} R)) ℤ ⥤ A}
  {G : A ⥤ CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ}

/-- The isomorphism for the complex `Hom(K, L)` of the sheaves of maps commutes with conjugation. -/
theorem inverseImage_conjugation (α : E ⋙ G ≅ inverseImageComplex J T R u) (θ : u ⟶ c ⋙ u)
    {φ : G ⋙ inverseImageComplex J J R c ≅ G}
    (h : ∀ K, (inverseImageComplex J J R c).map (α.hom.app K) ≫
      (inverseImageComplexMap J T R θ).app K = φ.hom.app (E.obj K) ≫ α.hom.app K) :
    Functor.whiskerRight (pairsIso α (asIso (inverseImageHom J T R u))).hom
          (inverseImageComplex J J R c) ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (E.op.prod E)
          (conjugation (asIso (inverseImageHom J J R c)) φ).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (homFunctor T R)
        (inverseImageComplexMap J T R θ) ≫ (pairsIso α (asIso (inverseImageHom J T R u))).hom :=
  pairsIso_conjugation α (asIso (inverseImageHom J T R u)) (asIso (inverseImageHom J J R c)) h
    fun K L ↦ inverseImageHom_comp_map θ K L

end Sites

open Charts QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The inverse image of the sheaves on the charts, as sheaves on the pairs of a level and a
scheme. -/
abbrev chartPullback : WeilSheaf S F R ⥤ Sheaf (pairTopology S F) (ModuleCat.{0} R) :=
  (levelCharts S F).sheafPushforwardContinuous _ _ (etaleTopology S F)

/-- The sheaf on the pairs of the Weil sheaf of a sheaf on the charts. -/
def toSheafIso : toSystem S F R ⋙ toSheaf S F R ≅ chartPullback S F R :=
  NatIso.ofComponents (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X _} f ↦ (Category.comp_id _).trans
      (((map_chartMap_comp M f.unop.2 (𝟙 X.unop.2) le_rfl f.unop.1.le).trans
        (congrArg (fun g ↦ M.obj.map (chartMap g f.unop.1.le).op)
          (Category.comp_id f.unop.2))).trans (Category.id_comp _).symm)))
    fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

/-- The map from the chart of a scheme to the chart of its conjugate. -/
def levelConj : levelCharts S F ⟶ pairConj S F ⋙ levelCharts S F where
  app X := X.2.chartConj X.1
  naturality _ _ f := by
    rw [Functor.comp_map, levelCharts_map, levelCharts_map]
    exact (chartConj_comp f.2 f.1.le).symm

/-- The Frobenius map of the inverse image of a sheaf on the charts. -/
abbrev chartFrobenius : chartPullback S F R ⋙ pairPullback S F R ⟶ chartPullback S F R :=
  sheafInverseImageMap _ _ R (levelConj S F)

theorem toSheafIso_frobenius (M : WeilSheaf S F R) :
    (pairPullback S F R).map ((toSheafIso S F R).hom.app M) ≫ (chartFrobenius S F R).app M =
      (sheafFrobenius S F R).hom.app ((toSystem S F R).obj M) ≫ (toSheafIso S F R).hom.app M :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
    (Category.id_comp _).trans ((Category.id_comp _).symm.trans (Category.comp_id _).symm)))

section Complexes

variable {S F R} {K L : CochainComplex (WeilSheaf S F R) ℤ}

variable (K) in
/-- The complex of sheaves on the pairs of the complex of Weil sheaves of a complex of sheaves on
the charts. -/
def toSheafComplexObjIso : ((toSheaf S F R).mapHomologicalComplex _).obj
      (((toSystem S F R).mapHomologicalComplex _).obj K) ≅
    (inverseImageComplex (pairTopology S F) (etaleTopology S F) R (levelCharts S F)).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (toSheafIso S F R).app (K.X n))
    fun n m _ ↦ ((toSheafIso S F R).hom.naturality (K.d n m)).symm

theorem toSheafComplexObjIso_naturality (f : K ⟶ L) :
    ((toSheaf S F R).mapHomologicalComplex _).map
        (((toSystem S F R).mapHomologicalComplex _).map f) ≫ (toSheafComplexObjIso L).hom =
      (toSheafComplexObjIso K).hom ≫
        (inverseImageComplex _ (etaleTopology S F) R (levelCharts S F)).map f :=
  HomologicalComplex.hom_ext _ _ fun n ↦ (toSheafIso S F R).hom.naturality (f.f n)

end Complexes

/-- The same, as a functor. -/
def toSheafComplexIso : (toSystem S F R).mapHomologicalComplex (.up ℤ) ⋙
    (toSheaf S F R).mapHomologicalComplex _ ≅
      inverseImageComplex (pairTopology S F) (etaleTopology S F) R (levelCharts S F) :=
  NatIso.ofComponents toSheafComplexObjIso toSheafComplexObjIso_naturality

theorem toSheafComplexIso_frobenius (K : CochainComplex (WeilSheaf S F R) ℤ) :
    ((pairPullback S F R).mapHomologicalComplex _).map ((toSheafComplexIso S F R).hom.app K) ≫
        (inverseImageComplexMap _ _ R (levelConj S F)).app K =
      (complexFrobenius S F R).hom.app (((toSystem S F R).mapHomologicalComplex _).obj K) ≫
        (toSheafComplexIso S F R).hom.app K :=
  HomologicalComplex.hom_ext _ _ fun n ↦ toSheafIso_frobenius S F R (K.X n)

/-- The projective system of a sheaf on the charts is that of a sheaf on the pairs. -/
def levelSystemIso :
    toSystem S F R ⋙ forgetSystem S F R ≅ chartPullback S F R ⋙ sheafSystem ℕ _ _ :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦
      (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
      fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)))
    fun _ ↦ NatTrans.ext (funext fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)))

theorem levelSystemIso_frobenius (M : WeilSheaf S F R) :
    (frobeniusPullback S F R).map ((levelSystemIso S F R).hom.app M) ≫
        (pullbackIso S F R).hom.app ((chartPullback S F R).obj M) ≫
          (sheafSystem ℕ _ _).map ((chartFrobenius S F R).app M) =
      levelFrobenius M ≫ (levelSystemIso S F R).hom.app M :=
  NatTrans.ext (funext fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
    (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _).symm))))

variable {S F R}

section Systems

variable {M M' : WeilSheaf S F R} {N N' : Sheaf (pairTopology S F) (ModuleCat.{0} R)}
  {φ : (pairPullback S F R).obj N ≅ N} {φ' : (pairPullback S F R).obj N' ≅ N'}
  (e : (chartPullback S F R).obj M ≅ N) (e' : (chartPullback S F R).obj M' ≅ N')

/-- The Weil sheaf of a sheaf on the charts is that of a sheaf on the pairs. -/
def ofSheafIso
    (h : (pairPullback S F R).map e.hom ≫ φ.hom = (chartFrobenius S F R).app M ≫ e.hom) :
    (toSystem S F R).obj M ≅ ofSheaf φ :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    ((levelSystemIso S F R).app M ≪≫ (sheafSystem ℕ _ _).mapIso e) (by
      let G := sheafSystem ℕ (lisseEtaleTopology S F) (ModuleCat.{0} R)
      let a := (levelSystemIso S F R).hom.app M
      have h₁ : (frobeniusPullback S F R).map (G.map e.hom) ≫ (pullbackIso S F R).hom.app N =
          (pullbackIso S F R).hom.app _ ≫ G.map ((pairPullback S F R).map e.hom) :=
        (pullbackIso S F R).hom.naturality e.hom
      have h₂ : G.map ((pairPullback S F R).map e.hom) ≫ G.map φ.hom =
          G.map ((chartFrobenius S F R).app M) ≫ G.map e.hom := by
        rw [← G.map_comp, h, G.map_comp]
      change (frobeniusPullback S F R).map (a ≫ G.map e.hom) ≫ (pullbackIso S F R).hom.app N ≫
        G.map φ.hom = levelFrobenius M ≫ a ≫ G.map e.hom
      rw [Functor.map_comp, Category.assoc, reassoc_of% h₁, h₂,
        reassoc_of% levelSystemIso_frobenius S F R M]
      exact Category.assoc _ _ _))

theorem ofSheafIso_naturality {h h'} {f : M ⟶ M'} {g : N ⟶ N'}
    (hg : (pairPullback S F R).map g ≫ φ'.hom = φ.hom ≫ g)
    (hf : (chartPullback S F R).map f ≫ e'.hom = e.hom ≫ g) :
    (toSystem S F R).map f ≫ (ofSheafIso (φ := φ') e' h').hom =
      (ofSheafIso (φ := φ) e h).hom ≫ ofSheafMap g hg := by
  let G := sheafSystem ℕ (lisseEtaleTopology S F) (ModuleCat.{0} R)
  let a := (levelSystemIso S F R).hom
  have h₁ : (forgetSystem S F R).map ((toSystem S F R).map f) ≫ a.app M' =
      a.app M ≫ G.map ((chartPullback S F R).map f) := a.naturality f
  have h₂ : G.map ((chartPullback S F R).map f) ≫ G.map e'.hom = G.map e.hom ≫ G.map g := by
    rw [← G.map_comp, hf, G.map_comp]
  refine system_hom_ext ?_
  change (forgetSystem S F R).map ((toSystem S F R).map f) ≫ a.app M' ≫ G.map e'.hom =
    (a.app M ≫ G.map e.hom) ≫ G.map g
  rw [reassoc_of% h₁, h₂]
  exact (Category.assoc _ _ _).symm

end Systems

section Functors

variable {A A₀ : Type*} [Category* A] [Category* A₀]
  {G : A ⥤ CochainComplex (Sheaf (pairTopology S F) (ModuleCat.{0} R)) ℤ}
  {φ : G ⋙ (pairPullback S F R).mapHomologicalComplex _ ≅ G}
  {G₀ : A₀ ⥤ CochainComplex (WeilSheaf S F R) ℤ} {E : A₀ ⥤ A}
  {e : G₀ ⋙ inverseImageComplex _ (etaleTopology S F) R (levelCharts S F) ≅ E ⋙ G}
  (h : Functor.whiskerRight e.hom ((pairPullback S F R).mapHomologicalComplex _) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft E φ.hom =
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft G₀
      (inverseImageComplexMap _ _ R (levelConj S F)) ≫ e.hom)

/-- The members of the complexes in the following isomorphism. -/
def ofSheafFunctorXIso (K : A₀) (n : ℤ) :
    (toSystem S F R).obj ((G₀.obj K).X n) ≅ ((ofSheafFunctor φ).obj (E.obj K)).X n :=
  ofSheafIso ((HomologicalComplex.eval _ _ n).mapIso (e.app K))
    (HomologicalComplex.congr_hom (app_comp_of_whisker h K) n)

theorem ofSheafFunctorXIso_naturality {K L : A₀} (f : K ⟶ L) (n : ℤ) :
    (toSystem S F R).map ((G₀.map f).f n) ≫ (ofSheafFunctorXIso h L n).hom =
      (ofSheafFunctorXIso h K n).hom ≫ ((ofSheafFunctor φ).map (E.map f)).f n :=
  ofSheafIso_naturality (φ := (HomologicalComplex.eval _ _ n).mapIso (φ.app _))
    (φ' := (HomologicalComplex.eval _ _ n).mapIso (φ.app _)) _ _
      (HomologicalComplex.congr_hom (φ.hom.naturality (E.map f)) n)
        (HomologicalComplex.congr_hom (e.hom.naturality f) n)

/-- The complexes of Weil sheaves of complexes of sheaves on the charts are those of complexes of
sheaves on the pairs. -/
def ofSheafFunctorIso : G₀ ⋙ (toSystem S F R).mapHomologicalComplex _ ≅ E ⋙ ofSheafFunctor φ :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents (ofSheafFunctorXIso h K)
    fun n m _ ↦ (ofSheafIso_naturality _ _ ((φ.hom.app _).comm n m).symm
      ((e.hom.app K).comm n m).symm).symm)
    fun f ↦ HomologicalComplex.hom_ext _ _ (ofSheafFunctorXIso_naturality h f)

end Functors

variable (S F R)

/-- The complex of the maps between two complexes of Weil sheaves, as a complex of sheaves on the
pairs, is the inverse image of the one of the sheaves on the charts. -/
def homSheafIso : homFunctor (etaleTopology S F) R ⋙ inverseImageComplex _ _ R (levelCharts S F) ≅
    ((toSystem S F R).mapHomologicalComplex _).op.prod
      ((toSystem S F R).mapHomologicalComplex _) ⋙ homSheaf S F R :=
  pairsIso (toSheafComplexIso S F R)
    (asIso (inverseImageHom (pairTopology S F) (etaleTopology S F) R (levelCharts S F)))

theorem homSheafIso_frobenius :
    Functor.whiskerRight (homSheafIso S F R).hom ((pairPullback S F R).mapHomologicalComplex _) ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft
          (((toSystem S F R).mapHomologicalComplex _).op.prod
            ((toSystem S F R).mapHomologicalComplex _)) (homFrobenius S F R).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (homFunctor (etaleTopology S F) R)
        (inverseImageComplexMap _ _ R (levelConj S F)) ≫ (homSheafIso S F R).hom :=
  inverseImage_conjugation (toSheafComplexIso S F R) (levelConj S F)
    (toSheafComplexIso_frobenius S F R)

/-- The complex `Hom(K, L)` of the maps between two complexes of Weil sheaves is the one of the
sheaves on the charts. -/
def homSystemIso : homFunctor (etaleTopology S F) R ⋙ (toSystem S F R).mapHomologicalComplex _ ≅
    ((toSystem S F R).mapHomologicalComplex _).op.prod
      ((toSystem S F R).mapHomologicalComplex _) ⋙ homSystem S F R :=
  ofSheafFunctorIso (homSheafIso_frobenius S F R)

end WebsterWilliamson.Weil
