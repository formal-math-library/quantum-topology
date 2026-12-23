import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.Realisations.SupportedModules

/-!
# Lifts of modules and closed immersions

Let two smooth proper maps exchange classes of modules, and let closed immersions between their
sources and between their targets commute with them. Then the lifts of modules along the maps
commute with the direct images along the closed immersions.

## Main results

* `SatakeTheory.nonempty_singleFunctor_directImage_iso`: the direct image along a closed immersion.
* `SatakeTheory.ExchangesModules.nonempty_lift_pushforward_iso`
-/

noncomputable section

universe w u v

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake ClassicalLanglands.ProperComparison

namespace SatakeTheory

section Abstract

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {V : ObjectProperty A} {W' : ObjectProperty B'} {P : A ⥤ B} {P' : A' ⥤ B'} {I : A ⥤ A'}
  {J : B ⥤ B'}

/-- The inverses of functors on classes of objects commute with the functors that these do. -/
def inverseExchangeIso {p : B ⥤ A} {p' : B' ⥤ A'} (e : J ⋙ p' ≅ p ⋙ I)
    (a : W'.ι ⋙ p' ⋙ P' ≅ W'.ι) (b : V.ι ⋙ P ⋙ p ≅ V.ι) (h : ∀ X, V X → W' (J.obj (P.obj X))) :
    V.ι ⋙ P ⋙ J ≅ V.ι ⋙ I ⋙ P' :=
  let L : V.FullSubcategory ⥤ W'.FullSubcategory := W'.lift (V.ι ⋙ P ⋙ J) fun X => h _ X.property
  (Functor.isoWhiskerLeft L a).symm ≪≫
    Functor.isoWhiskerLeft (V.ι ⋙ P) (Functor.isoWhiskerRight e P') ≪≫
    Functor.isoWhiskerRight b (I ⋙ P')

/-- Functors between modules commute if those between complexes do: here `s`, `t` take modules to
complexes and `u`, `v` are the inclusions of classes of complexes. -/
def moduleExchangeIso {M M' N N' D D' E E' : Type*} [Category* M] [Category* M'] [Category* N]
    [Category* N'] [Category* D] [Category* D'] [Category* E] [Category* E'] {S : ObjectProperty M}
    {S' : ObjectProperty M'} {T : M ⥤ M'} {F : N ⥤ N'} {G : M ⥤ N} {G' : M' ⥤ N'} {s : M ⥤ D}
    {s' : M' ⥤ D'} {t : N ⥤ E} {t' : N' ⥤ E'} [t'.Full] [t'.Faithful] {u : A ⥤ D} {u' : A' ⥤ D'}
    [u'.Full] [u'.Faithful] {v : B ⥤ E} {v' : B' ⥤ E'} {d : D ⥤ D'} {e : E ⥤ E'}
    {g : S.FullSubcategory ⥤ A} {g' : S'.FullSubcategory ⥤ A'} (hT : ∀ X, S X → S' (T.obj X))
    (hV : ∀ X, V (g.obj X)) (a : g ⋙ u ≅ S.ι ⋙ s) (a' : g' ⋙ u' ≅ S'.ι ⋙ s')
    (b : (S.ι ⋙ G) ⋙ t ≅ g ⋙ P ⋙ v) (b' : (S'.ι ⋙ G') ⋙ t' ≅ g' ⋙ P' ⋙ v')
    (c : s ⋙ d ≅ T ⋙ s') (c' : t ⋙ e ≅ F ⋙ t') (x : I ⋙ u' ≅ u ⋙ d) (x' : J ⋙ v' ≅ v ⋙ e)
    (y : V.ι ⋙ P ⋙ J ≅ V.ι ⋙ I ⋙ P') : S.ι ⋙ G ⋙ F ≅ S.ι ⋙ T ⋙ G' :=
  let Φ : S.FullSubcategory ⥤ S'.FullSubcategory := S'.lift (S.ι ⋙ T) fun X => hT _ X.property
  let z : Φ ⋙ g' ≅ g ⋙ I := Functor.fullyFaithfulCancelRight u' <|
    Functor.isoWhiskerLeft Φ a' ≪≫ Functor.isoWhiskerLeft S.ι c.symm ≪≫
      Functor.isoWhiskerRight a.symm d ≪≫ Functor.isoWhiskerLeft g x.symm
  Functor.fullyFaithfulCancelRight t' <|
    Functor.isoWhiskerLeft (S.ι ⋙ G) c'.symm ≪≫ Functor.isoWhiskerRight b e ≪≫
      Functor.isoWhiskerLeft (g ⋙ P) x'.symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (V.lift g hV) y) v' ≪≫
      Functor.isoWhiskerRight z.symm (P' ⋙ v') ≪≫ Functor.isoWhiskerLeft Φ b'.symm

end Abstract

/-- The supported parts of the inverse images commute with the direct images, if they are inverse to
direct images. -/
theorem nonempty_pullSupport_push_iso {k : Type u} [Field k] {H : SmoothVariety k → Type v}
    [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)]
    [∀ X, Preadditive (H X)] [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive]
    [∀ X, Pretriangulated (H X)] (O : Operations H) {X Y X' Y' : SmoothVariety k} {p : X ⟶ Y}
    {p' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} {V : X.obj.left.Opens} {W : Y.obj.left.Opens}
    {V' : X'.obj.left.Opens} (hw : a ≫ p' = p ≫ b) (hV : toSchemeHom a ⁻¹ᵁ V' ≤ V)
    (x : (O.vanishesOn Y W).ι ⋙ pullSupport O p V ⋙ O.push p ≅ (O.vanishesOn Y W).ι)
    (y : (O.vanishesOn X' V').ι ⋙ O.push p' ⋙ pullSupport O p' V' ≅ (O.vanishesOn X' V').ι) :
    Nonempty ((O.vanishesOn Y W).ι ⋙ pullSupport O p V ⋙ O.push a ≅
      (O.vanishesOn Y W).ι ⋙ O.push b ⋙ pullSupport O p' V') := by
  obtain ⟨e⟩ := O.pushComp a p'
  obtain ⟨e'⟩ := O.pushComp p b
  exact ⟨inverseExchangeIso (e ≪≫ eqToIso (congrArg O.push hw) ≪≫ e'.symm) y x
    fun K _ => O.vanishesOn_push a (O.vanishesOn_mono hV (vanishesOn_pullSupport O p K))⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image of modules along a closed immersion is the module pushed forward, naturally. -/
theorem nonempty_singleFunctor_directImage_iso {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsClosedImmersion f.left] :
    Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ directImage f ≅
      pushforwardDModule f ⋙ DerivedCategory.singleFunctor _ 0) := by
  have hf : Topology.IsClosedEmbedding f.left.base := f.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  let S := DerivedCategory.TStructure.t.minus.lift
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0)
    fun M => ⟨0, inferInstance⟩
  let e : DerivedCategory.singleFunctor _ 0 ⋙ directImage f ≅ DerivedCategory.singleFunctor _ 0 ⋙
      (transferBimoduleLeft f).embeddingImage.mapDerivedCategory :=
    Functor.isoWhiskerLeft S (directImageIsoEmbeddingImage f hf hflat)
  exact ⟨e ≪≫ (transferBimoduleLeft f).embeddingImage.mapDerivedCategorySingleFunctor 0⟩

/-- **The lifts of modules commute with the direct images.** -/
theorem ExchangesModules.nonempty_lift_pushforward_iso [IsAlgClosed k]
    {Q : HolonomicPreservation.{w} k} {I : HolonomicInputs Q} {X Y X' Y' : SmoothVariety k}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    [IsClosedImmersion (toSchemeHom a)] [IsClosedImmersion (toSchemeHom b)]
    {V : X.obj.left.Opens} {W : Y.obj.left.Opens} {V' : X'.obj.left.Opens} {W' : Y'.obj.left.Opens}
    {S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    {T : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
    {S' : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X'.obj))}
    {T' : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y'.obj))}
    (h : ExchangesModules p V I W S T) (h' : ExchangesModules p' V' I W' S' T')
    (hw : a ≫ p' = p ≫ b) (hV : toSchemeHom a ⁻¹ᵁ V' ≤ V)
    (hT : ∀ M, T M → T' ((pushforwardDModule b.hom).obj M)) :
    Nonempty (T.ι ⋙ supportedLift p V ⋙ pushforwardDModule a.hom ≅
      T.ι ⋙ pushforwardDModule b.hom ⋙ supportedLift p' V') := by
  have := X.property.1
  have := Y.property.1
  have := X'.property.1
  have := Y'.property.1
  have : IsClosedImmersion a.hom.left := ‹IsClosedImmersion (toSchemeHom a)›
  have : IsClosedImmersion b.hom.left := ‹IsClosedImmersion (toSchemeHom b)›
  obtain ⟨c⟩ := h.nonempty_lift_iso
  obtain ⟨c'⟩ := h'.nonempty_lift_iso
  obtain ⟨d⟩ := nonempty_singleFunctor_directImage_iso b.hom
  obtain ⟨d'⟩ := nonempty_singleFunctor_directImage_iso a.hom
  obtain ⟨-, ⟨x⟩⟩ := h.nonempty_isos
  obtain ⟨⟨x'⟩, -⟩ := h'.nonempty_isos
  obtain ⟨y⟩ := nonempty_pullSupport_push_iso I.operations hw hV x x'
  exact ⟨moduleExchangeIso (V := I.operations.vanishesOn Y W) (P := pullSupport I.operations p V)
    (P' := pullSupport I.operations p' V') (I := I.operations.push b) (J := I.operations.push a)
    (S := T) (S' := T') (T := pushforwardDModule b.hom) (F := pushforwardDModule a.hom)
    (G := supportedLift p V) (G' := supportedLift p' V') (s := DerivedCategory.singleFunctor _ 0)
    (s' := DerivedCategory.singleFunctor _ 0) (t := DerivedCategory.singleFunctor _ 0)
    (t' := DerivedCategory.singleFunctor _ 0) (u := (holonomicComplexes Y.obj).ι)
    (u' := (holonomicComplexes Y'.obj).ι) (v := (holonomicComplexes X.obj).ι)
    (v' := (holonomicComplexes X'.obj).ι) (d := directImage b.hom) (e := directImage a.hom)
    (g := h.targetComplex) (g' := h'.targetComplex) hT
    (fun M => h.vanishesOn_targetComplex M (h.target M.obj M.property).2) h.targetComplexIso
    h'.targetComplexIso c c' d d' (ObjectProperty.liftCompιIso _ _ _)
    (ObjectProperty.liftCompιIso _ _ _) y⟩

end SatakeTheory

end
