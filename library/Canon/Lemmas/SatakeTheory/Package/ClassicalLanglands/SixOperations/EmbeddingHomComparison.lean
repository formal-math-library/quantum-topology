import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingCochains
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingHom
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingLift

/-!
# Homomorphisms into a restriction along a closed embedding

For a closed embedding the lift of `M ↦ Hom(T, f⁻¹M)` to modules with two actions has, on the
first action, the maps out of `f_*(T ⊗ -)` as maps into it. So the embedding image on complexes of
homomorphisms is an isomorphism `f_* Hom_A(L, J) ≅ Hom_R(f_*(T ⊗ L), I)` for `J` the lift at `I`.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.imageRestrictionComparison`

## Main results

* `ClassicalLanglands.RelativeBimodule.nonempty_imageFamily_biRestriction`
* `ClassicalLanglands.RelativeBimodule.isIso_imageRestrictionComparison_app`
-/

noncomputable section

open CategoryTheory SatakePackage.CategoryTheory TopologicalSpace Opposite Limits SheafOfModules
  LanglandsStatement CochainComplex

universe u

namespace SatakePackage.CategoryTheory.Adjunction

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {Θ : A ⥤ B} {Γ : B ⥤ A}
  (adj : Θ ⊣ Γ) {push : B ⥤ C} {pull : C ⥤ B}
  {r : ∀ {N : A} {M : C}, (push.obj (Θ.obj N) ⟶ M) → (Θ.obj N ⟶ pull.obj M)}
  (hr : ∀ N M, Function.Injective (r (N := N) (M := M)))
  (hl : ∀ {N N' : A} {M : C} (a : N ⟶ N') (φ : push.obj (Θ.obj N') ⟶ M),
    r (push.map (Θ.map a) ≫ φ) = Θ.map a ≫ r φ)

include hl in
theorem restrict_comp_eq {N N' : A} {M : C} {ε : push.obj (Θ.obj N') ⟶ M}
    {β : N' ⟶ Γ.obj (pull.obj M)} (hε : r ε = (adj.homEquiv _ _).symm β) (a : N ⟶ N') :
    r ((Θ ⋙ push).map a ≫ ε) = (adj.homEquiv _ _).symm (a ≫ β) :=
  (hl a ε).trans ((congrArg (Θ.map a ≫ ·) hε).trans
    (adj.homEquiv_naturality_left_symm a β).symm)

include hr hl in
/-- The adjunct of an isomorphism is universal. -/
theorem bijective_map_comp (hr' : ∀ N M, Function.Surjective (r (N := N) (M := M)))
    {N' : A} {M : C} {ε : push.obj (Θ.obj N') ⟶ M} {β : N' ≅ Γ.obj (pull.obj M)}
    (hε : r ε = (adj.homEquiv _ _).symm β.hom) (N : A) :
    Function.Bijective fun u : N ⟶ N' => (Θ ⋙ push).map u ≫ ε := by
  have hb : Function.Bijective fun u : N ⟶ N' => (adj.homEquiv _ _).symm (u ≫ β.hom) :=
    (adj.homEquiv _ _).symm.bijective.comp (Iso.homToEquiv β).bijective
  exact (Function.Bijective.of_comp_iff' ⟨hr N M, hr' N M⟩ _).1
    ((funext fun u => restrict_comp_eq adj hl hε u :
      (r (N := N) (M := M)) ∘ _ = _) ▸ hb)

include hr hl in
/-- Adjuncts of a natural map are natural. -/
theorem map_comp_eq_comp
    (hn : ∀ {N : A} {M M' : C} (φ : push.obj (Θ.obj N) ⟶ M) (b : M ⟶ M'),
      r (φ ≫ b) = r φ ≫ pull.map b)
    {N N' : A} {M M' : C} {ε : push.obj (Θ.obj N) ⟶ M} {ε' : push.obj (Θ.obj N') ⟶ M'}
    {β : N ⟶ Γ.obj (pull.obj M)} {β' : N' ⟶ Γ.obj (pull.obj M')}
    (hε : r ε = (adj.homEquiv _ _).symm β) (hε' : r ε' = (adj.homEquiv _ _).symm β')
    {a : N ⟶ N'} {b : M ⟶ M'} (hab : a ≫ β' = β ≫ Γ.map (pull.map b)) :
    (Θ ⋙ push).map a ≫ ε' = ε ≫ b :=
  hr _ _ ((restrict_comp_eq adj hl hε' a).trans ((congrArg (adj.homEquiv _ _).symm hab).trans
    ((adj.homEquiv_naturality_right_symm β (pull.map b)).trans
      ((congrArg (· ≫ pull.map b) hε.symm).trans (hn ε b).symm))))

end SatakePackage.CategoryTheory.Adjunction

namespace SatakePackage.CategoryTheory.Functor

/-- Restrictions of composites: the composite of two natural isomorphisms is natural. -/
theorem map_comp_app_comp_mapIso {A B C D E F : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* F] {I : A ⥤ B} {H : B ⥤ C} {r₁ : C ⥤ D} {r : B ⥤ E}
    {S : E ⥤ D} {q : A ⥤ F} {p : F ⥤ E} (eH : H ⋙ r₁ ≅ r ⋙ S) (eI : I ⋙ r ≅ q ⋙ p)
    {M M' : A} (g : M ⟶ M') :
    r₁.map ((I ⋙ H).map g) ≫ (eH.app (I.obj M') ≪≫ S.mapIso (eI.app M')).hom =
      (eH.app (I.obj M) ≪≫ S.mapIso (eI.app M)).hom ≫ S.map (p.map (q.map g)) := by
  have h₁ := eH.hom.naturality (I.map g)
  have h₂ := congrArg S.map (eI.hom.naturality g)
  rw [S.map_comp, S.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end SatakePackage.CategoryTheory.Functor

namespace SatakePackage.ClassicalLanglands.ImageFamily

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A B : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₁ : A ⟶ B} {ψ₁ : inverseImageRing f R.obj ⟶ B} {φ π : R ⟶ E}
  {hc₁ : ∀ U r s, φ₁.hom.app U r * ψ₁.hom.app U s = ψ₁.hom.app U s * φ₁.hom.app U r}
  {hc : ∀ U r s, φ.hom.app U r * π.hom.app U s = π.hom.app U s * φ.hom.app U r}
  {G : SheafOfModules.{u} A ⥤ SheafOfModules.{u} R}
  {P : SheafOfModules.{u} E ⥤ SheafOfModules.{u} B}
  (θ : ImageFamily hc₁ hc G P) [G.Additive] [G.PreservesZeroMorphisms] [P.PreservesZeroMorphisms]
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

include θ in
/-- **The functor on cochains is an isomorphism.** -/
theorem exists_isIso_app : ∃ η :
    SheafHomComplex.functor hc₁ ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⋙
        (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙ SheafHomComplex.functor hc I,
    ∀ L, IsIso (η.app L) := by
  obtain ⟨η, hη⟩ := θ.exists_natTrans_app_f_eq I
  refine ⟨η, fun L => ?_⟩
  have : ∀ n, IsIso ((η.app L).f n) := fun n => by
    rw [hη]
    exact isIso_of_stalkAb _ fun x => isIso_stalkAb_map_of_bijective ⊤ _
      (fun V _ => θ.bijective_value I L.unop V) trivial
  exact HomologicalComplex.Hom.isIso_of_components _

end SatakePackage.ClassicalLanglands.ImageFamily

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : R ⟶ E}

section Family

variable (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

theorem actionHom_pairAction (N : SheafOfModules.{u} (pairSheaf γ (α.pullback f))) (U : Opens X)
    (r : (inverseImageRing f R.obj).obj.obj (op U)) :
    SheafHomComplex.actionHom (φ := pairFirst γ (α.pullback f)) (ψ := pairSecond γ (α.pullback f))
      (pairFirst_mul_pairSecond γ (α.pullback f)) N U r = (pairAction N).extendEnd r :=
  rfl

theorem map_actionHom_comp {D : Type*} [Category* D] (G : SheafOfModules.{u} A ⥤ D)
    (N : SheafOfModules.{u} (pairSheaf γ (α.pullback f))) (U : Opens X)
    (r : (inverseImageRing f R.obj).obj.obj (op U)) {L : D}
    (ψ : G.obj ((openDirectImage U).obj
      ((SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj N)) ⟶ L) :
    G.map (SheafHomComplex.actionHom (φ := pairFirst γ (α.pullback f))
        (ψ := pairSecond γ (α.pullback f)) (pairFirst_mul_pairSecond γ (α.pullback f)) N U r) ≫ ψ =
      G.map ((pairAction N).extendEnd r) ≫ ψ :=
  congrArg (fun φ => G.map φ ≫ ψ) (actionHom_pairAction N U r)

/-- Universal maps from images, natural and compatible with the second actions, give such maps into
the extensions from opens. -/
theorem nonempty_imageFamily (hf : Topology.IsClosedEmbedding f)
    {P : SheafOfModules.{u} E ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f))}
    (ε : ∀ M, T.embeddingImage.obj ((SheafOfModules.restrictScalars
      (pairFirst γ (α.pullback f))).obj (P.obj M)) ⟶ (SheafOfModules.restrictScalars φ).obj M)
    (hnat : ∀ {M M' : SheafOfModules.{u} E} (g : M ⟶ M'),
      T.embeddingImage.map ((SheafOfModules.restrictScalars
        (pairFirst γ (α.pullback f))).map (P.map g)) ≫ ε M' =
          ε M ≫ (SheafOfModules.restrictScalars φ).map g)
    (hε : ∀ M, ((pairAction (P.obj M)).map T.isLocalAlong_sheafTensorOnSheaves).pushforward.IsHom
      (h.moduleAction hφ hπ M) (ε M))
    (hb : ∀ M N, Function.Bijective fun u : N ⟶ (SheafOfModules.restrictScalars
      (pairFirst γ (α.pullback f))).obj (P.obj M) => T.embeddingImage.map u ≫ ε M) :
    Nonempty (ImageFamily (φ₁ := pairFirst γ (α.pullback f)) (ψ₁ := pairSecond γ (α.pullback f))
      (pairFirst_mul_pairSecond γ (α.pullback f)) (fun U => h.map_mul_comm hφ hπ U.unop)
      T.embeddingImage P) :=
  ⟨{  map := fun V M => T.imageExtend V _ ≫ (openDirectImage V).map (ε M)
      natural := fun V {M M'} g => by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (imageExtend_natural V _)).trans ((Category.assoc _ _ _).trans ?_))
        refine (congrArg (T.imageExtend V _ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
        exact ((openDirectImage V).map_comp _ _).symm.trans
          ((congrArg (openDirectImage V).map (hnat g)).trans ((openDirectImage V).map_comp _ _))
      restrict_map := fun {V V'} i M =>
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (imageExtend_restrict i _)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            ((SheafHomComplex.directImageRestrict i).naturality (ε M)).symm).trans
              (Category.assoc _ _ _).symm)))
      action_map := fun V M p => (map_actionHom_comp T.embeddingImage (P.obj M) _ _ _).trans
        (imageExtend_action h hφ hπ (pairAction (P.obj M)) (ε M) (hε M) V p)
      bijective := fun V M N => bijective_map_imageExtend V hf (ε M) (hb M) N }⟩

/-- Pulling back to the inverse image is natural in the target. -/
theorem pushforwardRestrict_comp (hf : Topology.IsClosedEmbedding f)
    {N : SheafOfModules.{u} (inverseImageRing f R.obj)} {M M' : SheafOfModules.{u} R}
    (c : (inverseImagePushforward f R).obj N ⟶ M) (b : M ⟶ M') :
    pushforwardRestrict hf (c ≫ b) =
      pushforwardRestrict hf c ≫ (inverseImageModules f R).map b := by
  rw [pushforwardRestrict, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- Natural isomorphisms with the homomorphisms into the inverse image give such maps. -/
theorem nonempty_imageFamily_of_iso (hf : Topology.IsClosedEmbedding f)
    (hAnn : ∀ N : SheafOfModules.{u} A, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    {P : SheafOfModules.{u} E ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f))}
    (β : ∀ M, (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj (P.obj M) ≅
      T.sheafHom.obj ((inverseImageModules f R).obj ((SheafOfModules.restrictScalars φ).obj M)))
    (hnat : ∀ {M M' : SheafOfModules.{u} E} (g : M ⟶ M'),
      (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).map (P.map g) ≫ (β M').hom =
        (β M).hom ≫ T.sheafHom.map
          ((inverseImageModules f R).map ((SheafOfModules.restrictScalars φ).map g)))
    (hβ : ∀ M, (pairAction (P.obj M)).IsHom
      (((h.moduleAction hφ hπ M).pullback (isLocalAlong_inverseImageModules f R)).map
        T.isLocalAlong_sheafHom) (β M).hom) :
    Nonempty (ImageFamily (φ₁ := pairFirst γ (α.pullback f)) (ψ₁ := pairSecond γ (α.pullback f))
      (pairFirst_mul_pairSecond γ (α.pullback f)) (fun U => h.map_mul_comm hφ hπ U.unop)
      T.embeddingImage P) := by
  have hb : ∀ (N : SheafOfModules.{u} A) (M : SheafOfModules.{u} R), Function.Bijective
      (pushforwardRestrict (F := T.sheafTensorOnSheaves.obj N) (M := M) hf) :=
    fun N _ => bijective_pushforwardRestrict (hAnn N) hf
  have H : ∀ M, ∃ ε, (pushforwardRestrict hf ε : T.sheafTensorOnSheaves.obj _ ⟶
      (inverseImageModules f R).obj ((SheafOfModules.restrictScalars φ).obj M)) =
        (T.sheafTensorAdjunction.homEquiv _ _).symm (β M).hom :=
    fun M => (hb _ _).2 _
  choose ε hε using H
  refine nonempty_imageFamily h hφ hπ hf ε (fun g => ?_) (fun M => ?_) fun M N => ?_
  · exact Adjunction.map_comp_eq_comp T.sheafTensorAdjunction (push := inverseImagePushforward f R)
      (pull := inverseImageModules f R) (r := fun φ => pushforwardRestrict hf φ)
      (fun N M => (hb N M).1) (fun a φ => pushforwardRestrict_map hf _ φ)
      (fun φ b => pushforwardRestrict_comp hf φ b) (hε _) (hε _) (hnat g)
  · refine (((pairAction (P.obj M)).map
      T.isLocalAlong_sheafTensorOnSheaves).isHom_pushforwardRestrict_iff hf (ε M)
        (h.moduleAction hφ hπ M)).1
      (((pairAction (P.obj M)).isHom_homEquiv_iff T.isLocalAlong_sheafTensorOnSheaves
        T.isLocalAlong_sheafHom T.sheafTensorAdjunction _ _).1 ?_)
    exact ((Equiv.eq_symm_apply _).1 (hε M)).symm ▸ hβ M
  · exact Adjunction.bijective_map_comp T.sheafTensorAdjunction
      (push := inverseImagePushforward f R) (pull := inverseImageModules f R)
      (r := fun φ => pushforwardRestrict hf φ)
      (fun N M => (hb N M).1) (fun a φ => pushforwardRestrict_map hf _ φ)
      (fun N M => (hb N M).2) (β := β M) (hε M) N

/-- Lifts of the inverse image and of the homomorphisms give such maps. -/
theorem nonempty_imageFamily_of_comp (hf : Topology.IsClosedEmbedding f)
    (hAnn : ∀ N : SheafOfModules.{u} A, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' : inverseImageRing f R.obj ⟶ E'}
    {I : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E'}
    {H : SheafOfModules.{u} E' ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f))}
    (eI : I ⋙ SheafOfModules.restrictScalars φ' ≅
      SheafOfModules.restrictScalars φ ⋙ inverseImageModules f R)
    (eH : H ⋙ SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)) ≅
      SheafOfModules.restrictScalars φ' ⋙ T.sheafHom)
    (c : ∀ N : SheafOfModules.{u} E', CommutingAction (inverseImageRing f R.obj)
      ((SheafOfModules.restrictScalars φ').obj N))
    (hI : ∀ M, (c (I.obj M)).IsHom ((h.moduleAction hφ hπ M).pullback
      (isLocalAlong_inverseImageModules f R)) (eI.hom.app M))
    (hH : ∀ N, (pairAction (H.obj N)).IsHom ((c N).map T.isLocalAlong_sheafHom) (eH.hom.app N)) :
    Nonempty (ImageFamily (φ₁ := pairFirst γ (α.pullback f)) (ψ₁ := pairSecond γ (α.pullback f))
      (pairFirst_mul_pairSecond γ (α.pullback f)) (fun U => h.map_mul_comm hφ hπ U.unop)
      T.embeddingImage (I ⋙ H)) :=
  nonempty_imageFamily_of_iso h hφ hπ hf hAnn
    (fun M => eH.app (I.obj M) ≪≫ T.sheafHom.mapIso (eI.app M))
    (fun g => Functor.map_comp_app_comp_mapIso eH eI g)
    fun M => (hH (I.obj M)).comp ((hI M).map T.isLocalAlong_sheafHom)

section Restriction

variable (hT : T.HasConstants (α.pullback f) γ)

theorem nonempty_imageFamily_biRestriction (hf : Topology.IsClosedEmbedding f)
    (hAnn : ∀ N : SheafOfModules.{u} A, IsAnnihilated (T.sheafTensorOnSheaves.obj N)) :
    Nonempty (ImageFamily (φ₁ := pairFirst γ (α.pullback f)) (ψ₁ := pairSecond γ (α.pullback f))
      (pairFirst_mul_pairSecond γ (α.pullback f)) (fun U => h.map_mul_comm hφ hπ U.unop)
      T.embeddingImage (biRestriction hT h hφ hπ)) :=
  nonempty_imageFamily_of_comp h hφ hπ hf hAnn
    (h.inverseImageFunctorIso hφ hπ (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f))
      rfl rfl) (biHomIso hT)
    (fun N => (isTensorPair_pairPresheaf (α.pullback f) (α.pullback f)).moduleAction rfl rfl N)
    (fun M => h.isHom_inverseImageFunctorIso_hom hφ hπ _ _ _ M)
    fun N => IsTensorPair.isHom_liftObjIso_hom _ _ _ _ _ _ _ _ N

variable (hf : Topology.IsClosedEmbedding f)
  (hAnn : ∀ N : SheafOfModules.{u} A, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- A natural isomorphism `f_* Hom_A(L, J) ≅ Hom_R(f_*(T ⊗ L), I)` for the restriction `J` of `I`,
in `L`. -/
structure RestrictionComparison where
  /-- The map. -/
  hom : SheafHomComplex.functor (φ := pairFirst γ (α.pullback f))
      (ψ := pairSecond γ (α.pullback f)) (pairFirst_mul_pairSecond γ (α.pullback f))
      (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⋙
      (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    (T.embeddingImage.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙
      SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I
  isIso_app (L : (CochainComplex (SheafOfModules.{u} A) ℤ)ᵒᵖ) : IsIso (hom.app L)

include hf hAnn in
theorem nonempty_restrictionComparison :
    Nonempty (RestrictionComparison h hφ hπ hT I) := by
  obtain ⟨θ⟩ := nonempty_imageFamily_biRestriction h hφ hπ hT hf hAnn
  obtain ⟨η, hη⟩ := θ.exists_isIso_app I
  exact ⟨⟨η, hη⟩⟩

end Restriction

end Family

variable (hT : T.HasConstants (α.pullback f) γ)
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  (hf : Topology.IsClosedEmbedding f)
  (hAnn : ∀ N : SheafOfModules.{u} A, IsAnnihilated (T.sheafTensorOnSheaves.obj N))
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- **The comparison** `f_* Hom_A(L, J) ⟶ Hom_R(f_*(T ⊗ L), I)` for the restriction `J` of `I`,
natural in `L`. -/
def imageRestrictionComparison :
    SheafHomComplex.functor (φ := pairFirst γ (α.pullback f))
        (ψ := pairSecond γ (α.pullback f)) (pairFirst_mul_pairSecond γ (α.pullback f))
        (((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⋙
        (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (T.embeddingImage.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙
        SheafHomComplex.functor (fun U => h.map_mul_comm hφ hπ U.unop) I :=
  (Classical.choice (nonempty_restrictionComparison h hφ hπ hT hf hAnn I)).hom

/-- **It is an isomorphism.** -/
theorem isIso_imageRestrictionComparison_app
    (L : (CochainComplex (SheafOfModules.{u} A) ℤ)ᵒᵖ) :
    IsIso ((imageRestrictionComparison hT h hφ hπ hf hAnn I).app L) :=
  (Classical.choice (nonempty_restrictionComparison h hφ hπ hT hf hAnn I)).isIso_app L

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
