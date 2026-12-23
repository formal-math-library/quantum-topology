import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.SectionPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading

/-!
# The external product with the direct image of a point

Let `e : T ⟶ Z` be a closed point, `T` being the base, and `s = (1, e) : X ⟶ X × Z` the section
over it. Then `N ⊠ e_* O = s_* N`, naturally in a holonomic module `N`.

## Main results

* `LanglandsSatake.nonempty_closedPullback_pushforward_iso`: along a closed immersion of
  codimension `c` the lowest cohomology of the inverse image of a direct image is the module.
* `LanglandsSatake.nonempty_externalProduct_pointPushforward_iso`: `N ⊠ e_* O = s_* N`.
* `LanglandsSatake.nonempty_externalProduct_basePoint_iso`: the same for schemes.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- An endofunctor `G` of a category over `A` is isomorphic to the identity over `A` when it lifts
`Q` along `P` and a functor `L` retracts `P` and takes `Q` to one isomorphic to the identity. -/
def isoOfSections {J A B : Type*} [Category* J] [Category* A] [Category* B] (ι : J ⥤ A)
    (P Q : A ⥤ B) (L : B ⥤ A) (G : J ⥤ J) (d : ι ⋙ P ⋙ L ≅ ι) (σ : G ⋙ ι ⋙ P ≅ ι ⋙ Q)
    {Q' : A ⥤ A} (q : Q ⋙ L ≅ Q') (η : ι ⋙ Q' ≅ ι) : G ⋙ ι ≅ ι :=
  Functor.isoWhiskerLeft G d.symm ≪≫ Functor.isoWhiskerRight σ L ≪≫
    Functor.isoWhiskerLeft ι q ≪≫ η

/-- A functor with values in the essential image of a fully faithful functor lifts along it. -/
theorem exists_lift_of_essImage {J A B : Type*} [Category* J] [Category* A] [Category* B]
    (Φ : A ⥤ B) [Φ.Full] [Φ.Faithful] (K : J ⥤ B) (h : ∀ N, Φ.essImage (K.obj N)) :
    ∃ G : J ⥤ A, Nonempty (G ⋙ Φ ≅ K) :=
  ⟨Φ.essImage.lift K h ⋙ Φ.toEssImage.inv, ⟨Functor.isoWhiskerLeft (Φ.essImage.lift K h)
    (Functor.isoWhiskerRight Φ.toEssImage.asEquivalence.counitIso Φ.essImage.ι)⟩⟩

/-- An isomorphism of functors on a full subcategory gives one along a functor landing in it. -/
theorem nonempty_comp_iso_of_mem {A D E : Type*} [Category* A] [Category* D] [Category* E]
    {P : ObjectProperty D} (S : A ⥤ D) (h : ∀ M, P (S.obj M)) {F F' : D ⥤ E}
    (i : P.ι ⋙ F ≅ P.ι ⋙ F') : Nonempty (S ⋙ F ≅ S ⋙ F') :=
  ⟨Functor.isoWhiskerLeft (P.lift S h) i⟩

/-- A retraction of a functor `push` by `pull`, read in the categories over which the two lie,
gives the cohomology of `L` after the direct image. -/
theorem nonempty_homology_iso_of_retraction {J H H' A B DA DB : Type*} [Category* J] [Category* H]
    [Category* H'] [Category* A] [Category* B] [Category* DA] [Category* DB] (ι : J ⥤ A)
    (S : J ⥤ H) (ιH : H ⥤ DA) (ιH' : H' ⥤ DB) (push : H ⥤ H') (pull : H' ⥤ H) (P : A ⥤ B)
    (sA : A ⥤ DA) (sB : B ⥤ DB) (dir : DA ⥤ DB) (shr L : DB ⥤ DA) (T : DA ⥤ DA) (H₀ Hc : DA ⥤ A)
    (hS : S ⋙ ιH ≅ ι ⋙ sA) (hpush : push ⋙ ιH' ≅ ιH ⋙ dir) (hpull : pull ⋙ ιH ≅ ιH' ⋙ shr)
    (u : push ⋙ pull ≅ 𝟭 H) (ε : sA ⋙ dir ≅ P ⋙ sB) (σ : shr ≅ L ⋙ T) (hT : T ⋙ H₀ ≅ Hc)
    (h₀ : sA ⋙ H₀ ≅ 𝟭 A) : Nonempty (ι ⋙ P ⋙ sB ⋙ L ⋙ Hc ≅ ι) :=
  ⟨Functor.isoWhiskerLeft (ι ⋙ P ⋙ sB ⋙ L) hT.symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ι
      (Functor.isoWhiskerRight ε.symm (L ⋙ T) ≪≫
        Functor.isoWhiskerLeft (sA ⋙ dir) σ.symm)) H₀ ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight hS.symm (dir ⋙ shr) ≪≫
      Functor.isoWhiskerLeft S (Functor.isoWhiskerRight hpush.symm shr ≪≫
        Functor.isoWhiskerLeft push hpull.symm ≪≫ Functor.isoWhiskerRight u ιH) ≪≫ hS) H₀ ≪≫
    Functor.isoWhiskerLeft ι h₀⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [IsAlgClosed k] [CharZero k] in
/-- Where the dimensions differ by `c`, the extraordinary inverse image is the derived inverse
image shifted by `c`. -/
theorem nonempty_shriekPullback_iso_of_difference {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (f : X ⟶ Y) (c : ℤ)
    (h : ∀ p : ℕ × ℕ, dimensionPairLocus f p ≠ ⊥ → (p.1 : ℤ) - p.2 = c) :
    Nonempty (shriekPullback f ≅ derivedInverseImage f ⋙ shiftFunctor _ c) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  letI := fun i => HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus f i) (differentialOperatorSheaf X)))
  ⟨Functor.isoWhiskerLeft (derivedInverseImage f)
    (componentShiftCongr (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f) h ≪≫
      componentShiftConstIso _ _ c)⟩

variable {X Y : SmoothVariety k} (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]

/-- **Along a closed immersion the cohomology in degree `c` of the inverse image of a direct image
is the module**, the dimensions differing by `c`, naturally. -/
theorem nonempty_closedPullback_pushforward_iso (c : ℤ)
    (h : ∀ p : ℕ × ℕ, dimensionPairLocus g.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = c) :
    haveI := X.property.1
    haveI := Y.property.1
    Nonempty ((IsHolonomicDModule (X := X.obj)).ι ⋙ pushforwardDModule g.hom ⋙
        singleFunctor _ 0 ⋙ derivedInverseImage g.hom ⋙ homologyFunctor _ c ≅
      (IsHolonomicDModule (X := X.obj)).ι) := by
  have := X.property.1
  have := X.property.2.2
  have := Y.property.1
  have : IsClosedImmersion g.hom.left := ‹_›
  let P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨u⟩ := nonempty_pull_push_iso P I g
  obtain ⟨σ⟩ := nonempty_shriekPullback_iso_of_difference g.hom c h
  have hf : Topology.IsClosedEmbedding g.hom.left.base := g.hom.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  let J : (IsHolonomicDModule (X := X.obj)).FullSubcategory ⥤ Hol.{w} X :=
    (holonomicComplexes X.obj).lift ((IsHolonomicDModule (X := X.obj)).ι ⋙ singleFunctor _ 0)
      fun M => holonomicComplexes_single _ M.property
  obtain ⟨w⟩ := nonempty_comp_iso_of_mem (singleFunctor _ 0) (fun M => ⟨0, inferInstance⟩)
    (directImageIsoEmbeddingImage g.hom hf hflat)
  let ε : singleFunctor _ 0 ⋙ directImage g.hom ≅ pushforwardDModule g.hom ⋙ singleFunctor _ 0 :=
    w ≪≫ (transferBimoduleLeft g.hom).embeddingImage.mapDerivedCategorySingleFunctor 0
  exact nonempty_homology_iso_of_retraction (IsHolonomicDModule (X := X.obj)).ι J
    (holonomicComplexes X.obj).ι (holonomicComplexes Y.obj).ι (P.holPush g) (P.holPull g)
    (pushforwardDModule g.hom) _ _ _ _ _ _ _ _ (Iso.refl _)
    (ObjectProperty.liftCompιIso _ _ _) (ObjectProperty.liftCompιIso _ _ _) u ε σ
    ((homologyFunctor _ 0).shiftIso c 0 c (add_zero c)) (singleFunctorCompHomologyFunctorIso _ 0)

variable {X Z T : SmoothVariety k} [IsIso T.obj.hom] (e : T ⟶ Z)
  [IsClosedImmersion (toSchemeHom e)]

/-- The section over a point, as a map of varieties. -/
abbrev varietyBaseSection : X ⟶ prodVariety X Z :=
  ObjectProperty.homMk (baseSection (X := X.obj) e.hom)

omit [CharZero k] [IsAlgClosed k] [IsClosedImmersion (toSchemeHom e)]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The section over a point is the preimage of the point. -/
theorem isPullback_baseSection :
    IsPullback (baseSection (X := X.obj) e.hom).left (toBaseHom : X.obj ⟶ T.obj).left
      (prod.snd : X.obj ⨯ Z.obj ⟶ Z.obj).left e.hom.left := by
  have h₂ := isPullback_prod_left X.obj Z.obj
  refine IsPullback.of_right ?_ ?_ h₂
  · refine (isPullback_toBaseHom (X := X.obj) (T := T.obj)).of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
      simp [Over.w, ← Over.comp_left, prod.lift_fst, Over.id_left]
  · rw [← Over.comp_left, ← Over.comp_left, prod.lift_snd]

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The section over a closed point is a closed immersion. -/
theorem isClosedImmersion_baseSection :
    IsClosedImmersion (toSchemeHom (varietyBaseSection (X := X) e)) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_baseSection e).flip ‹_›

omit [CharZero k] [IsAlgClosed k] [IsClosedImmersion (toSchemeHom e)]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The point lies in the part of one dimension, the difference of dimensions along it and along
the section over it. -/
theorem exists_dimension_baseSection :
    ∃ n : ℕ, (∀ p : ℕ × ℕ, dimensionPairLocus e.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -(n : ℤ)) ∧
      ∀ p : ℕ × ℕ, dimensionPairLocus (baseSection (X := X.obj) e.hom) p ≠ ⊥ →
        (p.1 : ℤ) - p.2 = -(n : ℤ) := by
  have := T.property.1
  have := X.property.1
  have := Z.property.1
  have := smooth_prod X.obj Z.obj
  have : Subsingleton T.obj.left := (T.obj.hom.homeomorph).injective.subsingleton
  obtain ⟨t₀⟩ : Nonempty T.obj.left := (T.obj.hom.homeomorph).symm.nonempty_congr.1 inferInstance
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus Z.obj).ge (Set.mem_univ (e.hom.left t₀)))
  have h0 : SmoothOfRelativeDimension 0 T.obj.hom := inferInstance
  refine ⟨n, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨t, ht⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
    obtain rfl : t = t₀ := Subsingleton.elim _ _
    rw [dimensionLocus_unique ht.2 hn, dimensionLocus_unique ht.1
      ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := T.obj) 0).ge trivial)]
    simp
  · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hp
    have h : (baseSection (X := X.obj) e.hom).left x ∈
        dimensionLocus (X.obj ⨯ Z.obj) (p.1 + n) := by
      refine mem_dimensionLocus_prod ?_ ?_
      · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_fst]
        exact hx.1
      · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_snd, Over.comp_left,
          Scheme.Hom.comp_apply, Subsingleton.elim ((toBaseHom : X.obj ⟶ T.obj).left x) t₀]
        exact hn
    rw [dimensionLocus_unique hx.2 h]
    push_cast
    ring

/-- **`N ⊠ e_* O = s_* N`**, naturally in a holonomic module `N`. -/
theorem nonempty_externalProduct_pointPushforward_iso :
    haveI := zeta% reduceProj% clean% X.property.1
    haveI := Z.property.1
    haveI := T.property.1
    haveI := smooth_prod X.obj Z.obj
    Nonempty ((IsHolonomicDModule (X := X.obj)).ι ⋙
        (externalProduct X.obj Z.obj).flip.obj
          ((pushforwardDModule e.hom).obj (structureModule T.obj)) ≅
      (IsHolonomicDModule (X := X.obj)).ι ⋙ pushforwardDModule (baseSection e.hom)) := by
  -- `haveI` inlines the instances, so that the kernel finds the statement's terms syntactically.
  haveI := X.property.1
  haveI := Z.property.1
  haveI := T.property.1
  haveI := smooth_prod X.obj Z.obj
  have : IsClosedImmersion e.hom.left := ‹_›
  have := isClosedImmersion_baseSection (X := X) e
  let s := baseSection (X := X.obj) e.hom
  have : IsClosedImmersion s.left := this
  let ι := (IsHolonomicDModule (X := X.obj)).ι
  let Φ := ι ⋙ pushforwardDModule s
  let K := ι ⋙ (externalProduct X.obj Z.obj).flip.obj
    ((pushforwardDModule e.hom).obj (structureModule T.obj))
  let R : Set Z.obj.left := Set.range e.hom.left
  have hR : IsClosed R := e.hom.left.isClosedEmbedding.isClosed_range
  have hrange : ∀ x, (prod.snd : X.obj ⨯ Z.obj ⟶ Z.obj).left x ∈ R → x ∈ Set.range s.left := by
    rintro x ⟨t, ht⟩
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_baseSection (X := X) e) x t ht.symm
    exact ⟨z, hz⟩
  have hess : ∀ N, Φ.essImage (K.obj N) := fun N => by
    have hE : IsHolonomicDModule ((pushforwardDModule e.hom).obj (structureModule T.obj)) :=
      isHolonomicDModule_pushforward e isHolonomicDModule_structureModule
    have hK : IsHolonomicDModule (K.obj N) :=
      isHolonomicDModule_externalProduct (smooth_prod X.obj Z.obj) N.property hE
    have h0 : IsZeroOn (K.obj N)
        ⟨(Set.range s.left)ᶜ, s.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ := by
      refine isZeroOn_externalProduct isClosed_univ hR (fun V hV => ?_) (fun V hV => ?_) _ ?_
      · rw [show V = ⊥ from Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx =>
          Set.disjoint_left.1 hV hx (Set.mem_univ x))]
        exact fun W hW => subsingleton_of_forall_eq (0 : DSections N.obj W) fun m =>
          dSections_ext_nhds fun z hz => (Set.notMem_empty z (hW hz)).elim
      · refine (isZeroOn_pushforwardDModule_iff e.hom _).2 ?_
        exact fun W hW => subsingleton_of_forall_eq (0 : DSections _ W) fun m =>
          dSections_ext_nhds fun z hz => (Set.disjoint_left.1 hV (hW hz) ⟨z, rfl⟩).elim
      · exact Set.disjoint_left.2 fun x hx hx' => hx (hrange x hx'.2)
    obtain ⟨N₀, -, ⟨i⟩⟩ := exists_iso_pushforwardDModule_of_isZeroOn s hK.isQuasicoherent h0
    obtain ⟨N₁, hN₁, ⟨i'⟩⟩ := exists_isHolonomic_iso_embeddingImage s hK ⟨N₀, ⟨i⟩⟩
    exact ⟨⟨N₁, hN₁⟩, ⟨i'⟩⟩
  have : Φ.Faithful := ⟨fun {A B} a b h => ObjectProperty.hom_ext _
    ((bijective_map_pushforwardDModule s A.obj B.obj).1 h)⟩
  have : Φ.Full := ⟨fun {A B} a => ⟨ObjectProperty.homMk
    ((bijective_map_pushforwardDModule s A.obj B.obj).2 a).choose,
      ((bijective_map_pushforwardDModule s A.obj B.obj).2 a).choose_spec⟩⟩
  obtain ⟨G, ⟨σ⟩⟩ := exists_lift_of_essImage Φ K hess
  obtain ⟨n, hne, hns⟩ := exists_dimension_baseSection (X := X) e
  obtain ⟨de⟩ := nonempty_closedPullback_pushforward_iso e _ hne
  obtain ⟨ds⟩ := nonempty_closedPullback_pushforward_iso (varietyBaseSection (X := X) e) _ hns
  obtain ⟨sp⟩ := nonempty_homology_sectionPullback_iso (X := X.obj) e.hom _ n
  let L := singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ (-(n : ℤ))
  let F := Functor.curry.obj ((modulePullback (𝟙 X.obj)).prod
    (modulePullback (toBaseHom : X.obj ⟶ T.obj)) ⋙ tensorModules X.obj)
  let η : ι ⋙ F.flip.obj (structureModule T.obj) ≅ ι :=
    Functor.isoWhiskerLeft ι
      (curryProdFlipObjIso _ _ (tensorModules X.obj) _ ≪≫
        Functor.isoWhiskerLeft _ ((tensorFunctor X.obj).flip.mapIso
          (transferPullbackEvalIso (toBaseHom : X.obj ⟶ T.obj)) ≪≫ tensorFunctorUnit.symm) ≪≫
        Functor.rightUnitor _ ≪≫ transferPullbackIdIso X.obj) ≪≫ Functor.rightUnitor _
  let de' : (homologyFunctor _ (-(n : ℤ))).obj
      ((derivedInverseImage e.hom).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule e.hom).obj (structureModule T.obj)))) ≅ structureModule T.obj :=
    de.app ⟨structureModule T.obj, isHolonomicDModule_structureModule⟩
  let γ : G ⋙ ι ≅ ι := isoOfSections ι (pushforwardDModule s)
    ((externalProduct X.obj Z.obj).flip.obj _) L G ds σ
    (sp ≪≫ F.flip.mapIso de') η
  exact ⟨σ.symm ≪≫ (Functor.associator G ι (pushforwardDModule s)).symm ≪≫
    Functor.isoWhiskerRight γ (pushforwardDModule s)⟩

omit [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

private theorem nonempty_basePoint_iso_of_eq {A B R : Over (Spec (CommRingCat.of k))}
    [sA : Smooth A.hom] [sB : Smooth B.hom] [sR : Smooth R.hom] [IsIso R.hom]
    (X Z T : SmoothVariety k)
    (hA : A = X.obj) (hB : B = Z.obj) (hR : R = T.obj) (e : R ⟶ B) [IsClosedImmersion e.left]
    (eV : T ⟶ Z) (he : HEq e eV.hom) :
    haveI := smooth_prod A B
    Nonempty ((IsHolonomicDModule (X := A)).ι ⋙
        (externalProduct A B).flip.obj ((pushforwardDModule e).obj (structureModule R)) ≅
      (IsHolonomicDModule (X := A)).ι ⋙ pushforwardDModule (baseSection e)) := by
  subst hA hB hR
  cases eq_of_heq he
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have : IsClosedImmersion (toSchemeHom eV) := ‹IsClosedImmersion eV.hom.left›
  obtain rfl : sA = X.property.1 := rfl
  obtain rfl : sB = Z.property.1 := rfl
  obtain rfl : sR = T.property.1 := rfl
  exact nonempty_externalProduct_pointPushforward_iso (X := X) eV

/-- **`N ⊠ e_* O = s_* N`** for schemes smooth, separated and of finite type over the base. -/
theorem nonempty_externalProduct_basePoint_iso {A B R : Over (Spec (CommRingCat.of k))}
    [Smooth A.hom] [Smooth B.hom] [Smooth R.hom] (hA : smoothSeparated k A)
    (hB : smoothSeparated k B) (hR : smoothSeparated k R) [IsIso R.hom] (e : R ⟶ B)
    [IsClosedImmersion e.left] :
    haveI := smooth_prod A B
    Nonempty ((IsHolonomicDModule (X := A)).ι ⋙
        (externalProduct A B).flip.obj ((pushforwardDModule e).obj (structureModule R)) ≅
      (IsHolonomicDModule (X := A)).ι ⋙ pushforwardDModule (baseSection e)) :=
  nonempty_basePoint_iso_of_eq (A := A) (B := B) (R := R) ⟨A, hA⟩ ⟨B, hB⟩ ⟨R, hR⟩ rfl rfl rfl e
    (ObjectProperty.homMk e) HEq.rfl

end SatakePackage.LanglandsSatake

end
