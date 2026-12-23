import Canon.LanglandsSatake.SupportedSections
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedSupport
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage

/-!
# Derived sections with support are the colocalisation of restriction

For a closed `Z` with open complement `D` the map `RΓ_Z N ⟶ N` has values vanishing on `D` and is
universal among maps from complexes vanishing there, so `RΓ_Z N ⟶ N ⟶ Rj_* j^* N` is
distinguished. The proof computes with a K-injective resolution by injectives: its restriction is
again K-injective and the restriction maps of injectives are surjective.

## Main definitions

* `LanglandsSatake.derivedSupportedSectionsι`: the map `RΓ_Z ⟶ 𝟭`.

## Main results

* `LanglandsSatake.supportOutside_derivedSupportedSections`
* `LanglandsSatake.bijective_comp_derivedSupportedSectionsι`
* `LanglandsSatake.exists_distTriang_derivedSupportedSections`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Opposite ClassicalLanglands

namespace SatakePackage.CategoryTheory

/-- Maps from `A` factor uniquely through the first map of a triangle if `A` and `A⟦1⟧` have no
non-zero map to the third object. -/
theorem bijective_comp_mor₁_of_subsingleton {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T : Triangle C) (hT : T ∈ distTriang C) {A : C} (h₀ : Subsingleton (A ⟶ T.obj₃))
    (h₁ : Subsingleton (A⟦(1 : ℤ)⟧ ⟶ T.obj₃)) :
    Function.Bijective fun a : A ⟶ T.obj₁ => a ≫ T.mor₁ := by
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun a => ?_⟩
  · obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (a - b)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hab))
    rw [hl, show l = 0 from ((shiftEquiv C (1 : ℤ)).toAdjunction.homEquiv A _).symm.injective
      (h₁.elim _ _)]
    exact zero_comp
  · obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ hT a (h₀.elim _ _)
    exact ⟨l, hl.symm⟩

section Identity

variable {C : Type*} [Category* C] [Preadditive C] {F : C ⥤ C} [F.Additive] (α : F ⟶ 𝟭 C)

/-- A map from an endofunctor to the identity, on complexes. -/
private def complexToId (K : CochainComplex C ℤ) : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ K where
  f n := α.app (K.X n)
  comm' i j _ := (α.naturality (K.d i j)).symm

/-- A map from an endofunctor to the identity, on homotopy categories. -/
private def homotopyToId : F.mapHomotopyCategory (.up ℤ) ⟶ 𝟭 (HomotopyCategory C (.up ℤ)) where
  app K := (HomotopyCategory.quotient _ (.up ℤ)).map (complexToId α K.as)
  naturality := by
    rintro ⟨K⟩ ⟨L⟩ ⟨f⟩
    change (HomotopyCategory.quotient _ _).map ((F.mapHomologicalComplex _).map f) ≫
        (HomotopyCategory.quotient _ _).map (complexToId α L) =
      (HomotopyCategory.quotient _ _).map (complexToId α K) ≫ (HomotopyCategory.quotient _ _).map f
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (HomologicalComplex.hom_ext _ _ fun n => α.naturality (f.f n))

end Identity

/-- For an adjunction `Q ⊣ R` and a map `β` from an endofunctor to the identity, the map of
`R ⋙ G ⋙ Q` to the identity is `Q.map β` at an object whose unit is invertible. -/
private theorem exists_iso_comp_whisker_counit {H D : Type*} [Category* H] [Category* D] {Q : H ⥤ D}
    {R : D ⥤ H} (adj : Q ⊣ R) {G : H ⥤ H} (β : G ⟶ 𝟭 H) {K A : H} (hK : IsIso (adj.unit.app K))
    {φ : A ⟶ K} (hA : G.obj K = A) (hφ : HEq (β.app K) φ) :
    ∃ e : Q.obj A ≅ (R ⋙ G ⋙ Q).obj (Q.obj K),
      e.hom ≫ (Functor.whiskerLeft R (Functor.whiskerRight β Q ≫ (Functor.leftUnitor Q).hom) ≫
        adj.counit).app (Q.obj K) = Q.map φ := by
  subst hA
  cases hφ
  refine ⟨Q.mapIso (G.mapIso (asIso (adj.unit.app K))), ?_⟩
  change Q.map (G.map (adj.unit.app K)) ≫ (Q.map (β.app _) ≫ 𝟙 _) ≫ adj.counit.app _ = _
  rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, β.naturality, Functor.map_comp,
    Category.assoc]
  exact (congrArg (_ ≫ ·) (adj.left_triangle_components K)).trans (Category.comp_id _)

end SatakePackage.CategoryTheory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {T : TopCat.{u}} (Z : Closeds T) (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})

variable {Z R} in
/-- The sections supported in `Z` vanish in the extension from the complement. -/
theorem supportedSectionsι_comp_extendFromOpenUnit (M : SheafOfModules.{u} R) :
    (supportedSectionsι Z).app M ≫ (extendFromOpenUnit Z.compl R).app M = 0 := by
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun s => ?_
  have h := congrArg (resHom M (show Z.compl ⊓ U.unop ≤ openAway Z U.unop from
    le_inf inf_le_right inf_le_left)) s.2
  exact ((resHom_resHom M _ (openAway_le Z U.unop) s.1).symm.trans h).trans (map_zero _)

variable {Z R} in
/-- The sections supported in `Z` are the kernel of the map to the extension from the
complement. -/
def supportedSectionsIsKernel (M : SheafOfModules.{u} R) :
    IsLimit (KernelFork.ofι ((supportedSectionsι Z).app M)
      (supportedSectionsι_comp_extendFromOpenUnit M)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {N} φ hφ => homOfApp (N := supportedSheaf Z M)
      (fun U => AddMonoidHom.mk' (fun x : N.val.obj (op U) => ⟨φ.val.app (op U) x, by
          have h := congrArg (fun q : N ⟶ _ => q.val.app (op U) x) hφ
          change resHom M (inf_le_right : Z.compl ⊓ U ≤ U) (φ.val.app (op U) x) = 0 at h
          have h' := congrArg (resHom M (show openAway Z U ≤ Z.compl ⊓ U from
            le_inf inf_le_right inf_le_left)) h
          exact ((resHom_resHom M _ _ _).symm.trans h').trans (map_zero _)⟩)
        fun x y => Subtype.ext (map_add (φ.val.app (op U)).hom x y))
      (fun h x => Subtype.ext (PresheafOfModules.naturality_apply φ.val (homOfLE h).op x))
      fun U r x => Subtype.ext ((φ.val.app (op U)).hom.map_smul r x))
    (fun _ _ => rfl)
    fun φ hφ m hm => SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext <| LinearMap.ext fun x =>
        Subtype.ext (congrArg (fun q : _ ⟶ M => q.val.app U x) hm)

variable {Z R} in
/-- The map to the extension from the complement, and so the kernel, through the adjunction. -/
theorem supportedSectionsι_comp_unit (M : SheafOfModules.{u} R) :
    (supportedSectionsι Z).app M ≫ (restrictModulesAdjunction Z.compl R).unit.app M = 0 := by
  rw [(Iso.eq_comp_inv ((restrictDirectImageIso Z.compl R).app M)).2
      (restrictModulesAdjunction_unit_comp Z.compl R M), ← Category.assoc,
    supportedSectionsι_comp_extendFromOpenUnit, zero_comp]

variable {Z R} in
/-- The sections supported in `Z` are the kernel of the unit of restriction to the complement. -/
def supportedSectionsIsKernelUnit (M : SheafOfModules.{u} R) :
    IsLimit (KernelFork.ofι ((supportedSectionsι Z).app M) (supportedSectionsι_comp_unit M)) :=
  isKernelOfComp (f := (restrictModulesAdjunction Z.compl R).unit.app M)
    ((restrictDirectImageIso Z.compl R).app M).hom _ (supportedSectionsIsKernel M)
    (supportedSectionsι_comp_unit M) (restrictModulesAdjunction_unit_comp Z.compl R M)

/-- The inclusion of the supported sections of a complex. -/
abbrev supportedComplexι (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    ((supportedSections Z R).mapHomologicalComplex (.up ℤ)).obj K ⟶ K :=
  CategoryTheory.complexToId (supportedSectionsι Z) K

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- The map `RΓ_Z ⟶ 𝟭`. -/
def derivedSupportedSectionsι : derivedSupportedSections Z R ⟶ 𝟭 _ :=
  haveI := isLeftAdjoint_Qh_sheafOfModules R
  Functor.whiskerLeft DerivedCategory.Qh.rightAdjoint
      (Functor.whiskerRight (CategoryTheory.homotopyToId (supportedSectionsι Z)) DerivedCategory.Qh
          ≫
        (Functor.leftUnitor _).hom) ≫
    (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := SheafOfModules.{u} R))).counit

/-- On a K-injective complex the map `RΓ_Z ⟶ 𝟭` is the inclusion of the supported sections. -/
theorem derivedSupportedSectionsι_app_Qh (I : CochainComplex (SheafOfModules.{u} R) ℤ)
    [I.IsKInjective] :
    ∃ e : DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient _ (.up ℤ)).obj
          (((supportedSections Z R).mapHomologicalComplex (.up ℤ)).obj I)) ≅
        (derivedSupportedSections Z R).obj
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (.up ℤ)).obj I)),
      e.hom ≫ (derivedSupportedSectionsι Z R).app _ =
        DerivedCategory.Qh.map
          ((HomotopyCategory.quotient _ (.up ℤ)).map (supportedComplexι Z R I)) := by
  have := isLeftAdjoint_Qh_sheafOfModules R
  exact CategoryTheory.exists_iso_comp_whisker_counit
    (Adjunction.ofIsLeftAdjoint (DerivedCategory.Qh (C := SheafOfModules.{u} R)))
    (CategoryTheory.homotopyToId (supportedSectionsι Z)) (DerivedCategory.isIso_unit_of_isKInjective
        I) rfl HEq.rfl

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing Z.compl R))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing Z.compl R))] in
/-- The restriction of the inclusion of supported sections to the complement has source zero. -/
theorem isZero_restrictModules_supportedSections (M : SheafOfModules.{u} R) :
    IsZero ((restrictModules Z.compl R).obj ((supportedSections Z R).obj M)) := by
  let η := (restrictModulesAdjunction Z.compl R).unit.app M
  have : IsIso ((restrictModules Z.compl R).map η ≫
      (restrictModulesAdjunction Z.compl R).counit.app _) := by
    erw [(restrictModulesAdjunction Z.compl R).left_triangle_components M]
    exact inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ((restrictModules Z.compl R).map η) :=
    IsIso.of_isIso_comp_right _ ((restrictModulesAdjunction Z.compl R).counit.app _)
  exact (isZero_kernel_of_mono ((restrictModules Z.compl R).map η)).of_iso
    ((restrictModules Z.compl R).mapIso ((supportedSectionsIsKernelUnit M).conePointUniqueUpToIso
      (kernelIsKernel η)) ≪≫ PreservesKernel.iso (restrictModules Z.compl R) η)

/-- **`RΓ_Z N` vanishes off `Z`.** -/
theorem supportOutside_derivedSupportedSections (N : DerivedCategory (SheafOfModules.{u} R)) :
    supportOutside Z.compl R ((derivedSupportedSections Z R).obj N) := by
  have := isLeftAdjoint_Qh_sheafOfModules R
  let F := restrictModules Z.compl R
  let K := (supportedSections Z R).mapHomotopyCategory (.up ℤ) |>.obj
    (DerivedCategory.Qh.rightAdjoint.obj N)
  refine IsZero.of_iso ?_ (F.mapDerivedCategory.mapIso
    ((DerivedCategory.quotientCompQhIso _).app K.as) ≪≫ F.mapDerivedCategoryFactors.app K.as)
  exact DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _
    fun n => (isZero_restrictModules_supportedSections Z R _).eq_of_src _ _))

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing Z.compl R))] in
/-- The restriction map from an injective module to the direct image from the complement is
surjective. -/
theorem epi_unit_of_isFlasqueModule {M : SheafOfModules.{u} R} (hM : IsFlasqueModule M) :
    Epi ((restrictModulesAdjunction Z.compl R).unit.app M) := by
  suffices Epi ((extendFromOpenUnit Z.compl R).app M) by
    rw [(Iso.eq_comp_inv ((restrictDirectImageIso Z.compl R).app M)).2
      (restrictModulesAdjunction_unit_comp Z.compl R M)]
    exact epi_comp _ _
  refine (SheafOfModules.forget R).epi_of_epi_map (PresheafOfModules.epi_of_surjective ?_)
  exact fun W => hM (inf_le_right : Z.compl ⊓ W.unop ≤ W.unop)

variable {Z R}

/-- **Universality of `RΓ_Z N ⟶ N`** among maps from complexes vanishing off `Z`. -/
theorem bijective_comp_derivedSupportedSectionsι {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : supportOutside Z.compl R A) (N : DerivedCategory (SheafOfModules.{u} R)) :
    Function.Bijective fun a : A ⟶ (derivedSupportedSections Z R).obj N =>
      a ≫ (derivedSupportedSectionsι Z R).app N := by
  have := isLeftAdjoint_Qh_sheafOfModules R
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨Res, η, hRes⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
  let C₀ := DerivedCategory.Q.objPreimage N
  obtain ⟨-, hq, hI, hI'⟩ := hRes C₀
  let I := Res.obj C₀
  have : I.IsKInjective := hI
  have : QuasiIso (η.app C₀) := hq
  let eN : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (.up ℤ)).obj I) ≅ N :=
    (DerivedCategory.quotientCompQhIso _).app I ≪≫
      (asIso (DerivedCategory.Q.map (η.app C₀))).symm ≪≫ DerivedCategory.Q.objObjPreimageIso N
  obtain ⟨e, he⟩ := derivedSupportedSectionsι_app_Qh Z R I
  let F := restrictModules Z.compl R
  let G := directImageModules Z.compl R
  let I' : CochainComplex (SheafOfModules.{u} (restrictSheafRing Z.compl R)) ℤ :=
    (F.mapHomologicalComplex (.up ℤ)).obj I
  have : I'.IsKInjective := isKInjective_restrictModules Z.compl R I
  let g : I ⟶ (G.mapHomologicalComplex (.up ℤ)).obj I' :=
    { f := fun n => (restrictModulesAdjunction Z.compl R).unit.app (I.X n)
      comm' := fun i j _ => ((restrictModulesAdjunction Z.compl R).unit.naturality (I.d i j)).symm }
  let S := ShortComplex.mk (supportedComplexι Z R I) g
    (HomologicalComplex.hom_ext _ _ fun n => supportedSectionsι_comp_unit (I.X n))
  have hS : S.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact S fun n =>
    { exact := ShortComplex.exact_of_f_is_kernel _ (supportedSectionsIsKernelUnit (I.X n))
      mono_f := Fork.IsLimit.mono (supportedSectionsIsKernelUnit (I.X n))
      epi_g := epi_unit_of_isFlasqueModule Z R fun _ _ h =>
        have := hI' n
        AlgebraicGeometry.Scheme.Modules.surjective_map_of_injective (I.X n) (homOfLE h) }
  obtain ⟨J, adjJ, -, -⟩ := exists_derived_restrictModules_adjunction Z.compl R
  obtain ⟨eJ⟩ := (restrictModulesAdjunction Z.compl R).nonempty_obj_Q_iso_of_isKInjective adjJ I'
  have hsub (B : DerivedCategory (SheafOfModules.{u} R)) (hB : supportOutside Z.compl R B) :
      Subsingleton (B ⟶ DerivedCategory.Q.obj S.X₃) :=
    have := adjJ.subsingleton_hom_of_isZero_obj hB (DerivedCategory.Q.obj I')
    ⟨fun a b => (cancel_mono eJ.inv).1 (Subsingleton.elim _ _)⟩
  have hbij := CategoryTheory.bijective_comp_mor₁_of_subsingleton _
    (DerivedCategory.triangleOfSES_distinguished hS) (hsub A hA)
    (hsub _ (((shiftFunctor _ (1 : ℤ)).map_isZero hA).of_iso
      ((F.mapDerivedCategory.commShiftIso (1 : ℤ)).app A)))
  let q := DerivedCategory.quotientCompQhIso (SheafOfModules.{u} R)
  let u' := (q.app S.X₁).symm ≪≫ e ≪≫ (derivedSupportedSections Z R).mapIso eN
  have hu : u'.hom ≫ (derivedSupportedSectionsι Z R).app N =
      DerivedCategory.Q.map (supportedComplexι Z R I) ≫ (q.app I).inv ≫ eN.hom := by
    simp only [u', Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [(derivedSupportedSectionsι Z R).naturality, ← Category.assoc e.hom, he]
    exact (q.inv.naturality_assoc _ _).symm
  have key : (fun a : A ⟶ (derivedSupportedSections Z R).obj N =>
      a ≫ (derivedSupportedSectionsι Z R).app N) =
      ((Iso.refl A).homCongr ((q.app I).symm ≪≫ eN) ∘
        fun a : A ⟶ DerivedCategory.Q.obj S.X₁ => a ≫ DerivedCategory.Q.map S.f) ∘
        ((Iso.refl A).homCongr u').symm := funext fun a => by
    have h₁ : a = (((Iso.refl A).homCongr u').symm a) ≫ u'.hom := by
      simp [Iso.homCongr]
    conv_lhs => rw [h₁, Category.assoc, hu]
    simp [Iso.homCongr, S]
  rw [key]
  exact ((Equiv.bijective _).comp hbij).comp (Equiv.bijective _)

/-- **The triangle `RΓ_Z N ⟶ N ⟶ Rj_* j^* N`.** -/
theorem exists_distTriang_derivedSupportedSections
    {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing Z.compl R)) ⥤
      DerivedCategory (SheafOfModules.{u} R)}
    (adj : (restrictModules Z.compl R).mapDerivedCategory ⊣ J) [IsIso adj.counit]
    (N : DerivedCategory (SheafOfModules.{u} R)) :
    ∃ δ : J.obj ((restrictModules Z.compl R).mapDerivedCategory.obj N) ⟶
        ((derivedSupportedSections Z R).obj N)⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedSupportedSectionsι Z R).app N) (adj.unit.app N) δ ∈
        distTriang (DerivedCategory (SheafOfModules.{u} R)) := by
  obtain ⟨Γ, τ, hΓ⟩ := adj.exists_colocalisation
  obtain ⟨hz, ⟨h, hT⟩, hbij⟩ := hΓ N
  have hA := supportOutside_derivedSupportedSections Z R N
  obtain ⟨v, hv⟩ := (hbij _ hA).2 ((derivedSupportedSectionsι Z R).app N)
  obtain ⟨w, hw⟩ := (bijective_comp_derivedSupportedSectionsι hz N).2 (τ.app N)
  dsimp at hv hw
  have hwv : w ≫ v = 𝟙 _ := (hbij _ hz).1 (by simp [hv, hw])
  have hvw : v ≫ w = 𝟙 _ :=
    (bijective_comp_derivedSupportedSectionsι hA N).1 (by simp [hv, hw])
  let e : Γ.obj N ≅ (derivedSupportedSections Z R).obj N := ⟨w, v, hwv, hvw⟩
  refine ⟨h ≫ (shiftFunctor _ (1 : ℤ)).map e.hom,
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e.symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans hv.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (h ≫ (shiftFunctor _ (1 : ℤ)).map e.hom) ≫ (shiftFunctor _ (1 : ℤ)).map e.inv =
      𝟙 _ ≫ h
    rw [Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

end SatakePackage.LanglandsSatake

end
