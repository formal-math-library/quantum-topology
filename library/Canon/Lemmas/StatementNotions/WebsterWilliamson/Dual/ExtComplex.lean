import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.CocycleMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.HomComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Target

/-!
# The sheaves `Ext^j(K, L)` are the cohomology sheaves of the complex `RHom(K, L)`

The complex `RHom(K, L)` of two complexes of sheaves is the complex of the sheaves of maps from `K`
to a complex of injective sheaves that is isomorphic to `L` in the derived category.

## Main results

* `WebsterWilliamson.nonempty_extSheaf_iso_homology`: the sheaves `Ext^j` are the cohomology sheaves
  of this complex.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex DerivedCategory

noncomputable section

namespace WebsterWilliamson

/-- Let the cocycles of degree `j` of a complex of presheaves map onto a presheaf, with the
coboundaries as kernel. Then this presheaf is the cohomology in degree `j`. -/
theorem nonempty_presheaf_homology_iso {C : Type*} [Category* C] {R : Type*} [Ring R]
    (H : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ) {P : Cᵒᵖ ⥤ ModuleCat.{0} R} {i j k : ℤ}
    (hi : i + 1 = j) (hk : j + 1 = k)
    (φ : ∀ X, LinearMap.ker ((H.d j k).app X).hom →ₗ[R] P.obj X)
    (hφ : ∀ {X Y} (f : X ⟶ Y) x y, (H.X j).map f x.1 = y.1 → φ Y y = P.map f (φ X x))
    (h₁ : ∀ X, Function.Surjective (φ X))
    (h₂ : ∀ X x, φ X x = 0 ↔ ∃ y, (H.d i j).app X y = x.1) : Nonempty (H.homology j ≅ P) := by
  let π : H.cycles j ⟶ P :=
    { app X := ModuleCat.ofHom (φ X ∘ₗ ((H.iCycles j).app X).hom.codRestrict _ fun c ↦
        congr($(H.iCycles_d j k).app X c))
      naturality X Y f := by
        ext c
        exact hφ f _ _ congr($((H.iCycles j).naturality f) c).symm }
  have hj : (ComplexShape.up ℤ).prev j = i := by simp [← hi]
  have hj' : (ComplexShape.up ℤ).next j = k := by simp [← hk]
  have h₃ (X : Cᵒᵖ) : Function.Injective ((H.iCycles j).app X) :=
    (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance X)
  have h₄ (X : Cᵒᵖ) := (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_of_f_is_kernel
    (.mk _ _ (H.iCycles_d j k)) (H.cyclesIsKernel j k hj')).map ((evaluation _ _).obj X))
  have h₅ : Epi π := (NatTrans.epi_iff_epi_app _).2 fun X ↦ (ModuleCat.epi_iff_surjective _).2
    fun p ↦ by
      obtain ⟨x, rfl⟩ := h₁ X p
      obtain ⟨c, hc⟩ := h₄ X x.1 x.2
      exact ⟨c, congrArg (φ X) (Subtype.ext hc)⟩
  have w : H.toCycles i j ≫ π = 0 := by
    ext X y
    exact (h₂ X _).2 ⟨y, congr($(H.toCycles_i i j).app X y).symm⟩
  have h₆ : (ShortComplex.mk _ _ w).Exact :=
    exact_of_evaluation fun X ↦ (ShortComplex.moduleCat_exact_iff _).2 fun c hc ↦ by
      obtain ⟨y, hy⟩ := (h₂ X _).1 hc
      exact ⟨y, h₃ X (congr($(H.toCycles_i i j).app X y).trans hy)⟩
  exact ⟨(H.homologyIsCokernel i j hj).coconePointUniqueUpToIso h₆.gIsCokernel⟩

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R]

section

variable {K K' L L' : Sheaf J (ModuleCat.{0} R)} {X Y : C}

theorem restrictedMapsEquiv_comp (ψ : ((extendedRestriction J R).obj X).obj K ⟶ L) (φ : L ⟶ L') :
    restrictedMapsEquiv X K L' (ψ ≫ φ) =
      restrictedMapsEquiv X K L ψ ≫ Functor.whiskerLeft (Over.forget X).op φ.hom :=
  NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    (restrictedApp_restrictedMapsEquiv (ψ ≫ φ) Y.unop.hom s).trans
      (congrArg (φ.hom.app _) (restrictedApp_restrictedMapsEquiv ψ Y.unop.hom s).symm)))

theorem restrictedMapsEquiv_map_comp (φ : K ⟶ K')
    (ψ : ((extendedRestriction J R).obj X).obj K' ⟶ L) :
    restrictedMapsEquiv X K L (((extendedRestriction J R).obj X).map φ ≫ ψ) =
      Functor.whiskerLeft (Over.forget X).op φ.hom ≫ restrictedMapsEquiv X K' L ψ :=
  NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    restrictedApp_extendedRestriction_map φ ψ Y.unop.hom s))

theorem restrictedMapsEquiv_map_app_comp (f : X ⟶ Y)
    (ψ : ((extendedRestriction J R).obj Y).obj K ⟶ L) :
    restrictedMapsEquiv X K L (((extendedRestriction J R).map f).app K ≫ ψ) =
      Functor.whiskerLeft (Over.map f).op (restrictedMapsEquiv Y K L ψ) :=
  NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    restrictedApp_extendedRestriction_map_app f ψ Z.unop.hom s))

end

section

variable {K L : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} {n m : ℤ}

variable (J R) in
/-- The restriction of complexes to an object `X`, extended by zero. -/
abbrev extendedComplex (X : C) : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ ⥤
    CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ :=
  ((extendedRestriction J R).obj X).mapHomologicalComplex _

/-- The cochains between the restrictions to `X` are those from the restriction of `K`, extended by
zero, to `L`. -/
def cochainEquiv (X : C) : Cochain ((extendedComplex J R X).obj K) L n ≃ₗ[R]
    Cochain (restrictedComplex K X) (restrictedComplex L X) n :=
  LinearEquiv.piCongrRight fun T ↦ restrictedMapsEquiv X (K.X T.p) (L.X T.q)

theorem cochainEquiv_δ {X : C} (z : Cochain ((extendedComplex J R X).obj K) L n) :
    cochainEquiv X (δ n m z) = δ n m (cochainEquiv X z) := by
  by_cases h : n + 1 = m
  · ext p q hpq : 1
    rw [δ_v n m h _ p q hpq _ _ rfl rfl]
    let e := restrictedMapsEquiv X (K.X p) (L.X q)
    refine (congrArg e (δ_v n m h z p q hpq _ _ rfl rfl)).trans ((e.map_add _ _).trans
      (congrArg₂ (· + ·) (restrictedMapsEquiv_comp _ _) ?_))
    rcases Int.units_eq_one_or m.negOnePow with h | h
    · rw [h, one_smul, one_smul]
      exact restrictedMapsEquiv_map_comp _ _
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
      exact (e.map_neg _).trans (congrArg Neg.neg (restrictedMapsEquiv_map_comp _ _))
  · rw [δ_shape n m h, δ_shape n m h, map_zero]

/-- The sections of the complex of sheaves of maps. -/
def sectionEquiv (X : Cᵒᵖ) : ((homPresheaf K L).X n).obj X ≃ₗ[R]
    Cochain ((extendedComplex J R X.unop).obj K) L n :=
  (Shrink.linearEquiv R _).trans (cochainEquiv X.unop).symm

theorem sectionEquiv_d (X : Cᵒᵖ) (x : ((homPresheaf K L).X n).obj X) :
    sectionEquiv X (((homPresheaf K L).d n m).app X x) = δ n m (sectionEquiv X x) := by
  refine (cochainEquiv X.unop).injective (((cochainEquiv X.unop).apply_symm_apply _).trans
    (((Shrink.linearEquiv R _).apply_symm_apply _).trans (Eq.symm ?_)))
  exact (cochainEquiv_δ _).trans (congrArg (δ n m) ((cochainEquiv X.unop).apply_symm_apply _))

theorem sectionEquiv_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ((homPresheaf K L).X n).obj X) :
    sectionEquiv Y (((homPresheaf K L).X n).map f x) = (Cochain.ofHom
      ((NatTrans.mapHomologicalComplex ((extendedRestriction J R).map f.unop) _).app K)).comp
        (sectionEquiv X x) (zero_add n) := by
  refine (cochainEquiv Y.unop).injective (((cochainEquiv Y.unop).apply_symm_apply _).trans
    (((Shrink.linearEquiv R _).apply_symm_apply _).trans (Eq.symm ?_)))
  refine Eq.trans ?_ (congrArg (restrictCochain f.unop)
    ((cochainEquiv X.unop).apply_symm_apply _))
  ext p q hpq : 1
  refine (congrArg (restrictedMapsEquiv Y.unop (K.X p) (L.X q)) ?_).trans
    (restrictedMapsEquiv_map_app_comp f.unop ((sectionEquiv X x).v p q hpq))
  exact (Cochain.zero_cochain_comp_v _ _ _ _ _).trans (congrArg (· ≫ _) (Cochain.ofHom_v _ _))

/-- The cocycles of the complex of sheaves of maps. -/
def kerToCocycle (X : Cᵒᵖ) : LinearMap.ker (((homPresheaf K L).d n (n + 1)).app X).hom →ₗ[R]
    Cocycle ((extendedComplex J R X.unop).obj K) L n where
  toFun x := Cocycle.mk (sectionEquiv X x.1) _ rfl
    ((sectionEquiv_d X x.1).symm.trans ((sectionEquiv X).map_eq_zero_iff.2 x.2))
  map_add' x y := Subtype.ext ((sectionEquiv X).map_add x.1 y.1)
  map_smul' r x := Subtype.ext ((sectionEquiv X).map_smul r x.1)

variable (K L) in
/-- The cohomology sheaves of the complex of sheaves of maps. -/
def homComplexHomologyIso (j : ℤ) :
    (presheafToSheaf J _).obj ((homPresheaf K L).homology j) ≅ (homComplex K L).homology j :=
  ((presheafToSheaf J (ModuleCat.{0} R)).mapHomologicalComplexHomologyIso j).symm.app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso (HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ (asIso (sheafificationAdjunction J _).counit).app ((homComplex K L).X n))
        fun n m _ ↦
          ((sheafificationAdjunction J _).counit.naturality ((homComplex K L).d n m)).symm)

end

variable [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
  {K I : CochainComplex.Plus (Sheaf J (ModuleCat.{0} R))} {j : ℤ}

/-- The map in the derived category that a cocycle of the complex of sheaves of maps defines. -/
def sectionMap (X : Cᵒᵖ) :
    LinearMap.ker (((homPresheaf K.obj I.obj).d j (j + 1)).app X).hom →ₗ[R]
      (((derivedRestriction J R).obj X.unop).obj (Plus.Q.obj K) ⟶ (Plus.Q.obj I)⟦j⟧) :=
  cocycleMap R ∘ₗ kerToCocycle X

theorem sectionMap_map {X Y : Cᵒᵖ} (f : X ⟶ Y)
    {x : LinearMap.ker (((homPresheaf K.obj I.obj).d j (j + 1)).app X).hom}
    {y : LinearMap.ker (((homPresheaf K.obj I.obj).d j (j + 1)).app Y).hom}
    (h : ((homPresheaf K.obj I.obj).X j).map f x.1 = y.1) :
    sectionMap Y y = ((derivedRestriction J R).map f.unop).app _ ≫ sectionMap X x :=
  (congrArg (cocycleMap R) (Subtype.ext ((congrArg (sectionEquiv Y) h.symm).trans
    (sectionEquiv_map f x.1)))).trans (mapDerivedPlus_app_comp_cocycleMap _ _).symm

theorem surjective_sectionMap (hI : ∀ n, Injective (I.obj.X n)) (X : Cᵒᵖ) :
    Function.Surjective (sectionMap (K := K) (I := I) (j := j) X) := by
  refine (surjective_cocycleMap (bijective_map_injective hI _)).comp fun z ↦ ?_
  have hz := (sectionEquiv X).apply_symm_apply z.1
  exact ⟨⟨(sectionEquiv X).symm z.1, (sectionEquiv X).map_eq_zero_iff.1
    ((sectionEquiv_d X _).trans ((congrArg (δ j (j + 1)) hz).trans (z.δ_eq_zero _)))⟩,
      Subtype.ext hz⟩

theorem sectionMap_eq_zero_iff (hI : ∀ n, Injective (I.obj.X n)) {X : Cᵒᵖ}
    {x : LinearMap.ker (((homPresheaf K.obj I.obj).d j (j + 1)).app X).hom} :
    sectionMap X x = 0 ↔ ∃ y, ((homPresheaf K.obj I.obj).d (j - 1) j).app X y = x.1 := by
  refine (cocycleMap_eq_zero_iff (bijective_map_injective hI _)).trans
    ((mem_coboundaries_iff _ (j - 1) (by lia)).trans
      ((sectionEquiv X).surjective.exists.trans (exists_congr fun y ↦ ?_)))
  exact (sectionEquiv_d X y).symm.congr_left.trans (sectionEquiv X).injective.eq_iff

variable [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

theorem nonempty_homology_homPresheaf_iso (hI : ∀ n, Injective (I.obj.X n)) :
    Nonempty ((homPresheaf K.obj I.obj).homology j ≅ ((mapsPresheaf R
      (derivedRestriction J R)).obj ((Plus.Q.obj I)⟦j⟧)).obj (op (Plus.Q.obj K))) :=
  nonempty_presheaf_homology_iso (homPresheaf K.obj I.obj) (i := j - 1) (by lia) rfl
    (fun X ↦ (mapsToEquiv R).toLinearMap ∘ₗ sectionMap X)
      (fun f x y h ↦ (congrArg (mapsToEquiv R) (sectionMap_map f h)).trans
        (map_mapsToEquiv (((derivedRestriction J R).map f.unop).app _) _).symm)
        (fun X ↦ (mapsToEquiv R).surjective.comp (surjective_sectionMap hI X))
          fun X x ↦ (mapsToEquiv R).map_eq_zero_iff.trans (sectionMap_eq_zero_iff hI)

/-- Let `I` be a complex of injective sheaves, and `K` and `I` bounded below. Then `Ext^j(K, I)` is
the cohomology sheaf in degree `j` of the complex `Hom(K, I)` of the sheaves of maps. -/
theorem nonempty_extSheaf_iso_homology (hI : ∀ n, Injective (I.obj.X n)) :
    Nonempty (((extSheaf J R j).obj (op (Plus.Q.obj K))).obj (Plus.Q.obj I) ≅
      (homComplex K.obj I.obj).homology j) := by
  obtain ⟨e⟩ := nonempty_homology_homPresheaf_iso (K := K) (j := j) hI
  exact ⟨(presheafToSheaf J _).mapIso e.symm ≪≫ homComplexHomologyIso K.obj I.obj j⟩

end WebsterWilliamson
