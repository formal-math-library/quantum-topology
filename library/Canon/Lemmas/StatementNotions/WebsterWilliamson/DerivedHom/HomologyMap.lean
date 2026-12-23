import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.MapsComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Target

/-!
# The cohomology of the complex of maps and the derived category

Let `E X` be exact functors that depend on an object `X` of a category, and `K` and `L` complexes
that are bounded below. A cocycle of degree `j` of the complex of the maps from `E X K` to `L`
defines a map from `E X K` to `L⟦j⟧` in the derived category. This gives a map from the cohomology
of the complex, which is natural in `K` and `L`, and an isomorphism if the objects of `L` are
injective.

## Main definitions and results

* `WebsterWilliamson.homologyToMaps`: the map from the cohomology.
* `WebsterWilliamson.isIso_homologyToMaps`: it is an isomorphism for complexes of injective objects.
* `WebsterWilliamson.homologyTransformation`: the map as a transformation of functors of two
  complexes.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex DerivedCategory

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {A : Type*} [Category* A] [Abelian A] {R : Type} [CommRing R]
  [Linear R A] [LocallySmall.{0} A] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]

section

variable {K K' L L' : CochainComplex A ℤ} {i j : ℤ} {X Y : Cᵒᵖ}

/-- The cocycles of the complex of presheaves of maps. -/
def sectionCocycle (X : Cᵒᵖ) : ((mapsComplex R E K L).cycles j).obj X →ₗ[R]
    Cocycle (((complexFamily E).obj X.unop).obj K) L j where
  toFun c := Cocycle.mk (mapsCochain X (((mapsComplex R E K L).iCycles j).app X c)) _ rfl
    ((mapsCochain_d X _).symm.trans ((mapsCochain X).map_eq_zero_iff.2
      congr($((mapsComplex R E K L).iCycles_d j (j + 1)).app X c)))
  map_add' c c' := Subtype.ext ((congrArg (mapsCochain X) (map_add _ c c')).trans (map_add _ _ _))
  map_smul' r c := Subtype.ext ((congrArg (mapsCochain X) (map_smul _ r c)).trans (map_smul _ _ _))

theorem sectionCocycle_map (f : X ⟶ Y) (c : ((mapsComplex R E K L).cycles j).obj X) :
    sectionCocycle Y (((mapsComplex R E K L).cycles j).map f c) =
      (sectionCocycle X c).precomp (((complexFamily E).map f.unop).app K) := by
  refine Subtype.ext ((congrArg (mapsCochain Y)
    congr($(((mapsComplex R E K L).iCycles j).naturality f) c)).trans
      ((mapsCochain_map f _).trans (cochainMap_id_right R _ _)))

theorem sectionCocycle_cyclesMap (a : K' ⟶ K) (b : L ⟶ L')
    (c : ((mapsComplex R E K L).cycles j).obj X) :
    sectionCocycle X ((HomologicalComplex.cyclesMap (mapsComplexMap R E a b) j).app X c) =
      ((sectionCocycle X c).postcomp b).precomp (((complexFamily E).obj X.unop).map a) :=
  Subtype.ext ((congrArg (mapsCochain X)
    congr($(HomologicalComplex.cyclesMap_i (mapsComplexMap R E a b) j).app X c)).trans
      (mapsCochain_mapsComplexMap a b X _))

theorem injective_iCycles (H : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ) (j : ℤ) (X : Cᵒᵖ) :
    Function.Injective ((H.iCycles j).app X) :=
  (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance X)

theorem exists_iCycles_eq {H : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℤ} (h : i + 1 = j)
    (x : (H.X i).obj X) (hx : (H.d i j).app X x = 0) : ∃ c, (H.iCycles i).app X c = x :=
  (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_of_f_is_kernel
    (.mk _ _ (H.iCycles_d i j)) (H.cyclesIsKernel i j (by simp [← h]))).map
      ((evaluation _ _).obj X)) x hx

theorem surjective_sectionCocycle : Function.Surjective
    (sectionCocycle (R := R) (E := E) (K := K) (L := L) (j := j) X) := fun z ↦ by
  have hz := (mapsCochain (R := R) (E := E) X).apply_symm_apply z.1
  obtain ⟨c, hc⟩ := exists_iCycles_eq (H := mapsComplex R E K L) rfl ((mapsCochain X).symm z.1)
    ((mapsCochain X).map_eq_zero_iff.1
      ((mapsCochain_d X _).trans ((congrArg (δ j (j + 1)) hz).trans (z.δ_eq_zero _))))
  exact ⟨c, Subtype.ext ((congrArg (mapsCochain X) hc).trans hz)⟩

/-- The coboundaries are the images of the sections of degree `j - 1`. -/
theorem sectionCocycle_mem_coboundaries_iff (h : i + 1 = j)
    {c : ((mapsComplex R E K L).cycles j).obj X} : sectionCocycle X c ∈ coboundaries _ _ _ ↔
      ∃ y, ((mapsComplex R E K L).toCycles i j).app X y = c := by
  refine (mem_coboundaries_iff _ i h).trans ((mapsCochain X).surjective.exists.trans
    (exists_congr fun y ↦ (mapsCochain_d X y).symm.congr_left.trans ?_))
  refine (mapsCochain X).injective.eq_iff.trans (Iff.trans ?_ (injective_iCycles _ j X).eq_iff)
  exact (congr($((mapsComplex R E K L).toCycles_i i j).app X y)).symm.congr_left

end

/-- A coboundary defines the zero map in the derived category. -/
theorem cocycleMap_eq_zero {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {K : CochainComplex.Plus A} {L : CochainComplex.Plus B} {j : ℤ}
    {R : Type*} [CommRing R] [Linear R B]
    {z : Cocycle ((F.mapHomologicalComplex _).obj K.obj) L.obj j} (hz : z ∈ coboundaries _ _ _) :
    cocycleMap R z = 0 :=
  (congrArg (exactMapsEquiv F K L j R) ((congrArg Qh.map
    ((CohomologyClass.toHom_mk_eq_zero_iff z).2 hz)).trans (Functor.map_zero _ _ _))).trans
      (map_zero _)

variable [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  [HasDerivedCategory A] [LocallySmall.{0} (Plus A)] {K K' L L' : CochainComplex.Plus A} {j : ℤ}

/-- The maps in the derived category that the cocycles of the complex of maps define. -/
def cyclesToMaps (K L : CochainComplex.Plus A) (j : ℤ) : (mapsComplex R E K.obj L.obj).cycles j ⟶
    ((mapsPresheaf R (derivedFamily E)).obj ((Plus.Q.obj L)⟦j⟧)).obj (op (Plus.Q.obj K)) where
  app X := ModuleCat.ofHom ((mapsToEquiv R).toLinearMap ∘ₗ cocycleMap R ∘ₗ sectionCocycle X)
  naturality X Y f := by
    ext c
    refine (congrArg (fun z ↦ mapsToEquiv R (cocycleMap R z)) (sectionCocycle_map f c)).trans ?_
    refine (congrArg (mapsToEquiv R) (mapDerivedPlus_app_comp_cocycleMap _ _).symm).trans ?_
    exact (map_mapsToEquiv (((derivedFamily E).map f.unop).app _) _).symm

theorem toCycles_comp_cyclesToMaps {i : ℤ} (h : i + 1 = j) :
    (mapsComplex R E K.obj L.obj).toCycles i j ≫ cyclesToMaps K L j = 0 := by
  ext X y
  exact (congrArg (mapsToEquiv R) (cocycleMap_eq_zero
    ((sectionCocycle_mem_coboundaries_iff h).2 ⟨y, rfl⟩))).trans (map_zero _)

/-- The map from the cohomology of the complex of maps to the presheaf of maps in the derived
category. -/
def homologyToMaps (K L : CochainComplex.Plus A) (j : ℤ) :
    (mapsComplex R E K.obj L.obj).homology j ⟶
      ((mapsPresheaf R (derivedFamily E)).obj ((Plus.Q.obj L)⟦j⟧)).obj (op (Plus.Q.obj K)) :=
  ((mapsComplex R E K.obj L.obj).sc j).descHomology (cyclesToMaps K L j)
    (toCycles_comp_cyclesToMaps (by simp))

@[reassoc]
theorem homologyπ_comp_homologyToMaps : (mapsComplex R E K.obj L.obj).homologyπ j ≫
    homologyToMaps K L j = cyclesToMaps K L j :=
  ((mapsComplex R E K.obj L.obj).sc j).π_descHomology _ _

/-- The map from the cohomology is natural in both complexes. -/
theorem homologyToMaps_naturality (a : K' ⟶ K) (b : L ⟶ L') :
    HomologicalComplex.homologyMap (mapsComplexMap R E a.hom b.hom) j ≫ homologyToMaps K' L' j =
      homologyToMaps K L j ≫
        ((mapsPresheaf R (derivedFamily E)).obj ((Plus.Q.obj L)⟦j⟧)).map (Plus.Q.map a).op ≫
          ((mapsPresheaf R (derivedFamily E)).map
            ((shiftFunctor _ j).map (Plus.Q.map b))).app _ := by
  rw [← cancel_epi ((mapsComplex R E K.obj L.obj).homologyπ j),
    HomologicalComplex.homologyπ_naturality_assoc, homologyπ_comp_homologyToMaps,
    homologyπ_comp_homologyToMaps_assoc]
  ext X c
  let x := cocycleMap R (sectionCocycle X c)
  let α := ((derivedFamily E).obj X.unop).map (Plus.Q.map a)
  refine (congrArg (fun z ↦ mapsToEquiv R (cocycleMap R z))
    (sectionCocycle_cyclesMap a.hom b.hom c)).trans ?_
  refine (congrArg (mapsToEquiv R) ((map_comp_cocycleMap a _).symm.trans
    (congrArg (α ≫ ·) (cocycleMap_comp_map (sectionCocycle X c) b).symm))).trans ?_
  refine (congrArg (mapsToEquiv R) (Category.assoc α x _).symm).trans ?_
  refine (map_app_mapsToEquiv ((shiftFunctor _ j).map (Plus.Q.map b)) (α ≫ x)).symm.trans ?_
  exact congrArg (((mapsTo R).map ((shiftFunctor _ j).map (Plus.Q.map b))).app _)
    (map_mapsToEquiv α x).symm

/-- The map from the cohomology is an isomorphism, if the maps from `E X K` to `L⟦j⟧` in the derived
category are the maps of complexes up to homotopy. -/
theorem isIso_homologyToMaps (hL : ∀ X, Function.Bijective (Qh.map :
    ((HomotopyCategory.quotient A _).obj (((complexFamily E).obj X).obj K.obj) ⟶
      (HomotopyCategory.quotient A (.up ℤ)).obj (L.obj⟦j⟧)) → _)) :
    IsIso (homologyToMaps (R := R) (E := E) K L j) := by
  let H := mapsComplex R E K.obj L.obj
  have hπ (X : Cᵒᵖ) : Function.Surjective ((H.homologyπ j).app X) :=
    (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app _).1 inferInstance X)
  have h (X : Cᵒᵖ) (c : (H.cycles j).obj X) : (homologyToMaps K L j).app X
      ((H.homologyπ j).app X c) = mapsToEquiv R (cocycleMap R (sectionCocycle X c)) :=
    congr($(homologyπ_comp_homologyToMaps (R := R) (E := E) (K := K) (L := L) (j := j)).app X c)
  have (X : Cᵒᵖ) : IsIso ((homologyToMaps (R := R) (E := E) K L j).app X) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun p ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
      obtain ⟨c, rfl⟩ := hπ X x
      obtain ⟨y, rfl⟩ := (sectionCocycle_mem_coboundaries_iff (i := j - 1) (by lia)).1
        ((cocycleMap_eq_zero_iff (hL _)).1
          ((mapsToEquiv R).map_eq_zero_iff.1 ((h X c).symm.trans hx)))
      exact congr($(H.toCycles_comp_homologyπ (j - 1) j).app X y)
    · obtain ⟨x, rfl⟩ := (mapsToEquiv R).surjective p
      obtain ⟨z, rfl⟩ := surjective_cocycleMap (R := R) (hL _) x
      obtain ⟨c, rfl⟩ := surjective_sectionCocycle (R := R) (X := X) z
      exact ⟨_, h X c⟩
  exact NatIso.isIso_of_isIso_app _

/-- A transformation of functors of two variables, from its values on pairs. -/
def pairTransformation {C₁ C₂ D₁ D₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D₁]
    [Category* D₂] [Category* D] {F : C₁ × C₂ ⥤ D} {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {G : D₂ ⥤ D₁ ⥤ D}
    (f : ∀ X Y, F.obj (X, Y) ⟶ (G.obj (L₂.obj Y)).obj (L₁.obj X))
    (hf : ∀ {X X' Y Y'} (a : X ⟶ X') (b : Y ⟶ Y'),
      F.map (X := (X, Y)) (Y := (X', Y')) (a, b) ≫ f X' Y' =
        f X Y ≫ (G.obj (L₂.obj Y)).map (L₁.map a) ≫ (G.map (L₂.map b)).app _) :
    F ⟶ L₁.prod L₂ ⋙ Functor.uncurry.obj G.flip where
  app P := f P.1 P.2
  naturality _ _ a := hf a.1 a.2

variable (R E) in
/-- The map from the cohomology of the complex of maps to the presheaf of maps in the derived
category, as a transformation of functors of two complexes. -/
def homologyTransformation (j : ℤ) :
    (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ mapsFunctor R E ⋙
        HomologicalComplex.homologyFunctor _ _ j ⟶
      Plus.Q.op.prod Plus.Q ⋙ Functor.uncurry.obj
        (shiftFunctor (Plus A) j ⋙ mapsPresheaf R (derivedFamily E)).flip :=
  pairTransformation (fun K L ↦ homologyToMaps K.unop L j) fun a b ↦ by
    dsimp only [Functor.comp_map, Functor.comp_obj, Functor.op_map]
    exact homologyToMaps_naturality a.unop b

end WebsterWilliamson
