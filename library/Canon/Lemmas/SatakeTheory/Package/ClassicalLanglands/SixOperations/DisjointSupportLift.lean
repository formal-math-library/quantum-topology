import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SupportedQuasiIso
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ClopenSummand

/-!
# Maps out of a complex with zero differential on a disjoint cover

Let a space be covered by finitely many disjoint opens, let `K` be a complex of sheaves of modules
with zero differential and `J` a K-injective one, such that on each open both `K` and the homology
of `J` are concentrated in one degree and are isomorphic there. Then there is a quasi-isomorphism
`K ⟶ J`: on each open the isomorphism is a map in the derived category into `J`, hence one of
complexes, and their sum is invertible in homology on all stalks.

## Main results

* `LanglandsStatement.exists_hom_single_of_supported`: the map out of one part.
* `LanglandsStatement.exists_quasiIso_of_disjoint_support`: the quasi-isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace SheafOfModules HomologicalComplex

attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder
  ConditionallyCompletePartialOrderInf.toPartialOrder

namespace SatakePackage

/-- A complex whose homology is concentrated in degree `n`, mapped to a K-injective one: the map
comes in homology from one out of that homology placed in degree `n`. -/
theorem CochainComplex.exists_hom_single.{v, w} {C : Type w} [Category.{v} C] [Abelian C]
    {S : C ⥤ C} [S.Additive] [S.PreservesHomology] {J : CochainComplex C ℤ} [J.IsKInjective]
    (i : (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj J ⟶ J) {n : ℤ}
    (h : ∀ j, j ≠ n → IsZero (S.obj (J.homology j))) {A : C} (e : A ≅ S.obj (J.homology n)) :
    ∃ f : (single C (ComplexShape.up ℤ) n).obj A ⟶ J, ∀ j,
      ∃ e' : ((single C (ComplexShape.up ℤ) n).obj A).homology j ≅
        ((S.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology j,
        homologyMap f j = e'.hom ≫ homologyMap i j := by
  let := HasDerivedCategory.standard C
  let G := (S.mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  let eS (j : ℤ) : G.homology j ≅ S.obj (J.homology j) := (J.sc j).mapHomologyIso S
  let H := fun j : ℤ => DerivedCategory.homologyFunctor C j
  let F := fun j : ℤ => DerivedCategory.homologyFunctorFactors C j
  have : (DerivedCategory.Q.obj G).IsGE n := (DerivedCategory.isGE_iff _ n).2 fun i hi =>
    (h i hi.ne).of_iso ((F i).app G ≪≫ eS i)
  have : (DerivedCategory.Q.obj G).IsLE n := (DerivedCategory.isLE_iff _ n).2 fun i hi =>
    (h i hi.ne').of_iso ((F i).app G ≪≫ eS i)
  obtain ⟨Y, ⟨eY⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Q.obj G) n
  let eA : ∀ B, (DerivedCategory.singleFunctor _ n).obj B ≅
      DerivedCategory.Q.obj ((single C (ComplexShape.up ℤ) n).obj B) :=
    fun B => (DerivedCategory.singleFunctorIsoCompQ _ n).app B
  let eh : ∀ B, (H n).obj ((DerivedCategory.singleFunctor _ n).obj B) ≅ B := fun B =>
    (H n).mapIso (eA B) ≪≫ (F n).app _ ≪≫ singleObjHomologySelfIso (ComplexShape.up ℤ) n B
  let u : A ≅ Y := e ≪≫ (eS n).symm ≪≫ ((F n).app G).symm ≪≫ (H n).mapIso eY ≪≫ eh Y
  let ψ : DerivedCategory.Q.obj ((single _ (ComplexShape.up ℤ) n).obj A) ≅
      DerivedCategory.Q.obj G :=
    (eA A).symm ≪≫ (DerivedCategory.singleFunctor _ n).mapIso u ≪≫ eY.symm
  let φ := ψ.hom ≫ DerivedCategory.Q.map i
  let q := DerivedCategory.quotientCompQhIso C
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj ((single _ (ComplexShape.up ℤ) n).obj A)) J).2
      (q.hom.app _ ≫ φ ≫ q.inv.app J)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  have hQ : DerivedCategory.Q.map f = φ := by
    rw [← cancel_epi (q.hom.app _)]
    refine (DerivedCategory.quotientCompQhIso_hom_naturality f).symm.trans ?_
    refine (congrArg (· ≫ q.hom.app J) hg).trans ((Category.assoc _ _ _).trans
      (congrArg (q.hom.app _ ≫ ·) ((Category.assoc _ _ _).trans ?_)))
    exact (congrArg (φ ≫ ·) (q.inv_hom_id_app J)).trans (Category.comp_id φ)
  refine ⟨f, fun j => ⟨((F j).app _).symm ≪≫ (H j).mapIso ψ ≪≫ (F j).app G, ?_⟩⟩
  have h₁ := (F j).hom.naturality f
  have h₂ := (F j).hom.naturality i
  refine (cancel_epi ((F j).hom.app ((single C (ComplexShape.up ℤ) n).obj A))).1 (h₁.symm.trans ?_)
  change (H j).map (DerivedCategory.Q.map f) ≫ (F j).hom.app J =
    (F j).hom.app _ ≫ ((F j).inv.app _ ≫ (H j).map ψ.hom ≫ (F j).hom.app G) ≫ homologyMap i j
  rw [hQ, Functor.map_comp, Category.assoc]
  refine (congrArg ((H j).map ψ.hom ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact ((F j).hom_inv_id_app_assoc _ _).symm.trans (congrArg _ (Category.assoc _ _ _).symm)

end SatakePackage

namespace SatakePackage.LanglandsStatement

open _root_.LanglandsStatement

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {K J : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- If over an open `U` the homology of a K-injective complex `J` is concentrated in degree `n`,
then a sheaf isomorphic to the part of `H^n J` supported in `U` maps to `J` in degree `n`,
invertibly in homology on the stalks in `U`. -/
theorem exists_hom_single_of_supported [J.IsKInjective] (U : Opens T) (n : ℤ)
    (hJ : ∀ j, j ≠ n → IsZero (sectionsSupportedIn (J.homology j) U))
    {A : SheafOfModules.{u} R} (e : A ≅ sectionsSupportedIn (J.homology n) U) :
    ∃ f : (single _ (ComplexShape.up ℤ) n).obj A ⟶ J,
      ∀ j, ∀ x ∈ U, IsIso ((stalkAb R x).map (homologyMap f j)) := by
  obtain ⟨f, hf⟩ := CochainComplex.exists_hom_single (S := sectionsSupportedInFunctor (R := R) U)
    (complexSupportedι U J) hJ e
  refine ⟨f, fun j x hx => ?_⟩
  have hι : ∀ i, ∀ y ∈ U, IsIso ((stalkAb R y).map (homologyMap (complexSupportedι U J) i)) := by
    refine (quasiIso_supported_iff _).1 ?_
    have : ∀ p, IsIso ((((sectionsSupportedInFunctor (R := R) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (complexSupportedι U J)).f p) := fun p =>
      isIso_sectionsSupportedInMap_of_stalks _ fun y hy =>
        isIso_stalkAb_sectionsSupportedInι (J.X p) hy
    have := Hom.isIso_of_components (((sectionsSupportedInFunctor (R := R) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (complexSupportedι U J))
    infer_instance
  obtain ⟨e', he⟩ := hf j
  have := hι j x hx
  rw [he, Functor.map_comp]
  infer_instance

variable {ι : Type*} [Finite ι] (L : ι → Opens T) (hdisj : Pairwise fun i j => L i ⊓ L j = ⊥)
  (hcov : ⨆ i, L i = ⊤) (a : ι → ℤ)

include hdisj hcov in
/-- **A quasi-isomorphism out of a complex with zero differential**: on each member of a disjoint
cover both it and the homology of the K-injective target are the same sheaf in one degree. -/
theorem exists_quasiIso_of_disjoint_support [J.IsKInjective] (hd : ∀ p q, K.d p q = 0)
    (hK : ∀ i j, j ≠ a i → IsZero (sectionsSupportedIn (K.X j) (L i)))
    (hJ : ∀ i j, j ≠ a i → IsZero (sectionsSupportedIn (J.homology j) (L i)))
    (he : ∀ i, Nonempty (sectionsSupportedIn (K.X (a i)) (L i) ≅
      sectionsSupportedIn (J.homology (a i)) (L i))) :
    ∃ b : K ⟶ J, QuasiIso b := by
  classical
  have := Fintype.ofFinite ι
  have hd' : ∀ i, Disjoint (L i) (⨆ k : {k // k ≠ i}, L k.1) := fun i => by
    rw [disjoint_iff_inf_le, inf_iSup_eq]
    exact iSup_le fun k => (hdisj (Ne.symm k.2)).le
  have hc' : ∀ i, L i ⊔ (⨆ k : {k // k ≠ i}, L k.1) = ⊤ := fun i =>
    eq_top_iff.2 (hcov ▸ iSup_le fun k => by
      by_cases hk : k = i
      · exact hk ▸ le_sup_left
      · exact le_sup_of_le_right (le_iSup (fun k : {k // k ≠ i} => L k.1) ⟨k, hk⟩))
  choose r hr _ using fun i => exists_retraction_sectionsSupportedIn (hd' i) (hc' i) (K.X (a i))
  choose f hf using fun i => exists_hom_single_of_supported (L i) (a i) (hJ i) (he i).some
  let π : ∀ i, K ⟶ (single _ (ComplexShape.up ℤ) (a i)).obj
      (sectionsSupportedIn (K.X (a i)) (L i)) :=
    fun i => mkHomToSingle (r i) fun p _ => by rw [hd, zero_comp]
  have hπ : ∀ i j, ∀ x ∈ L i, IsIso ((stalkAb R x).map (homologyMap (π i) j)) := fun i => by
    refine (quasiIso_supported_iff _).1 ?_
    have : ∀ p, IsIso ((((sectionsSupportedInFunctor (R := R) (L i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (π i)).f p) := fun p => by
      by_cases hp : p = a i
      · subst hp
        refine isIso_sectionsSupportedInMap_of_stalks _ fun x hx => ?_
        rw [mkHomToSingle_f, Functor.map_comp]
        have := isIso_stalkAb_sectionsSupportedInι (K.X (a i)) hx
        have : IsIso ((stalkAb R x).map (r i)) := by
          have : IsIso ((stalkAb R x).map (sectionsSupportedInι (K.X (a i)) (L i)) ≫
              (stalkAb R x).map (r i)) := by
            rw [← Functor.map_comp, hr, CategoryTheory.Functor.map_id]
            infer_instance
          exact IsIso.of_isIso_comp_left
            ((stalkAb R x).map (sectionsSupportedInι (K.X (a i)) (L i))) _
        infer_instance
      · exact ⟨0, (hK i p hp).eq_of_src _ _, ((sectionsSupportedInFunctor (L i)).map_isZero
          (isZero_single_obj_X _ _ _ _ hp)).eq_of_src _ _⟩
    have := Hom.isIso_of_components
      (((sectionsSupportedInFunctor (R := R) (L i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (π i))
    infer_instance
  refine ⟨∑ i, π i ≫ f i, ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ j).2
    (isIso_of_stalkAb _ fun x => ?_)⟩⟩
  obtain ⟨i, hx⟩ := Opens.mem_iSup.1 (hcov.ge (show x ∈ (⊤ : Opens T) from trivial))
  have hne : ∀ k, k ≠ i → (stalkAb R x).map (homologyMap (π k ≫ f k) j) = 0 := fun k hk => by
    have hx' : x ∉ L k := fun h => (hdisj hk).le ⟨h, hx⟩
    have hz : IsZero ((stalkAb R x).obj
        (((single _ (ComplexShape.up ℤ) (a k)).obj
          (sectionsSupportedIn (K.X (a k)) (L k))).homology j)) := by
      by_cases hj : j = a k
      · subst hj
        exact (isZero_stalkAb_sectionsSupportedIn _ hx').of_iso
          ((stalkAb R x).mapIso (singleObjHomologySelfIso _ _ _))
      · exact (stalkAb R x).map_isZero (isZero_single_obj_homology _ _ _ _ hj)
    rw [homologyMap_comp, Functor.map_comp, hz.eq_of_tgt ((stalkAb R x).map _) 0, zero_comp]
  change IsIso ((stalkAb R x).map ((homologyFunctor _ (ComplexShape.up ℤ) j).map (∑ i, π i ≫ f i)))
  rw [Functor.map_sum, Functor.map_sum]
  change IsIso (∑ k, (stalkAb R x).map (homologyMap (π k ≫ f k) j))
  rw [Finset.sum_eq_single i (fun k _ hk => hne k hk) (fun h => absurd (Finset.mem_univ i) h)]
  have := hπ i j x hx
  have := hf i j x hx
  change IsIso ((stalkAb R x).map (homologyMap (π i ≫ f i) j))
  rw [homologyMap_comp, Functor.map_comp]
  infer_instance

end SatakePackage.LanglandsStatement

end
