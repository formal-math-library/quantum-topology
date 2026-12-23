import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Locality
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplit
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.LiftHomology

/-!
# Local functors and quasi-isomorphisms on an open and closed part

For an open and closed part `U` of a space the sections supported in `U` are the direct image of
the restriction to `U`. So they keep K-injective complexes, and a local additive functor takes a
map of K-injective complexes which is a quasi-isomorphism on `U` to one of the same kind.

## Main results

* `ClassicalLanglands.supportedExtendIso`
* `ClassicalLanglands.quasiIso_supported_map_of_isLocalAlong`
-/

noncomputable section

universe u

open CategoryTheory SatakePackage.CategoryTheory Limits TopologicalSpace Opposite LanglandsStatement
  SheafOfModules

namespace SatakePackage.CategoryTheory

/-- A functor inverting the inclusions of the values of an exact functor `Γ` inverts the maps on
cohomology that `Γ` inverts. -/
private theorem isIso_map_homologyMap {C D : Type*} [Category C] [Category D] {pC : Preadditive C}
    [CategoryWithHomology C] (aC : Abelian C) (hC : pC = aC.toPreadditive) (Γ : C ⥤ C) [Γ.Additive]
    [Γ.PreservesHomology] (ι : Γ ⟶ 𝟭 C) (G : C ⥤ D) (hι : ∀ M, IsIso (G.map (ι.app M)))
    {K L : CochainComplex C ℤ} {g : K ⟶ L}
    (hg : QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) (i : ℤ) :
    IsIso (G.map (HomologicalComplex.homologyMap g i)) := by
  subst hC
  let g' := (HomologicalComplex.shortComplexFunctor _ _ i).map g
  have : IsIso (ShortComplex.homologyMap (Γ.mapShortComplex.map g')) :=
    (quasiIsoAt_iff_isIso_homologyMap ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map g) i).1
      (hg.quasiIsoAt i)
  have : IsIso (Γ.map (ShortComplex.homologyMap g')) := by
    rw [ShortComplex.map_homologyMap g' Γ]
    exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' this (Iso.isIso_hom _))
  have h := congrArg G.map (ι.naturality (HomologicalComplex.homologyMap g i))
  rw [Functor.map_comp, Functor.map_comp] at h
  have := hι (K.homology i)
  have := hι (L.homology i)
  have : IsIso (G.map (Γ.map (HomologicalComplex.homologyMap g i))) :=
    inferInstanceAs (IsIso (G.map (Γ.map (ShortComplex.homologyMap g'))))
  exact IsIso.of_isIso_fac_left h.symm

/-- Let `Γ` be isomorphic to a functor `E` which keeps K-injective complexes, with a map from the
identity that `F` followed by an exact functor `Γ'` inverts. Then `F` takes a map of K-injective
complexes that is a quasi-isomorphism after `Γ` to one after `Γ'`. -/
private theorem quasiIso_map_map_of_isKInjective {C D : Type*} [Category C] [Category D]
    {pC : Preadditive C} {pD : Preadditive D} [CategoryWithHomology C] [CategoryWithHomology D]
    (aC : Abelian C) (aD : Abelian D) (hC : pC = aC.toPreadditive) (hD : pD = aD.toPreadditive)
    {Γ E : C ⥤ C} [Γ.Additive] [E.Additive] (e : Γ ≅ E) (δ : 𝟭 C ⟶ E)
    {Γ' : D ⥤ D} [Γ'.Additive] [Γ'.PreservesHomology] {F : C ⥤ D} [F.Additive]
    (hδ : ∀ M, IsIso (Γ'.map (F.map (δ.app M))))
    {IsInj : CochainComplex C ℤ → Prop} (hI : HEq (@CochainComplex.IsKInjective C _ aC) IsInj)
    (hE : ∀ P, IsInj P → IsInj ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj P))
    {K L : CochainComplex C ℤ} (hK : IsInj K) (hL : IsInj L) {c : K ⟶ L}
    (hc : QuasiIso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map c)) :
    QuasiIso ((Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map c)) := by
  subst hC hD
  obtain rfl := eq_of_heq hI
  let e' := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  have : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map c) :=
    (quasiIso_iff_of_arrow_mk_iso ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map c)
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map c)
      (Arrow.isoMk (e'.app K) (e'.app L) (e'.hom.naturality c).symm)).1 hc
  have : CochainComplex.IsKInjective ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    hE K hK
  have : CochainComplex.IsKInjective ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :=
    hE L hL
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map c)) :=
    ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 (CochainComplex.isIso_homologyMap_map F
      ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map c) i)⟩
  let η (P : CochainComplex C ℤ) : P ⟶ (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj P :=
    { f := fun n => δ.app (P.X n), comm' := fun i j _ => (δ.naturality (P.d i j)).symm }
  have hη (P : CochainComplex C ℤ) : IsIso ((Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (η P))) :=
    have : ∀ n, IsIso (((Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (η P))).f n) := fun n => hδ (P.X n)
    HomologicalComplex.Hom.isIso_of_components _
  refine ClassicalLanglands.SheafHomComplex.quasiIso_of_square _
    ((Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (η L)))
    ((Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (η K)))
    ((Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map c))) ?_ (hη L) (hη K)
    (HomologicalComplex.quasiIso_map_of_preservesHomology _ Γ')
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun m => (Γ'.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map m))
    (HomologicalComplex.hom_ext _ _ fun n => δ.naturality (c.f n))

end SatakePackage.CategoryTheory

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {X : TopCat.{u}} {S S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}

/-- The extension from an open and closed part has stalk zero outside it. -/
theorem isZero_stalkAb_extendFromOpen (hU : IsClosed (U : Set X)) (M : SheafOfModules.{u} S)
    {x : X} (hx : x ∉ U) : IsZero ((stalkAb S x).obj ((extendFromOpen U S).obj M)) := by
  refine @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 fun t => ?_)
  obtain ⟨W, hxW, s, rfl⟩ := exists_stalkGerm_eq t
  let W' : Opens X := W ⊓ ⟨(U : Set X)ᶜ, hU.isOpen_compl⟩
  have hW' : Subsingleton (((extendFromOpen U S).obj M).val.obj (op W')) :=
    subsingleton_sections_of_le_bot M (V := U ⊓ W') fun y hy => (hy.2.2 hy.1).elim
  refine (TopCat.Presheaf.germ_res_apply ((extendFromOpen U S).obj M).val.presheaf
    (homOfLE (inf_le_left : W' ≤ W)) x ⟨hxW, hx⟩ s).symm.trans ?_
  exact (congrArg _ (hW'.elim _ 0)).trans (map_zero _)

/-- On an open and closed part the supported sections are the extension from it. -/
theorem isIso_sectionsSupportedInι_comp_unit (hU : IsClosed (U : Set X))
    (M : SheafOfModules.{u} S) :
    IsIso (sectionsSupportedInι M U ≫ (extendFromOpenUnit U S).app M) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkAb_sectionsSupportedInι M hx
    have := isIso_stalkAb_map_of_bijective U ((extendFromOpenUnit U S).app M)
      (fun V hV => bijective_extendFromOpenUnit_app hV) hx
    rw [Functor.map_comp]
    infer_instance
  · exact (isZero_stalkAb_sectionsSupportedIn M hx).isIso
      (isZero_stalkAb_extendFromOpen hU M hx) _

/-- The sections supported in an open and closed part are the extension from it, naturally. -/
def supportedExtendIso (hU : IsClosed (U : Set X)) :
    sectionsSupportedInFunctor (R := S) U ≅ extendFromOpen U S :=
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ _ (isIso_sectionsSupportedInι_comp_unit hU M))
    fun f => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (sectionsSupportedInMap_ι f U)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((extendFromOpenUnit U S).naturality f)).trans
          (Category.assoc _ _ _).symm)))

/-- A quasi-isomorphism on an open is an isomorphism on the stalks of cohomology there. -/
theorem isIso_stalkAb_homologyMap {K L : CochainComplex (SheafOfModules.{u} S) ℤ} (g : K ⟶ L)
    [QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map g)]
    (i : ℤ) {x : X} (hx : x ∈ U) :
    IsIso ((stalkAb S x).map (HomologicalComplex.homologyMap g i)) := by
  exact isIso_map_homologyMap (pC := SheafOfModules.instPreadditive S) inferInstance rfl
    (sectionsSupportedInFunctor (R := S) U)
    { app := fun M => sectionsSupportedInι M U
      naturality := fun _ _ f => sectionsSupportedInMap_ι f U } (stalkAb S x)
    (fun M => isIso_stalkAb_sectionsSupportedInι M hx) ‹_› i

/-- **A local functor takes a quasi-isomorphism on an open and closed part between K-injective
complexes to one.** -/
theorem quasiIso_supported_map_of_isLocalAlong (hU : IsClosed (U : Set X))
    {F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [F.Additive] (hF : IsLocalAlong (𝟙 X) F)
    {K L : CochainComplex (SheafOfModules.{u} S) ℤ} [K.IsKInjective] [L.IsKInjective] (c : K ⟶ L)
    [QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map c)] :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map c)) := by
  exact quasiIso_map_map_of_isKInjective (pC := SheafOfModules.instPreadditive S)
    (pD := SheafOfModules.instPreadditive S') inferInstance inferInstance rfl rfl
    (supportedExtendIso (S := S) hU) (extendFromOpenUnit U S)
    (Γ' := sectionsSupportedInFunctor (R := S') U)
    (fun M => isIso_sectionsSupportedInMap U _ fun V hV => hF ((extendFromOpenUnit U S).app M) U
      (fun W hW => bijective_extendFromOpenUnit_app hW) V hV)
    (IsInj := CochainComplex.IsKInjective) HEq.rfl
    (fun P _ => (LanglandsStatement.openDirectImageAdj (R := S) U).isKInjective_map P) ‹_› ‹_› ‹_›

end SatakePackage.ClassicalLanglands

end
