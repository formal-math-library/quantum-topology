/-
Pull-back of the twisted vanishing cycles on classes of local cones.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetPullback
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.PullbackStalk
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.StalkMap

/-!
# Pull-back of classes of local cones

The pull-back of twisted vanishing cycles along a square of bases carries the element of the stalk
given by a class of the local cone of `W` to that given by its pull-back to `W'`.

## Main results

* `FarTopology.SkeinFloer.cochainsGerm_pullback`, `FarTopology.SkeinFloer.localConeGerm_pullback`.
* `FarTopology.SkeinFloer.stalkHomologyMap_shift_germ`: the shift.
* `FarTopology.SkeinFloer.stalkHomologyMap_localConeClass`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

section Generic

variable {A₀ A₁ D₀ : Type*} [Category A₀] [Category A₁] [Category D₀] [Abelian A₀] [Abelian A₁]
  [Abelian D₀]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An additive functor commutes with the shift isomorphisms of short complexes. -/
theorem shiftShortComplexFunctorIso_commShiftIso (F : A₀ ⥤ A₁) [F.Additive] (a : ℤ) {l m : ℤ}
    (hlm : a + l = m) (C : CochainComplex A₀ ℤ) :
    F.mapShortComplex.map ((shiftShortComplexFunctorIso _ a l m hlm).inv.app C) ≫
      (HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) l).map
        (((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app C) =
      (shiftShortComplexFunctorIso _ a l m hlm).inv.app ((F.mapHomologicalComplex _).obj C) := by
  ext <;> simp [shiftShortComplexFunctorIso, shiftShortComplexFunctor', shiftEval,
    HomologicalComplex.XIsoOfEq, eqToHom_map, Units.smul_def]

variable {S : A₀ ⥤ D₀} {J : A₀ ⥤ A₁} {St : A₁ ⥤ D₀} [S.Additive] [J.Additive] [St.Additive]
  (T : S ⟶ J ⋙ St)

/-- Maps of cones into images of cones compose as their parts do. -/
theorem coneMap_app_map {K L : CochainComplex A₀ ℤ} {g : K ⟶ L} {K' L' : CochainComplex A₁ ℤ}
    {g' : K' ⟶ L'} {X Y : CochainComplex D₀ ℤ} {e : X ⟶ Y} {X' Y' : CochainComplex D₀ ℤ}
    {e' : X' ⟶ Y'} (uK : X ⟶ (S.mapHomologicalComplex _).obj K)
    (uL : Y ⟶ (S.mapHomologicalComplex _).obj L)
    (hu : e ≫ uL = uK ≫ (S.mapHomologicalComplex _).map g)
    (a : (J.mapHomologicalComplex _).obj K ⟶ K') (b : (J.mapHomologicalComplex _).obj L ⟶ L')
    (hab : (J.mapHomologicalComplex _).map g ≫ b = a ≫ g')
    (vK : X' ⟶ (St.mapHomologicalComplex _).obj K') (vL : Y' ⟶ (St.mapHomologicalComplex _).obj L')
    (hv : e' ≫ vL = vK ≫ (St.mapHomologicalComplex _).map g')
    (p : X ⟶ X') (q : Y ⟶ Y') (hpq : e ≫ q = p ≫ e')
    (hp : uK ≫ (NatTrans.mapHomologicalComplex T _).app K ≫ (St.mapHomologicalComplex _).map a =
      p ≫ vK)
    (hq : uL ≫ (NatTrans.mapHomologicalComplex T _).app L ≫ (St.mapHomologicalComplex _).map b =
      q ≫ vL) :
    (mappingCone.map _ _ uK uL hu ≫ (mappingCone.mapHomologicalComplexIso g S).inv) ≫
        (NatTrans.mapHomologicalComplex T _).app (mappingCone g) ≫
          (St.mapHomologicalComplex _).map
            ((mappingCone.mapHomologicalComplexIso g J).hom ≫ mappingCone.map _ g' a b hab) =
      mappingCone.map _ _ p q hpq ≫ mappingCone.map _ _ vK vL hv ≫
        (mappingCone.mapHomologicalComplexIso g' St).inv := by
  have hw : (S.mapHomologicalComplex _).map g ≫ (NatTrans.mapHomologicalComplex T _).app L ≫
      (St.mapHomologicalComplex _).map b = ((NatTrans.mapHomologicalComplex T _).app K ≫
        (St.mapHomologicalComplex _).map a) ≫ (St.mapHomologicalComplex _).map g' := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((NatTrans.mapHomologicalComplex T _).naturality g)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact ((St.mapHomologicalComplex _).map_comp _ _).symm.trans
      ((congrArg _ hab).trans ((St.mapHomologicalComplex _).map_comp _ _))
  have hM : ((NatTrans.mapHomologicalComplex T _).app (mappingCone g) ≫
      (St.mapHomologicalComplex _).map
        ((mappingCone.mapHomologicalComplexIso g J).hom ≫ mappingCone.map _ g' a b hab)) ≫
        (mappingCone.mapHomologicalComplexIso g' St).hom =
      (mappingCone.mapHomologicalComplexIso g S).hom ≫ mappingCone.map _ _ _ _ hw := by
    rw [Functor.map_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (mapConeIso_naturality _ g' St a b hab)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (mapConeIso_comp g J St)))))).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (mapConeIso_natTrans g T)).trans ?_)
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm)
  rw [← cancel_mono (mappingCone.mapHomologicalComplexIso g' St).hom]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hM).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← mappingCone.map_comp]
  simp only [hp, hq]

variable {C C' D D₁ D₂ : Type*} [Category C] [Category C'] [Category D] [Category D₁] [Category D₂]
  [Abelian D] [Abelian D₁] [Abelian D₂] {A : Cᵒᵖ ⥤ D} {A' : C'ᵒᵖ ⥤ D} {R : Cᵒᵖ ⥤ D₁}
  {R' : C'ᵒᵖ ⥤ D₂} {F : C' ⥤ C} (Sx : D₁ ⥤ D) [Sx.Additive] [PreservesFiniteLimits Sx]
  (L : D₁ ⥤ D₂) [L.Additive] (Sy : D₂ ⥤ D) [Sy.Additive] [PreservesFiniteLimits Sy]
  (θ : Sx ⟶ L ⋙ Sy) (γ : A ⟶ R ⋙ Sx) (γ' : A' ⟶ R' ⋙ Sy) (Γ : F.op ⋙ R ⋙ L ⟶ R')
  (η : F.op ⋙ A ⋙ 𝟭 D ⟶ A')

/-- Compatible germs give compatible germs of odd parts. -/
theorem oddPartNat_baseChange
    (hη : ∀ o, γ.app (F.op.obj o) ≫ θ.app _ ≫ Sy.map (Γ.app o) = η.app o ≫ γ'.app o)
    {q : C} {τ : q ⟶ q} {q' : C'} {τ' : q' ⟶ q'} (g : F.obj q' ⟶ q)
    (w : F.map τ' ≫ g = g ≫ τ) :
    ((oddPartNat γ q τ ≫ (oddPartObjIso R Sx q τ).inv) ≫ θ.app (oddPart R q τ) ≫
        Sy.map (oddPartBaseChange R R' F L Γ g w)) =
      oddPartBaseChange A A' F (𝟭 D) η g w ≫
        oddPartNat γ' q' τ' ≫ (oddPartObjIso R' Sy q' τ').inv := by
  rw [← cancel_mono (oddPartObjIso R' Sy q' τ').hom, ← cancel_mono (kernel.ι _)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [oddPartObjIso_hom_ι, oddPartNat_ι, oddPartBaseChange, oddPartBaseChange, kernel.lift_ι_assoc,
    ← Sy.map_comp, kernel.lift_ι]
  simp only [Functor.map_comp, Functor.id_map, Category.assoc]
  have n1 : θ.app (oddPart R q τ) ≫ Sy.map (L.map (kernel.ι (𝟙 (R.obj (op q)) + R.map τ.op))) =
      Sx.map (kernel.ι (𝟙 (R.obj (op q)) + R.map τ.op)) ≫ θ.app (R.obj (op q)) :=
    (θ.naturality _).symm
  have n2 : θ.app (R.obj (op q)) ≫ Sy.map (L.map (R.map g.op)) =
      Sx.map (R.map g.op) ≫ θ.app (R.obj (op (F.obj q'))) := (θ.naturality _).symm
  have n3 : γ.app (op q) ≫ Sx.map (R.map g.op) = A.map g.op ≫ γ.app (op (F.obj q')) :=
    (γ.naturality g.op).symm
  have h0 : (oddPartObjIso R Sx q τ).inv ≫ Sx.map (kernel.ι (𝟙 (R.obj (op q)) + R.map τ.op)) =
      kernel.ι (𝟙 ((R ⋙ Sx).obj (op q)) + (R ⋙ Sx).map τ.op) :=
    (Iso.inv_comp_eq _).2 (oddPartObjIso_hom_ι R Sx q τ).symm
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% h0]
  refine (oddPartNat_ι_assoc γ q τ _).trans ?_
  refine congrArg (kernel.ι _ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n3).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (A.map g.op ≫ ·) (hη (op q')))

end Generic

section OddCone

variable {A₀ A₁ D₀ C C' : Type*} [Category A₀] [Category A₁] [Category D₀] [Category C]
  [Category C'] [Abelian A₀] [Abelian A₁] [Abelian D₀]
  {A : Cᵒᵖ ⥤ CochainComplex D₀ ℤ} {A' : C'ᵒᵖ ⥤ CochainComplex D₀ ℤ}
  {R : Cᵒᵖ ⥤ CochainComplex A₀ ℤ} {R' : C'ᵒᵖ ⥤ CochainComplex A₁ ℤ} {F : C' ⥤ C}

/-- Germs of cones of odd parts, as maps of cones. -/
theorem oddConeNat_oddConeObjIso_inv (S : A₀ ⥤ D₀) [S.Additive] [PreservesFiniteLimits S]
    (γ : A ⟶ R ⋙ S.mapHomologicalComplex _) {q r : C} {τ : q ⟶ q} {σ : r ⟶ r} (p : r ⟶ q)
    (wp : σ ≫ p = p ≫ τ) (hu) :
    oddConeNat p wp γ ≫ (oddConeObjIso R p wp S).inv =
      mappingCone.map _ _ (oddPartNat γ q τ ≫ (oddPartObjIso R (S.mapHomologicalComplex _) q τ).inv)
          (oddPartNat γ r σ ≫ (oddPartObjIso R (S.mapHomologicalComplex _) r σ).inv) hu ≫
        (mappingCone.mapHomologicalComplexIso (oddPartMap R p wp) S).inv := by
  rw [oddConeObjIso, Iso.trans_inv, mappingConeCongr, oddConeNat]
  rw [← Category.assoc, ← mappingCone.map_comp]

/-- **Compatible germs give compatible germs of cones of odd parts.** -/
theorem oddConeNat_baseChange {S : A₀ ⥤ D₀} {J : A₀ ⥤ A₁} {St : A₁ ⥤ D₀} [S.Additive]
    [J.Additive] [St.Additive] [PreservesFiniteLimits S] [PreservesFiniteLimits St]
    (T : S ⟶ J ⋙ St) (γ : A ⟶ R ⋙ S.mapHomologicalComplex _)
    (γ' : A' ⟶ R' ⋙ St.mapHomologicalComplex _)
    (Γ : F.op ⋙ R ⋙ J.mapHomologicalComplex _ ⟶ R') (η : F.op ⋙ A ⋙ 𝟭 _ ⟶ A')
    (hη : ∀ o, γ.app (F.op.obj o) ≫ (NatTrans.mapHomologicalComplex T _).app _ ≫
      (St.mapHomologicalComplex _).map (Γ.app o) = η.app o ≫ γ'.app o)
    {q r : C} {τ : q ⟶ q} {σ : r ⟶ r} {q' r' : C'} {τ' : q' ⟶ q'} {σ' : r' ⟶ r'}
    {p : r ⟶ q} (wp : σ ≫ p = p ≫ τ) {p' : r' ⟶ q'} (wp' : σ' ≫ p' = p' ≫ τ')
    (g : F.obj q' ⟶ q) (w : F.map τ' ≫ g = g ≫ τ) (g' : F.obj r' ⟶ r)
    (w' : F.map σ' ≫ g' = g' ≫ σ) (hab) (hpq) :
    (oddConeNat p wp γ ≫ (oddConeObjIso R p wp S).inv) ≫
        (NatTrans.mapHomologicalComplex T _).app (mappingCone (oddPartMap R p wp)) ≫
          (St.mapHomologicalComplex _).map
            ((mappingCone.mapHomologicalComplexIso (oddPartMap R p wp) J).hom ≫
              mappingCone.map _ (oddPartMap R' p' wp')
                (oddPartBaseChange R R' F (J.mapHomologicalComplex _) Γ g w)
                (oddPartBaseChange R R' F (J.mapHomologicalComplex _) Γ g' w') hab) =
      mappingCone.map (oddPartMap A p wp) (oddPartMap A' p' wp')
          (oddPartBaseChange A A' F (𝟭 _) η g w) (oddPartBaseChange A A' F (𝟭 _) η g' w') hpq ≫
        oddConeNat p' wp' γ' ≫ (oddConeObjIso R' p' wp' St).inv := by
  let θ : S.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      J.mapHomologicalComplex _ ⋙ St.mapHomologicalComplex _ :=
    { app := fun K => (NatTrans.mapHomologicalComplex T _).app K
      naturality := fun _ _ a => (NatTrans.mapHomologicalComplex T _).naturality a }
  have hu : oddPartMap A p wp ≫ oddPartNat γ r σ ≫
      (oddPartObjIso R (S.mapHomologicalComplex _) r σ).inv =
        (oddPartNat γ q τ ≫ (oddPartObjIso R (S.mapHomologicalComplex _) q τ).inv) ≫
          (S.mapHomologicalComplex _).map (oddPartMap R p wp) := by
    rw [← cancel_mono (oddPartObjIso R (S.mapHomologicalComplex _) r σ).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [map_oddPartMap_oddPartObjIso, Iso.inv_hom_id_assoc]
    exact (oddPartNat_oddPartMap γ p wp).symm
  have hv : oddPartMap A' p' wp' ≫ oddPartNat γ' r' σ' ≫
      (oddPartObjIso R' (St.mapHomologicalComplex _) r' σ').inv =
        (oddPartNat γ' q' τ' ≫ (oddPartObjIso R' (St.mapHomologicalComplex _) q' τ').inv) ≫
          (St.mapHomologicalComplex _).map (oddPartMap R' p' wp') := by
    rw [← cancel_mono (oddPartObjIso R' (St.mapHomologicalComplex _) r' σ').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [map_oddPartMap_oddPartObjIso, Iso.inv_hom_id_assoc]
    exact (oddPartNat_oddPartMap γ' p' wp').symm
  rw [oddConeNat_oddConeObjIso_inv S γ p wp hu, oddConeNat_oddConeObjIso_inv St γ' p' wp' hv]
  exact coneMap_app_map T _ _ hu _ _ hab _ _ hv _ _ hpq
    (oddPartNat_baseChange _ _ _ θ γ γ' Γ η hη g w)
    (oddPartNat_baseChange _ _ _ θ γ γ' Γ η hη g' w')

end OddCone

variable (k : Type) [Field k]

section Homology

variable {P P' : TopCat.{0}} (j : P' ⟶ P) {C : CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ}
  {C' : CochainComplex (P'.Sheaf (ModuleCat.{0} k)) ℤ}
  (Ψ : ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).obj C ⟶ C') (x : P')

/-- The map of complexes of stalks given by a map out of an inverse image. -/
def stalkComplexMap :
    ((moduleStalk k (j x)).mapHomologicalComplex _).obj C ⟶
      ((moduleStalk k x).mapHomologicalComplex _).obj C' :=
  (NatTrans.mapHomologicalComplex (pullbackStalkTrans k j x) _).app C ≫
    ((moduleStalk k x).mapHomologicalComplex _).map Ψ

/-- The map of stalks of cohomology sheaves is the homology of the map of complexes of stalks. -/
theorem mapHomologyIso_stalkHomologyMap (m : ℤ) :
    ((C.sc m).mapHomologyIso (moduleStalk k (j x))).hom ≫ stalkHomologyMap Ψ x m =
      HomologicalComplex.homologyMap (stalkComplexMap k j Ψ x) m ≫
        ((C'.sc m).mapHomologyIso (moduleStalk k x)).hom := by
  let J := TopCat.Sheaf.pullback (ModuleCat.{0} k) j
  let st := moduleStalk k x
  let JC := (J.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  have h1 := homologyMap_mapNatTrans_comp_hom (C.sc m) (pullbackStalkTrans k j x)
  rw [mapHomologyIso_comp_functor, Iso.trans_hom, Functor.mapIso_hom] at h1
  have h2 : HomologicalComplex.homologyMap ((st.mapHomologicalComplex _).map Ψ) m ≫
      ((C'.sc m).mapHomologyIso st).hom =
      ((JC.sc m).mapHomologyIso st).hom ≫ st.map (HomologicalComplex.homologyMap Ψ m) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℤ) m).map Ψ) st
  refine Eq.trans ?_ (congrArg (fun t => t ≫ ((C'.sc m).mapHomologyIso st).hom)
    (HomologicalComplex.homologyMap_comp
      ((NatTrans.mapHomologicalComplex (pullbackStalkTrans k j x) _).app C)
      ((st.mapHomologicalComplex _).map Ψ) m)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h2).symm
  rw [stalkHomologyMap]
  refine (congrArg (fun t => _ ≫ pullbackStalkHom j (C.homology m) x ≫ t)
    (st.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1.symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (st.mapIso ((C.sc m).mapHomologyIso J)).hom_inv_id_assoc _

variable (a : ℤ) {l m : ℤ} (hlm : a + l = m)

/-- The map of stalks given by a shifted map out of an inverse image. -/
theorem stalkHomologyMap_shift :
    (moduleStalk k (j x)).map ((ShiftSequence.shiftIso _ a l m hlm).inv.app C) ≫
        stalkHomologyMap ((((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex
          (ComplexShape.up ℤ)).commShiftIso a).hom.app C ≫
            (CategoryTheory.shiftFunctor _ a).map Ψ) x l =
      stalkHomologyMap Ψ x m ≫
        (moduleStalk k x).map ((ShiftSequence.shiftIso _ a l m hlm).inv.app C') := by
  let J := TopCat.Sheaf.pullback (ModuleCat.{0} k) j
  let st := moduleStalk k x
  have e : J.map ((ShiftSequence.shiftIso _ a l m hlm).inv.app C) ≫
      ((C⟦a⟧).sc l |>.mapHomologyIso J).inv ≫ HomologicalComplex.homologyMap
        (((J.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app C) l =
      ((C.sc m).mapHomologyIso J).inv ≫
        (ShiftSequence.shiftIso _ a l m hlm).inv.app ((J.mapHomologicalComplex _).obj C) := by
    rw [ShiftSequence.shiftIso_inv_app, ShiftSequence.shiftIso_inv_app]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (ShortComplex.mapHomologyIso_inv_naturality _ J)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (ShortComplex.homologyMap_comp _ _).symm.trans ?_
    exact congrArg (fun t => ShortComplex.homologyMap t)
      (shiftShortComplexFunctorIso_commShiftIso J a hlm C)
  rw [stalkHomologyMap, stalkHomologyMap, HomologicalComplex.homologyMap_comp]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (pullbackStalkHom_naturality j _ x).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  refine (st.map_comp _ _).symm.trans ((congrArg st.map ?_).trans (st.map_comp _ _))
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ _) e).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact ((ShiftSequence.shiftIso _ a l m hlm).inv.naturality Ψ).symm

/-- Germs compatible with a map out of an inverse image give elements compatible with its
shift. -/
theorem stalkHomologyMap_shift_germ {X X' : CochainComplex (ModuleCat.{0} k) ℤ}
    (A : X ⟶ ((moduleStalk k (j x)).mapHomologicalComplex _).obj C)
    (A' : X' ⟶ ((moduleStalk k x).mapHomologicalComplex _).obj C') (p : X ⟶ X')
    (h : A ≫ stalkComplexMap k j Ψ x = p ≫ A') :
    (HomologicalComplex.homologyMap A m ≫ ((C.sc m).mapHomologyIso (moduleStalk k (j x))).hom ≫
        (moduleStalk k (j x)).map ((ShiftSequence.shiftIso _ a l m hlm).inv.app C)) ≫
      stalkHomologyMap ((((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex
        (ComplexShape.up ℤ)).commShiftIso a).hom.app C ≫
            (CategoryTheory.shiftFunctor _ a).map Ψ) x l =
    HomologicalComplex.homologyMap p m ≫ HomologicalComplex.homologyMap A' m ≫
      ((C'.sc m).mapHomologyIso (moduleStalk k x)).hom ≫
        (moduleStalk k x).map ((ShiftSequence.shiftIso _ a l m hlm).inv.app C') := by
  let e := ((C.sc m).mapHomologyIso (moduleStalk k (j x))).hom
  let e' := ((C'.sc m).mapHomologyIso (moduleStalk k x)).hom
  let s := (moduleStalk k x).map ((ShiftSequence.shiftIso _ a l m hlm).inv.app C')
  let B := HomologicalComplex.homologyMap (stalkComplexMap k j Ψ x) m
  have h₁ : HomologicalComplex.homologyMap A m ≫ B =
      HomologicalComplex.homologyMap p m ≫ HomologicalComplex.homologyMap A' m :=
    (HomologicalComplex.homologyMap_comp _ _ m).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · m) h).trans
        (HomologicalComplex.homologyMap_comp _ _ m))
  calc _ = HomologicalComplex.homologyMap A m ≫ e ≫ stalkHomologyMap Ψ x m ≫ s :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (e ≫ ·) (stalkHomologyMap_shift k j Ψ x a hlm))))
    _ = HomologicalComplex.homologyMap A m ≫ B ≫ e' ≫ s :=
      congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s) (mapHomologyIso_stalkHomologyMap k j Ψ x m)).trans
          (Category.assoc _ _ _)))
    _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e' ≫ s) h₁).trans (Category.assoc _ _ _))

end Homology

variable {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U}
  (h : j ≫ i = i' ≫ G) {W : Opens U} {W' : Opens U'} (hW : Set.MapsTo G W' W) {x : P'}
  (hx : i (j x) ∈ W) (hx' : i' x ∈ W')

/-- **Germs of cochains pull back to the germs of the pulled back cochains.** -/
theorem cochainsGerm_pullback (q : (Over U')ᵒᵖ) :
    (cochainsGerm k i W hx).app ((Over.map G).op.obj q) ≫
        (NatTrans.mapHomologicalComplex (pullbackStalkTrans k j x) _).app
          ((restrictedCochains k i).obj ((Over.map G).op.obj q)) ≫
        ((moduleStalk k x).mapHomologicalComplex _).map
          ((restrictedCochainsPullback k h).app q) =
      (cochainsOverPullback k G hW).app q ≫ (cochainsGerm k i' W' hx').app q := by
  have hle : W' ≤ (Opens.map G).obj W := fun u hu => hW hu
  ext p : 1
  refine (sheafifiedGerm_square k h W hx (hW hx') (((cochainPresheaf k U').obj q).X p)).trans ?_
  exact (NatTrans.congr_app (valueRes_comp_sheafifiedGerm i' hle hx')
    (((cochainPresheaf k U').obj q).X p)).symm

variable {f φ : U → ℂ} {f' φ' : U' → ℂ} (hf : ∀ u, f' u = f (G u)) (hφ : ∀ u, φ' u = φ (G u))

/-- The pull-back of cones, before the shift. -/
abbrev coneBaseChange :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _).obj
        (mappingCone (twistedNearbyComparison k f φ i)) ⟶
      mappingCone (twistedNearbyComparison k f' φ' i') :=
  (mappingCone.mapHomologicalComplexIso (twistedNearbyComparison k f φ i)
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
    mappingCone.map _ (twistedNearbyComparison k f' φ' i')
      (sqrtBaseChange k h hφ) (logSqrtBaseChange k h hf hφ)
      (twistedNearbyComparison_baseChange k h hf hφ)

/-- **Germs of local cones pull back to the germs of the pulled back local cones.** -/
theorem localConeGerm_pullback :
    localConeGerm k f φ i W hx ≫ stalkComplexMap k j (coneBaseChange k h hf hφ) x =
      localConePullback k G hW hf hφ ≫ localConeGerm k f' φ' i' W' hx' :=
  oddConeNat_baseChange (pullbackStalkTrans k j x) (cochainsGerm k i W hx)
    (cochainsGerm k i' W' hx') (restrictedCochainsPullback k h) (cochainsOverPullback k G hW)
    (cochainsGerm_pullback k h hW hx hx') (logSqrtDeck_comp_logProjection f φ)
    (logSqrtDeck_comp_logProjection f' φ') (sqrtCoverMap G hφ) (Over.OverMorphism.ext rfl)
    (logSqrtCoverMap G hf hφ) (Over.OverMorphism.ext rfl)
    (twistedNearbyComparison_baseChange k h hf hφ) (localComparison_logOddPullback k G hW hf hφ)

-- Unfolding the shifted cones in the statement takes more than the default number of heartbeats.
set_option maxHeartbeats 2000000 in
/-- **Pull-back of twisted vanishing cycles carries the element of a class to that of its
pull-back.** -/
theorem stalkHomologyMap_localConeClass (n : ℤ) {l m : ℤ} (hm : n - 1 + l = m) :
    localConeClass k f φ i n hm W hx ≫
        stalkHomologyMap (twistedVanishingCyclesPullback k h hf hφ n) x l =
      HomologicalComplex.homologyMap (localConePullback k G hW hf hφ) m ≫
        localConeClass k f' φ' i' n hm W' hx' := by
  have e := stalkHomologyMap_shift_germ k j
    ((mappingCone.mapHomologicalComplexIso (twistedNearbyComparison k f φ i)
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).hom ≫
      mappingCone.map _ (twistedNearbyComparison k f' φ' i')
        (sqrtBaseChange k h hφ) (logSqrtBaseChange k h hf hφ)
        (twistedNearbyComparison_baseChange k h hf hφ)) x (n - 1) hm
    (localConeGerm k f φ i W hx) (localConeGerm k f' φ' i' W' hx')
    (localConePullback k G hW hf hφ) (localConeGerm_pullback k h hW hx hx' hf hφ)
  delta localConeClass twistedVanishingCyclesPullback twistedVanishingCycles
  exact e

end FarTopology.SkeinFloer

end
