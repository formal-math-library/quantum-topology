/-
Stalks of the twisted vanishing cycles as colimits of local cones.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Homology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.MappingCone

/-!
# Stalks of twisted vanishing cycles

For an open `W` the local cone is the cone of the odd cochains of the square root cover over `W`
mapped to those of its pull-back to the logarithms of `f`.  Its classes give elements of the
stalks of the cohomology sheaves of the twisted vanishing cycles; these elements exhaust the stalk
at a point, and a class generating on a cofinal family of neighbourhoods generates the stalk.

## Main definitions

* `FarTopology.SkeinFloer.localCone`, `FarTopology.SkeinFloer.localConeRes`.
* `FarTopology.SkeinFloer.localConeClass`: the element of the stalk given by a local class.

## Main results

* `FarTopology.SkeinFloer.exists_localConeClass_eq`,
  `FarTopology.SkeinFloer.localConeClass_smul_bijective`,
  `FarTopology.SkeinFloer.isZero_homology_twistedVanishingCycles`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U P : TopCat.{0}}

/-- The cochains of the part over `W` of a space over `U`. -/
abbrev cochainsOver (W : Opens U) : (Over U)ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℤ :=
  cochainPresheaf k U ⋙ (valueAt k W).mapHomologicalComplex _

/-- Restriction of cochains to the part over a smaller open set. -/
abbrev cochainsOverRes {V W : Opens U} (h : W ≤ V) : cochainsOver k V ⟶ cochainsOver k W :=
  Functor.whiskerLeft (cochainPresheaf k U) (NatTrans.mapHomologicalComplex (valueRes k h) _)

/-- The restricted cochains are the restricted sheafifications of the cochain presheaves. -/
def restrictedCochainsIso (i : P ⟶ U) :
    cochainPresheaf k U ⋙ (restrictedSheafify k i).mapHomologicalComplex _ ≅
      restrictedCochains k i :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The germs at `x` of cochains over a neighbourhood of `i x`. -/
def cochainsGerm (i : P ⟶ U) (W : Opens U) {x : P} (hx : i x ∈ W) :
    cochainsOver k W ⟶ restrictedCochains k i ⋙ (moduleStalk k x).mapHomologicalComplex _ where
  app q := (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).app
    ((cochainPresheaf k U).obj q)
  naturality _ _ g := (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).naturality
    ((cochainPresheaf k U).map g)

variable (f φ : U → ℂ)

/-- The comparison of odd cochains of the two covers over `W`. -/
abbrev localComparison (W : Opens U) :
    oddPart (cochainsOver k W) (sqrtCover φ) (sqrtDeck φ) ⟶
      oddPart (cochainsOver k W) (logSqrtCover f φ) (logSqrtDeck f φ) :=
  oddPartMap _ (logProjection f φ) (logSqrtDeck_comp_logProjection f φ)

/-- The cone of the comparison of odd cochains over `W`. -/
abbrev localCone (W : Opens U) : CochainComplex (ModuleCat.{0} k) ℤ :=
  mappingCone (localComparison k f φ W)

/-- Restriction of local cones. -/
def localConeRes {V W : Opens U} (h : W ≤ V) : localCone k f φ V ⟶ localCone k f φ W :=
  oddConeNat _ (logSqrtDeck_comp_logProjection f φ) (cochainsOverRes k h)

/-- The cone of the comparison of odd cochains, as a complex of presheaves. -/
abbrev presheafCone : CochainComplex (U.Presheaf (ModuleCat.{0} k)) ℤ :=
  oddCone (cochainPresheaf k U) (logProjection f φ) (logSqrtDeck_comp_logProjection f φ)

/-- The local cone over `W` is the value on `W` of the cone of presheaves. -/
abbrev valueConeIso (W : Opens U) :
    ((valueAt k W).mapHomologicalComplex _).obj (presheafCone k f φ) ≅ localCone k f φ W :=
  oddConeObjIso _ _ _ (valueAt k W)

/-- Restriction of cones of presheaves is restriction of local cones. -/
theorem valueConeIso_res {V W : Opens U} (h : W ≤ V) :
    (NatTrans.mapHomologicalComplex (valueRes k h) _).app (presheafCone k f φ) ≫
        (valueConeIso k f φ W).hom =
      (valueConeIso k f φ V).hom ≫ localConeRes k f φ h :=
  app_oddConeObjIso _ (logSqrtDeck_comp_logProjection f φ) (valueRes k h)

variable (i : P ⟶ U)

/-- The cone of the twisted nearby comparison is the restricted sheafification of the cone of
presheaves. -/
def restrictedConeIso :
    ((restrictedSheafify k i).mapHomologicalComplex _).obj (presheafCone k f φ) ≅
      mappingCone (twistedNearbyComparison k f φ i) :=
  oddConeObjIso _ _ _ (restrictedSheafify k i) ≪≫
    oddConeMapIso _ (logSqrtDeck_comp_logProjection f φ) (restrictedCochainsIso k i)

/-- The germs at `x` of local cones. -/
def localConeGerm (W : Opens U) {x : P} (hx : i x ∈ W) :
    localCone k f φ W ⟶ ((moduleStalk k x).mapHomologicalComplex _).obj
      (mappingCone (twistedNearbyComparison k f φ i)) :=
  oddConeNat _ (logSqrtDeck_comp_logProjection f φ) (cochainsGerm k i W hx) ≫
    (oddConeObjIso (restrictedCochains k i) _ (logSqrtDeck_comp_logProjection f φ)
      (moduleStalk k x)).inv

/-- The germ of a local cone is the germ of the value of the cone of presheaves. -/
theorem valueConeIso_localConeGerm (W : Opens U) {x : P} (hx : i x ∈ W) :
    (valueConeIso k f φ W).hom ≫ localConeGerm k f φ i W hx =
      (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).app (presheafCone k f φ) ≫
        ((moduleStalk k x).mapHomologicalComplex _).map (restrictedConeIso k f φ i).hom :=
  app_map_oddConeObjIso _ (logSqrtDeck_comp_logProjection f φ) (sheafifiedGerm i W hx)
    (restrictedCochainsIso k i).hom (cochainsGerm k i W hx) fun o =>
      ((congrArg (fun a => (NatTrans.mapHomologicalComplex (sheafifiedGerm i W hx) _).app
        ((cochainPresheaf k U).obj o) ≫ a)
          (((moduleStalk k x).mapHomologicalComplex (ComplexShape.up ℤ)).map_id _)).trans
            (Category.comp_id _)).symm

variable (n : ℤ) {j m : ℤ} (hm : n - 1 + j = m)

/-- The element of the stalk at `x` of the `j`-th cohomology sheaf of the twisted vanishing cycles
given by a class of degree `m = j + n - 1` of the local cone of a neighbourhood of `i x`. -/
def localConeClass (W : Opens U) {x : P} (hx : i x ∈ W) :
    (localCone k f φ W).homology m ⟶
      (moduleStalk k x).obj ((twistedVanishingCycles k f φ i n).homology j) :=
  HomologicalComplex.homologyMap (localConeGerm k f φ i W hx) m ≫
    (((mappingCone (twistedNearbyComparison k f φ i)).sc m).mapHomologyIso
      (moduleStalk k x)).hom ≫
      (moduleStalk k x).map
        ((CochainComplex.ShiftSequence.shiftIso _ (n - 1) j m hm).inv.app
          (mappingCone (twistedNearbyComparison k f φ i)))

/-- The cohomology of the restricted sheafified cone is that of the twisted vanishing cycles. -/
def twistedHomologyIso :
    (((restrictedSheafify k i).mapHomologicalComplex _).obj (presheafCone k f φ)).homology m ≅
      (twistedVanishingCycles k f φ i n).homology j :=
  (HomologicalComplex.homologyFunctor _ _ m).mapIso (restrictedConeIso k f φ i) ≪≫
    ((CochainComplex.ShiftSequence.shiftIso _ (n - 1) j m hm).app
      (mappingCone (twistedNearbyComparison k f φ i))).symm

/-- The element of a local class is the germ of the class of the cone of presheaves. -/
theorem homologyMap_valueConeIso_localConeClass (W : Opens U) {x : P} (hx : i x ∈ W) :
    HomologicalComplex.homologyMap (valueConeIso k f φ W).hom m ≫
        localConeClass k f φ i n hm W hx =
      classGerm i (presheafCone k f φ) m W hx ≫
        (moduleStalk k x).map (twistedHomologyIso k f φ i n hm).hom := by
  rw [localConeClass, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    valueConeIso_localConeGerm]
  refine (congrArg (· ≫ _) (HomologicalComplex.homologyMap_comp _ _ m)).trans ?_
  exact homologyMap_comp_map_comp_mapHomologyIso (moduleStalk k x)
    (restrictedConeIso k f φ i).hom m _ _

/-- The classes of the cone of presheaves over `W` are those of the local cone. -/
theorem bijective_homologyMap_valueConeIso (W : Opens U) :
    Function.Bijective (HomologicalComplex.homologyMap (valueConeIso k f φ W).hom m) :=
  (ConcreteCategory.isIso_iff_bijective _).1 inferInstance

/-- Restriction of classes is restriction of classes of local cones. -/
theorem homologyMap_valueConeIso_res {V W : Opens U} (h : W ≤ V)
    (c : (((valueAt k V).mapHomologicalComplex _).obj (presheafCone k f φ)).homology m) :
    HomologicalComplex.homologyMap (valueConeIso k f φ W).hom m
        (classRes (presheafCone k f φ) m h c) =
      HomologicalComplex.homologyMap (localConeRes k f φ h) m
        (HomologicalComplex.homologyMap (valueConeIso k f φ V).hom m c) :=
  ConcreteCategory.congr_hom ((HomologicalComplex.homologyMap_comp _ _ m).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · m) (valueConeIso_res k f φ h)).trans
      (HomologicalComplex.homologyMap_comp _ _ m))) c

/-- The element of a restricted class. -/
theorem localConeClass_res {V W : Opens U} (h : W ≤ V) {x : P} (hx : i x ∈ W)
    (c : (localCone k f φ V).homology m) :
    localConeClass k f φ i n hm W hx (HomologicalComplex.homologyMap (localConeRes k f φ h) m c) =
      localConeClass k f φ i n hm V (h hx) c := by
  obtain ⟨c, rfl⟩ := (bijective_homologyMap_valueConeIso k f φ V).2 c
  rw [← homologyMap_valueConeIso_res k f φ h c]
  refine (ConcreteCategory.congr_hom
    (homologyMap_valueConeIso_localConeClass k f φ i n hm W hx) _).trans (Eq.trans ?_
    (ConcreteCategory.congr_hom
      (homologyMap_valueConeIso_localConeClass k f φ i n hm V (h hx)) c).symm)
  exact congrArg ((moduleStalk k x).map (twistedHomologyIso k f φ i n hm).hom)
    (classGerm_classRes i (presheafCone k f φ) m h hx c)

/-- Every element of the stalk comes from a local class. -/
theorem exists_localConeClass_eq {x : P}
    (s : (moduleStalk k x).obj ((twistedVanishingCycles k f φ i n).homology j)) :
    ∃ (W : Opens U) (hx : i x ∈ W) (c : (localCone k f φ W).homology m),
      localConeClass k f φ i n hm W hx c = s := by
  let E := (moduleStalk k x).mapIso (twistedHomologyIso k f φ i n hm)
  obtain ⟨W, hx, c, hc⟩ := exists_classGerm_eq i (presheafCone k f φ) m (E.inv s)
  refine ⟨W, hx, HomologicalComplex.homologyMap (valueConeIso k f φ W).hom m c,
    (ConcreteCategory.congr_hom
      (homologyMap_valueConeIso_localConeClass k f φ i n hm W hx) c).trans ?_⟩
  exact (congrArg E.hom hc).trans (E.inv_hom_id_apply s)

/-- A class generating the classes of a cofinal family of neighbourhoods generates the stalk. -/
theorem localConeClass_smul_bijective {O : Opens U} {x : P} (hx : i x ∈ O)
    (c : (localCone k f φ O).homology m)
    (h : ∀ V : Opens U, i x ∈ V → ∃ (W : Opens U) (hWO : W ≤ O), W ≤ V ∧ i x ∈ W ∧
      Function.Bijective fun r : k =>
        r • HomologicalComplex.homologyMap (localConeRes k f φ hWO) m c) :
    Function.Bijective fun r : k => r • localConeClass k f φ i n hm O hx c := by
  obtain ⟨c, rfl⟩ := (bijective_homologyMap_valueConeIso k f φ O).2 c
  let E := (moduleStalk k x).mapIso (twistedHomologyIso k f φ i n hm)
  have hb := classGerm_smul_bijective i (presheafCone k f φ) m hx c fun V hV => by
    obtain ⟨W, hWO, hWV, hxW, hbij⟩ := h V hV
    refine ⟨W, hWO, hWV, hxW, ?_⟩
    have e : (fun r : k => r • HomologicalComplex.homologyMap (localConeRes k f φ hWO) m
          (HomologicalComplex.homologyMap (valueConeIso k f φ O).hom m c)) =
        HomologicalComplex.homologyMap (valueConeIso k f φ W).hom m ∘
          fun r : k => r • classRes (presheafCone k f φ) m hWO c := by
      funext r
      simp only [Function.comp_apply, map_smul, homologyMap_valueConeIso_res]
    exact (Function.Bijective.of_comp_iff' (bijective_homologyMap_valueConeIso k f φ W) _).1
      (e ▸ hbij)
  have e : (fun r : k => r • localConeClass k f φ i n hm O hx
        (HomologicalComplex.homologyMap (valueConeIso k f φ O).hom m c)) =
      E.hom ∘ fun r : k => r • classGerm i (presheafCone k f φ) m O hx c := by
    funext r
    refine Eq.trans ?_ (map_smul E.hom.hom r (classGerm i (presheafCone k f φ) m O hx c)).symm
    exact congrArg (r • ·) (ConcreteCategory.congr_hom
      (homologyMap_valueConeIso_localConeClass k f φ i n hm O hx) c)
  rw [e]
  exact ((ConcreteCategory.isIso_iff_bijective E.hom).1 inferInstance).comp hb

include hm in
/-- The cohomology sheaf is zero when the classes of the local cones die near every point. -/
theorem isZero_homology_twistedVanishingCycles
    (h : ∀ (x : P) (V : Opens U), i x ∈ V → ∀ c : (localCone k f φ V).homology m,
      ∃ (W : Opens U) (hW : W ≤ V),
        i x ∈ W ∧ HomologicalComplex.homologyMap (localConeRes k f φ hW) m c = 0) :
    IsZero ((twistedVanishingCycles k f φ i n).homology j) := by
  refine (isZero_homology_restrictedSheafify i (presheafCone k f φ) m fun x V hx c => ?_).of_iso
    (twistedHomologyIso k f φ i n hm).symm
  obtain ⟨W, hW, hxW, hc⟩ := h x V hx (HomologicalComplex.homologyMap
    (valueConeIso k f φ V).hom m c)
  refine ⟨W, hW, hxW, (bijective_homologyMap_valueConeIso k f φ W).1 ?_⟩
  rw [homologyMap_valueConeIso_res, map_zero]
  exact hc

end FarTopology.SkeinFloer

end
