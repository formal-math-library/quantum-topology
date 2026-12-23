import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.TwistedChartModules
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPairChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceChartConstant

/-!
# The module of a family of pairs is constant over the parameter

Let a module `L` on `G ⨯ S` vanish on `D` and be, over each chart of a source, the direct image of
the pullback of a module `A` of `X`, as the lift of a family is, and let `B` be a module on `V`.
Then over a chart `L ⊠ B` is the direct image of the pullback of `A ⊠ B`, and its direct image to
`S` is constant. The exchange of external products with direct images along closed immersions is a
hypothesis.

## Main results

* `LanglandsSatake.nonempty_pull_externalProduct_chart_iso`: the local form.
* `LanglandsSatake.constant_push_externalProduct`: constancy.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A product of three smooth varieties is smooth. -/
theorem smooth_prodObj₂ {k : Type u} [Field k] (A B C : SmoothVariety k) :
    Smooth ((A.obj ⨯ B.obj) ⨯ C.obj).hom :=
  (prodVariety (prodVariety A B) C).property.1

/-- A product of three smooth varieties is quasi-compact. -/
theorem quasiCompact_prodObj₂ {k : Type u} [Field k] (A B C : SmoothVariety k) :
    QuasiCompact ((A.obj ⨯ B.obj) ⨯ C.obj).hom :=
  (prodVariety (prodVariety A B) C).property.2.2

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj smooth_prodObj₂
  quasiCompact_prodObj₂

variable {k : Type u} [Field k] {G X Y S V : SmoothVariety k}
  {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off U : X.obj.left.Opens} (F : SourceChart q e D off U)

/-- The open of a chart as a subvariety. -/
abbrev chartOpenInclusion (q : prodVariety G S ⟶ prodVariety Y S)
    (e : prodVariety X S ⟶ prodVariety Y S) [IsClosedImmersion (toSchemeHom e)]
    (U : X.obj.left.Opens) :=
  openInclusion (prodVariety G S) (familyOpen q e (prodVarietyFst X S) U)

variable (V) in
/-- A chart times a constant factor, into the preimage of its open. -/
def SourceChart.timesConstant : prodVariety (prodVariety F.source S) V ⟶
    restrictOpen (prodVariety (prodVariety G S) V)
      (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ
        familyOpen q e (prodVarietyFst X S) U) :=
  openLift (prodVarietyMap (F.γ ≫ chartOpenInclusion q e U) V) _ (by
    rw [range_prodVarietyMap]
    rintro t ⟨z, hz⟩
    show toSchemeHom (prodVarietyFst (prodVariety G S) V) t ∈
      familyOpen q e (prodVarietyFst X S) U
    rw [← hz]
    exact (toSchemeHom F.γ z).2)

/-- It lies over the chart times the factor. -/
@[reassoc]
theorem SourceChart.timesConstant_comp :
    F.timesConstant V ≫ openInclusion _ _ = prodVarietyMap (F.γ ≫ chartOpenInclusion q e U) V :=
  openLift_comp _ _ _

/-- It is a closed immersion. -/
theorem SourceChart.isClosedImmersion_timesConstant :
    IsClosedImmersion (toSchemeHom (F.timesConstant V)) := by
  have := F.isClosedImmersion_γ
  have : IsImmersion (toSchemeHom (F.γ ≫ chartOpenInclusion q e U)) :=
    IsImmersion.comp (toSchemeHom F.γ) (toSchemeHom (chartOpenInclusion q e U))
  have : IsImmersion (toSchemeHom (prodVarietyMap (F.γ ≫ chartOpenInclusion q e U) V)) :=
    MorphismProperty.of_isPullback (P := @IsImmersion)
      (isPullback_prodVarietyFst _ _ _ (F.γ ≫ chartOpenInclusion q e U)) ‹_›
  refine isClosedImmersion_openLift _ _ _ ?_
  rw [range_prodVarietyMap]
  rintro t ⟨ht, htU⟩
  exact closure_range_inter_subset _ F.γ
    ⟨map_mem_closure (toSchemeHom (prodVarietyFst (prodVariety G S) V)).continuous ht
      fun s hs => hs, htU⟩

variable (V) in
/-- Forgetting the parameter in a chart times a factor. -/
abbrev SourceChart.forgetParameter :
    prodVariety (prodVariety F.source S) V ⟶ prodVariety F.source V :=
  prodVarietyMap (prodVarietyFst F.source S) V

/-- The products with the parameter are cartesian over the point. -/
theorem isPullback_forgetParameter (Z S V : SmoothVariety k) :
    IsPullback (toSchemeHom (prodVarietyMap (prodVarietyFst Z S) V))
      (toSchemeHom (prodVarietyFst (prodVariety Z S) V ≫ prodVarietySnd Z S))
      (toSchemeHom (toPoint (prodVariety Z V))) (toSchemeHom (toPoint S)) := by
  have h := (isPullback_prodVarietyFst _ _ V (prodVarietyFst Z S)).flip.paste_vert
    (isPullback_prodVariety Z S)
  have e₁ : prodVarietyFst Z V ≫ toPoint Z = toPoint (prodVariety Z V) := hom_ext_point _ _
  rw [← e₁]
  exact h

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {L : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety G S).obj)}
  (hL : IsHolonomicDModule L) (hLD : IsZeroOn L D)
  {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hA : IsHolonomicDModule A)
  {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hB : IsHolonomicDModule B)

variable (L A B) in
/-- The hypothesis that over the chart `L` is the direct image of `A`. -/
abbrev HasChartForm : Prop :=
  Nonempty ((shriekPullback (chartOpenInclusion q e U).hom).obj ((singleFunctor _ 0).obj L) ≅
    (directImage F.γ.hom).obj ((singleFunctor _ 0).obj
      ((modulePullback (prodVarietyFst F.source S ≫ F.point₀).hom).obj A)))

variable (L A B) in
/-- The hypothesis that the external product commutes with the direct image along the chart. -/
abbrev HasClosedExchange : Prop :=
  Nonempty (((externalProduct (restrictOpen (prodVariety G S)
      (familyOpen q e (prodVarietyFst X S) U)).obj V.obj).obj ((pushforwardDModule F.γ.hom).obj
        ((modulePullback (prodVarietyFst F.source S ≫ F.point₀).hom).obj A))).obj B ≅
    (pushforwardDModule (prodVarietyMap F.γ V).hom).obj
      (((externalProduct (prodVariety F.source S).obj V.obj).obj
        ((modulePullback (prodVarietyFst F.source S ≫ F.point₀).hom).obj A)).obj B))

variable (hchart : HasChartForm F L A) (hclosed : HasClosedExchange F A B)

variable (V) in
/-- The inclusion of the open of a chart times the factor. -/
abbrev chartOpenTimes (q : prodVariety G S ⟶ prodVariety Y S)
    (e : prodVariety X S ⟶ prodVariety Y S) [IsClosedImmersion (toSchemeHom e)]
    (U : X.obj.left.Opens) :=
  prodVarietyMap (chartOpenInclusion q e U) V

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hLD in
/-- The external product vanishes off `E × V`. -/
theorem isZeroOn_externalProduct_left :
    IsZeroOn (((externalProduct (prodVariety G S).obj V.obj).obj L).obj B)
      (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ D) := by
  refine isZeroOn_externalProduct (S := (D : Set (prodVariety G S).obj.left)ᶜ) (T := Set.univ)
    D.2.isClosed_compl isClosed_univ
    (fun W hW W' hW' => hLD W' fun t ht => not_not.1 fun h => Set.disjoint_left.1 hW (hW' ht) h)
    (fun W hW W' hW' => ?_) _ (Set.disjoint_left.2 fun t ht h => h.1 ht)
  rw [Set.disjoint_univ] at hW
  refine ⟨fun s t => TopCat.Sheaf.eq_of_locally_eq'
    ⟨_, ((forgetAction V.obj).obj B).isSheaf⟩ (fun x : PEmpty.{1} => x.elim) W' (fun x => x.elim)
    (fun x hx => ?_) s t fun x => x.elim⟩
  exact ((Set.ext_iff.1 hW x).1 (hW' hx)).elim

omit [IsAlgClosed k] in
include hchart in
/-- Over the open of a chart the module is the pushforward of the pullback. -/
theorem nonempty_pullback_chart_iso :
    Nonempty ((modulePullback (chartOpenInclusion q e U).hom).obj L ≅
      (pushforwardDModule F.γ.hom).obj
        ((modulePullback (prodVarietyFst F.source S ≫ F.point₀).hom).obj A)) := by
  have := F.isClosedImmersion_γ
  have : IsClosedImmersion F.γ.hom.left := ‹IsClosedImmersion (toSchemeHom F.γ)›
  have : SmoothOfRelativeDimension 0 (toSchemeHom (chartOpenInclusion q e U)) := inferInstanceAs
    (SmoothOfRelativeDimension 0 (Scheme.Opens.ι _))
  obtain ⟨sj⟩ := nonempty_shriekPullback_single_shift_iso (chartOpenInclusion q e U) 0 L
  obtain ⟨c⟩ := hchart
  obtain ⟨sγ⟩ := nonempty_directImage_singleObj_iso F.γ.hom
    ((modulePullback (prodVarietyFst F.source S ≫ F.point₀).hom).obj A)
  exact ⟨(singleFunctor _ 0).preimageIso
    (((shiftFunctorZero _ ℤ).app _).symm ≪≫ sj.symm ≪≫ c ≪≫ sγ)⟩

omit [IsAlgClosed k] in
include hchart hclosed in
/-- Over the open of a chart times the factor the external product is the pushforward of the
pullback of `A ⊠ B`. -/
theorem nonempty_pullback_pairs_iso :
    Nonempty ((modulePullback (chartOpenTimes V q e U).hom).obj
        (((externalProduct (prodVariety G S).obj V.obj).obj L).obj B) ≅
      (pushforwardDModule (prodVarietyMap F.γ V).hom).obj
        ((modulePullback (prodVarietyMap (prodVarietyFst F.source S ≫ F.point₀) V).hom).obj
          (((externalProduct X.obj V.obj).obj A).obj B))) := by
  obtain ⟨mj⟩ := nonempty_pullback_chart_iso F hchart
  obtain ⟨cl⟩ := hclosed
  exact ⟨(((externalProductBaseExchange (Y := V.obj)
      (chartOpenInclusion q e U).hom).app L).app B).symm ≪≫
    ((externalProduct _ V.obj).mapIso mj).app B ≪≫ cl ≪≫
    (pushforwardDModule _).mapIso
      (((externalProductBaseExchange (Y := V.obj)
        (prodVarietyFst F.source S ≫ F.point₀).hom).app A).app B)⟩

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Over the preimage of the open a point is off `E × V` or on the chart. -/
theorem SourceChart.cover_timesConstant
    (p : (restrictOpen (prodVariety (prodVariety G S) V)
      (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ
        familyOpen q e (prodVarietyFst X S) U)).obj.left) :
    Scheme.Opens.ι _ p ∈ toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ D ∨
      p ∈ Set.range (toSchemeHom (F.timesConstant V)) := by
  refine or_iff_not_imp_left.2 fun hp => ?_
  obtain ⟨z, hz⟩ := (F.cover _ p.2).resolve_left hp
  obtain ⟨z', hz'⟩ : Scheme.Opens.ι _ p ∈
      Set.range (toSchemeHom (prodVarietyMap (F.γ ≫ chartOpenInclusion q e U) V)) := by
    rw [range_prodVarietyMap]
    exact ⟨z, hz⟩
  refine ⟨z', (Scheme.Opens.ι _).isOpenEmbedding.injective ?_⟩
  rw [← hz', ← F.timesConstant_comp]
  rfl

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The chart times the factor factors through the open times the factor. -/
theorem SourceChart.timesConstant_factor :
    F.timesConstant V ≫ openInclusion _ _ = prodVarietyMap F.γ V ≫ chartOpenTimes V q e U := by
  rw [F.timesConstant_comp]
  exact ObjectProperty.hom_ext _ (prod.map_map _ _ _ _ |>.trans
    (congrArg _ (Category.comp_id _))).symm

omit [IsAlgClosed k] [IsClosedImmersion (toSchemeHom e)] in
include I in
/-- The inverse image of a module which over an open immersion is the direct image along a closed
immersion. -/
theorem nonempty_shriekPullback_comp_iso_of_pushforward {C T₀ T₁ : SmoothVariety k} (g : C ⟶ T₀)
    [IsClosedImmersion (toSchemeHom g)] (j : T₀ ⟶ T₁) [SmoothOfRelativeDimension 0 (toSchemeHom j)]
    {K : SheafOfModules.{u} (differentialOperatorSheaf T₁.obj)} (hK : IsHolonomicDModule K)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf C.obj)} (hM' : IsHolonomicDModule M')
    (a : (modulePullback j.hom).obj K ≅ (pushforwardDModule g.hom).obj M') :
    Nonempty ((shriekPullback (g ≫ j).hom).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ 0).obj M') := by
  have : IsClosedImmersion g.hom.left := ‹IsClosedImmersion (toSchemeHom g)›
  obtain ⟨sV⟩ := nonempty_shriekPullback_single_shift_iso j 0 K
  obtain ⟨sγ⟩ := nonempty_directImage_singleObj_iso g.hom M'
  obtain ⟨pc⟩ := P.nonempty_holPullComp g j
  obtain ⟨adj, _⟩ := I.closedAdj g ‹_›
  let K₀ : Hol.{w} T₁ := ⟨_, holonomicComplexes_of_module hK⟩
  let N : Hol.{w} C := ⟨_, holonomicComplexes_of_module hM'⟩
  let f : (P.holPull j).obj K₀ ≅ (P.holPush g).obj N :=
    (holonomicComplexes _).fullyFaithfulι.preimageIso
      (sV ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫ (singleFunctor _ 0).mapIso a ≪≫ sγ.symm)
  exact ⟨(holonomicComplexes _).ι.mapIso ((pc.app K₀).symm ≪≫
    (P.holPull g).mapIso f ≪≫ (asIso adj.unit).symm.app _)⟩

variable (d δ : ℕ) [SmoothOfRelativeDimension δ S.obj.hom]
  (hd : SmoothOfRelativeDimension d F.point₀.hom.left)

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hd in
/-- The map of a chart times the factor to `X ⨯ V` is smooth of dimension `δ + d`. -/
theorem SourceChart.smoothOfRelativeDimension_timesConstant :
    SmoothOfRelativeDimension (δ + d)
      (prodVarietyMap (prodVarietyFst F.source S ≫ F.point₀) V).hom.left := by
  have := smoothOfRelativeDimension_prodVarietyFst (S := S) δ F.source
  have : SmoothOfRelativeDimension (δ + d)
      (toSchemeHom (prodVarietyFst F.source S ≫ F.point₀)) :=
    smoothOfRelativeDimension_comp (n := δ) (m := d) _ _
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := δ + d)).of_isPullback
    (isPullback_prodVarietyFst _ _ _ (prodVarietyFst F.source S ≫ F.point₀)) this

include d δ hd in
include I hL hLD hA hB hchart hclosed in
/-- **The local form of the module of pairs**: over the preimage of the open of a chart, the direct
image of the pullback of `A ⊠ B`. -/
theorem nonempty_pull_externalProduct_chart_iso :
    Nonempty ((shriekPullback (openInclusion (prodVariety (prodVariety G S) V)
        (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ
          familyOpen q e (prodVarietyFst X S) U)).hom).obj
          ((singleFunctor _ 0).obj (((externalProduct (prodVariety G S).obj V.obj).obj L).obj B)) ≅
      (directImage (F.timesConstant V).hom).obj ((singleFunctor _ 0).obj
        ((modulePullback (prodVarietyMap (prodVarietyFst F.source S ≫ F.point₀) V).hom).obj
          (((externalProduct X.obj V.obj).obj A).obj B)))) := by
  have := F.isClosedImmersion_γ
  have := F.isClosedImmersion_timesConstant (V := V)
  have : IsClosedImmersion (toSchemeHom (prodVarietyMap F.γ V)) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_prodVarietyFst _ _ _ F.γ) ‹_›
  have : SmoothOfRelativeDimension 0 (toSchemeHom (chartOpenInclusion q e U)) := inferInstanceAs
    (SmoothOfRelativeDimension 0 (Scheme.Opens.ι _))
  have : SmoothOfRelativeDimension 0 (toSchemeHom (chartOpenTimes V q e U)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 0)).of_isPullback
      (isPullback_prodVarietyFst _ _ _ (chartOpenInclusion q e U)) ‹_›
  obtain ⟨a⟩ := nonempty_pullback_pairs_iso F hchart hclosed
  have := F.smoothOfRelativeDimension_timesConstant (V := V) d δ hd
  have := SmoothOfRelativeDimension.smooth (δ + d)
    (prodVarietyMap (prodVarietyFst F.source S ≫ F.point₀) V).hom.left
  have hM' := isHolonomicDModule_transferPullback
    (prodVarietyMap (prodVarietyFst F.source S ≫ F.point₀) V).hom
    (isHolonomicDModule_externalProduct (prodVariety X V).property.1 hA hB)
  have hK := isHolonomicDModule_externalProduct (prodVariety (prodVariety G S) V).property.1 hL hB
  obtain ⟨f⟩ := nonempty_shriekPullback_comp_iso_of_pushforward I (prodVarietyMap F.γ V)
    (chartOpenTimes V q e U) hK hM' a
  rw [← F.timesConstant_factor] at f
  exact nonempty_pull_iso_directImage_of_support I _ (F.timesConstant V) hK
    (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ D) F.cover_timesConstant
    (isZeroOn_externalProduct_left hLD) f

variable (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hq he in
/-- A chart times the factor is a product with the parameters over the point. -/
theorem SourceChart.isPullback_timesConstant :
    IsPullback (toSchemeHom (F.forgetParameter V))
      (toSchemeHom (F.timesConstant V ≫ openInclusion _ _ ≫
        prodVarietyFst (prodVariety G S) V ≫ prodVarietySnd G S))
      (toSchemeHom (toPoint (prodVariety F.source V))) (toSchemeHom (toPoint S)) := by
  have e₁ : F.timesConstant V ≫ openInclusion _ _ ≫
        prodVarietyFst (prodVariety G S) V ≫ prodVarietySnd G S =
      prodVarietyFst (prodVariety F.source S) V ≫ prodVarietySnd F.source S := by
    rw [F.timesConstant_comp_assoc]
    refine ObjectProperty.hom_ext _ ?_
    show prod.map _ (𝟙 _) ≫ prod.fst ≫ prod.snd = prod.fst ≫ prod.snd
    rw [prod.map_fst_assoc]
    exact congrArg (prod.fst ≫ ·) (congrArg (fun f => f.hom) (F.γ_snd hq he))
  rw [e₁]
  exact isPullback_forgetParameter F.source S V

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hq he in
/-- The opens of the cover meet a chart times the factor in products with the parameters. -/
theorem SourceChart.preimage_timesConstant (U'' : X.obj.left.Opens) :
    ∃ V', toSchemeHom (F.timesConstant V ≫ openInclusion _ _) ⁻¹ᵁ
        (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ
          familyOpen q e (prodVarietyFst X S) U'') =
      toSchemeHom (F.forgetParameter V) ⁻¹ᵁ V' := by
  refine ⟨toSchemeHom (prodVarietyFst F.source V) ⁻¹ᵁ (toSchemeHom F.point₀ ⁻¹ᵁ U''), ?_⟩
  have h₁ := (F.toFamilyChart hq he).preimage_familyOpen U''
  have e₁ : (F.timesConstant V ≫ openInclusion _ _) ≫ prodVarietyFst (prodVariety G S) V =
      prodVarietyFst (prodVariety F.source S) V ≫ (F.γ ≫ chartOpenInclusion q e U) := by
    rw [F.timesConstant_comp]
    exact ObjectProperty.hom_ext _ (prod.map_fst _ _)
  have e₂ : F.forgetParameter V ≫ prodVarietyFst F.source V =
      prodVarietyFst (prodVariety F.source S) V ≫ prodVarietyFst F.source S :=
    ObjectProperty.hom_ext _ (prod.map_fst _ _)
  have h₂ : toSchemeHom (F.γ ≫ chartOpenInclusion q e U) ⁻¹ᵁ
        familyOpen q e (prodVarietyFst X S) U'' =
      toSchemeHom (prodVarietyFst F.source S) ⁻¹ᵁ (toSchemeHom F.point₀ ⁻¹ᵁ U'') := h₁
  refine Opens.ext (Set.ext fun t => ?_)
  show toSchemeHom ((F.timesConstant V ≫ openInclusion _ _) ≫
      prodVarietyFst (prodVariety G S) V) t ∈ familyOpen q e (prodVarietyFst X S) U'' ↔
    toSchemeHom F.point₀ (toSchemeHom (F.forgetParameter V ≫ prodVarietyFst F.source V) t) ∈ U''
  rw [e₁, e₂]
  exact iff_of_eq (congrArg (fun W : Opens _ => toSchemeHom
    (prodVarietyFst (prodVariety F.source S) V) t ∈ W) h₂)

include I hL hLD hA hB hchart hclosed d δ hd in
/-- The local form with the parameter forgotten. -/
theorem nonempty_restrict_externalProduct_iso (K : Hol.{w} (prodVariety (prodVariety G S) V))
    (hK : K.obj = (singleFunctor
      (SheafOfModules (differentialOperatorSheaf (prodVariety (prodVariety G S) V).obj)) 0).obj
      (((externalProduct (prodVariety G S).obj V.obj).obj L).obj B))
    (AB : Hol.{w} (prodVariety X V))
    (hAB : AB.obj = (singleFunctor
      (SheafOfModules (differentialOperatorSheaf (prodVariety X V).obj)) 0).obj
        (((externalProduct X.obj V.obj).obj A).obj B)) :
    Nonempty ((P.holPull (openInclusion (prodVariety (prodVariety G S) V)
        (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ
          familyOpen q e (prodVarietyFst X S) U))).obj K ≅
      (P.holPush (F.timesConstant V)).obj ((P.holPull (F.forgetParameter V)).obj
        (((P.holPull (prodVarietyMap F.point₀ V)).obj AB)⟦(-(δ + d : ℕ) : ℤ)⟧))) := by
  obtain ⟨f⟩ := nonempty_pull_externalProduct_chart_iso F I hL hLD hA hB hchart hclosed d δ hd
  have := F.smoothOfRelativeDimension_timesConstant (V := V) d δ hd
  let g := prodVarietyMap (prodVarietyFst F.source S ≫ F.point₀) V
  have : SmoothOfRelativeDimension (δ + d) (toSchemeHom g) := this
  obtain ⟨s⟩ := nonempty_shriekPullback_single_shift_iso g (δ + d)
    (((externalProduct X.obj V.obj).obj A).obj B)
  obtain ⟨pc⟩ := P.nonempty_holPullComp (F.forgetParameter V) (prodVarietyMap F.point₀ V)
  have hg : F.forgetParameter V ≫ prodVarietyMap F.point₀ V = g :=
    ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _)))
  let n : ℤ := -(δ + d : ℕ)
  let c : ((P.holPull g).obj AB).obj⟦n⟧ ≅ (singleFunctor _ 0).obj ((modulePullback g.hom).obj
      (((externalProduct X.obj V.obj).obj A).obj B)) :=
    (shiftFunctor _ n).mapIso ((shriekPullback g.hom).mapIso (eqToIso hAB) ≪≫ s) ≪≫
      (shiftFunctorCompIsoId _ ((δ + d : ℕ) : ℤ) n (by omega)).app _
  let b : (P.holPull (F.forgetParameter V)).obj
      (((P.holPull (prodVarietyMap F.point₀ V)).obj AB)⟦n⟧) ≅ ((P.holPull g).obj AB)⟦n⟧ :=
    ((P.holPull _).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
      (pc.app AB ≪≫ eqToIso (congrArg (fun g => (P.holPull g).obj AB) hg))
  exact ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso
    ((shriekPullback _).mapIso (eqToIso hK) ≪≫ f ≪≫ (directImage _).mapIso
      ((holonomicComplexes _).ι.mapIso b ≪≫
        ((holonomicComplexes _).ι.commShiftIso n).app _ ≪≫ c).symm)⟩

omit F [IsClosedImmersion (toSchemeHom e)] in
include hL hLD hB in
/-- The module of pairs vanishes on the preimage of `D`. -/
theorem vanishesOn_externalProduct (K : Hol.{w} (prodVariety (prodVariety G S) V))
    (hK : K.obj = (singleFunctor
      (SheafOfModules (differentialOperatorSheaf (prodVariety (prodVariety G S) V).obj)) 0).obj
      (((externalProduct (prodVariety G S).obj V.obj).obj L).obj B)) :
    I.operations.vanishesOn (prodVariety (prodVariety G S) V)
      (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ D) K :=
  (vanishesOn_single_iff I (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ D) K
    (isHolonomicDModule_externalProduct (prodVariety (prodVariety G S) V).property.1
      hL hB).isQuasicoherent
    (eqToIso hK)).2 (isZeroOn_externalProduct_left hLD)

variable (P) in
/-- Over `j` the object `M` is the direct image along `t` of the inverse image of `N` along `f`.
It is a definition so that the kernel compares its arguments, not its body. -/
private def HasPullPushForm {T₀ T₁ C C' : SmoothVariety k} (j : T₀ ⟶ T₁) (t : C ⟶ T₀)
    (f : C ⟶ C') (M : Hol.{w} T₁) (N : Hol.{w} C') : Prop :=
  Nonempty ((P.holPull j).obj M ≅ (P.holPush t).obj ((P.holPull f).obj N))

omit F [IsClosedImmersion (toSchemeHom e)] in
/-- Charts that are products give a constant direct image, read in the inverse and direct images
of holonomic complexes. -/
private theorem constant_push_of_holCharts {T : SmoothVariety k}
    [(I.operations.pull (toPoint S)).Full] (π : T ⟶ S) {M : Hol.{w} T} (W₀ : T.obj.left.Opens)
    (hM : I.operations.vanishesOn T W₀ M) {κ : Type*} [Finite κ] {W : κ → T.obj.left.Opens}
    {T₁ C : κ → SmoothVariety k} {j : ∀ i, T₁ i ⟶ restrictOpen T (W i)} {f : ∀ i, T₁ i ⟶ C i}
    {Z : ∀ i, Hol.{w} (C i)}
    (hsq : ∀ i, IsPullback (toSchemeHom (f i))
      (toSchemeHom (j i ≫ openInclusion T (W i) ≫ π)) (toSchemeHom (toPoint (C i)))
      (toSchemeHom (toPoint S)))
    (h : ∀ i, HasPullPushForm P (openInclusion T (W i)) (j i) (f i) M (Z i))
    (hprod : ∀ i (U : T.obj.left.Opens), U = W₀ ∨ U ∈ Set.range W → ∃ V',
      toSchemeHom (j i ≫ openInclusion T (W i)) ⁻¹ᵁ U = toSchemeHom (f i) ⁻¹ᵁ V')
    (hcover : ∀ p, p ∈ W₀ ∨ ∃ i, p ∈ W i) :
    constantObjects I.operations S ((P.holPush π).obj M) :=
  constant_push_of_charts I.operations π W₀ hM W j f Z hsq h hprod hcover

omit F in
include I hL hLD hA hB d δ hq he in
/-- **The direct image to the parameter of the module of pairs is constant.** -/
theorem constant_push_externalProduct [(I.operations.pull (toPoint S)).Full]
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i))
    (hd : ∀ i, SmoothOfRelativeDimension d (F i).point₀.hom.left)
    (hchart : ∀ i, HasChartForm (F i) L A)
    (hclosed : ∀ i, HasClosedExchange (F i) A B)
    (K : Hol.{w} (prodVariety (prodVariety G S) V))
    (hK : K.obj = (singleFunctor
      (SheafOfModules (differentialOperatorSheaf (prodVariety (prodVariety G S) V).obj)) 0).obj
      (((externalProduct (prodVariety G S).obj V.obj).obj L).obj B)) :
    constantObjects I.operations S
      ((P.holPush (prodVarietyFst (prodVariety G S) V ≫ prodVarietySnd G S)).obj K) := by
  have hAB := holonomicComplexes_of_module (X := (prodVariety X V).obj)
    (isHolonomicDModule_externalProduct (prodVariety X V).property.1 hA hB)
  have hform := fun i => show HasPullPushForm P _ _ _ _ _ from
    nonempty_restrict_externalProduct_iso (F i) I hL hLD hA hB (hchart i) (hclosed i)
      d δ (hd i) K hK ⟨_, hAB⟩ rfl
  refine constant_push_of_holCharts I
    (prodVarietyFst (prodVariety G S) V ≫ prodVarietySnd G S)
    (toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ
      familyOpen q e (prodVarietyFst X S) U₀) (M := K) ?_
    (j := fun i => (F i).timesConstant V) (f := fun i => (F i).forgetParameter V)
    (fun i => (F i).isPullback_timesConstant hq he)
    hform (fun i U' hU' => ?_) fun t => ?_
  · exact I.operations.vanishesOn_mono
      (U := toSchemeHom (prodVarietyFst (prodVariety G S) V) ⁻¹ᵁ D)
      (fun t ht => hsupp _ ht) (vanishesOn_externalProduct I hL hLD hB K hK)
  · rcases hU' with rfl | ⟨i', rfl⟩ <;> exact (F i).preimage_timesConstant hq he _
  · exact mem_familyOpen_or_exists hcover
      (toSchemeHom (prodVarietyFst (prodVariety G S) V) t)

omit F in
include I hA hB d δ hq he in
/-- **The module of pairs of the lift of a family has constant direct image.** -/
theorem constant_push_externalProduct_supportedLift [(I.operations.pull (toPoint S)).Full]
    (E : Closeds (prodVariety G S).obj.left.toTopCat) (hDE : D = E.compl)
    (hM : I.operations.vanishesOn X off (⟨_, holonomicComplexes_of_module hA⟩ : Hol.{w} X))
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i))
    (hd : ∀ i, SmoothOfRelativeDimension d (F i).point₀.hom.left)
    (hclosed : ∀ i, HasClosedExchange (F i) A B)
    (K : Hol.{w} (prodVariety (prodVariety G S) V))
    (hK : K.obj = (singleFunctor
      (SheafOfModules (differentialOperatorSheaf (prodVariety (prodVariety G S) V).obj)) 0).obj
        (((externalProduct (prodVariety G S).obj V.obj).obj
          (supportedLift E d A (q := q) (e := e))).obj B)) :
    constantObjects I.operations S
      ((P.holPush (prodVarietyFst (prodVariety G S) V ≫ prodVarietySnd G S)).obj K) := by
  obtain ⟨hL, hv, hc⟩ := exists_supportedLift_localForm P I hq he E D hDE hA d δ hM U₀ hsupp U
    hcover F hd
  have hL' : IsHolonomicDModule (supportedLift E d A (q := q) (e := e)) :=
    ObjectProperty.prop_of_iso IsHolonomicDModule
      ((singleFunctorCompHomologyFunctorIso _ 0).app _) (hL.2 0)
  exact constant_push_externalProduct I hL'
    ((vanishesOn_single_iff I D ⟨_, hL⟩ hL'.isQuasicoherent (Iso.refl _)).1 hv) hA hB d δ hq he U₀
    hsupp U hcover F hd hc hclosed K hK

end SatakePackage.LanglandsSatake

end
