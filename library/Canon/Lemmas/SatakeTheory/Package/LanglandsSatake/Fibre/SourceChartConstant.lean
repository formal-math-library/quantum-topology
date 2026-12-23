import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DegreeBounds
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportFunctor
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading

/-!
# The lift of a family is constant over the parameter

Let `E` be a closed set of `G ⨯ S`, `q` and `e` the maps of a family over `S` and let source charts
be given over a cover of the support of a complex `M` on `X`. The sections with support on `E` of
`q^! e_* fst^! M` have constant direct image to `S`, and over a chart they are the direct image of
`M` pulled back to the source. If the sources are smooth of dimension `d` over `X` and `M` is a
module, they are, up to shift, the module in degree `-d` of the lift of the family, whose direct
image to `S` is therefore constant.

## Main results

* `LanglandsSatake.constant_push_supportedSections`
* `LanglandsSatake.nonempty_pull_supportedSections_iso`: the local form.
* `LanglandsSatake.constant_push_supportedLift`: the case of a module.
* `LanglandsSatake.exists_supportedLift_localForm`: the lift over a chart.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace ClassicalLanglands
  DerivedGeometry ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Shifts

variable {C₀ C₁ C₂ C₃ M₀ M₁ : Type*} [Category C₀] [Category C₁] [Category C₂] [Category C₃]
  [Category M₀] [Category M₁] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift C₃ ℤ]

/-- Functors that commute with shifts, applied to an object that is a shifted one. -/
theorem nonempty_iso_shift_of_iso {a a' : C₀ ⥤ C₁} (b : C₁ ⥤ C₂) [b.CommShift ℤ] (c : C₂ ⥤ C₃)
    [c.CommShift ℤ] {n : ℤ} (α : a ≅ a' ⋙ shiftFunctor C₁ n) {S : M₀ ⥤ C₀} {S' : M₁ ⥤ C₁}
    {m : M₀ ⥤ M₁} (β : S ⋙ a' ≅ m ⋙ S') {M : M₀} {K : C₂}
    (s : Nonempty (b.obj (S'.obj (m.obj M)) ≅ K)) :
    Nonempty (c.obj (b.obj (a.obj (S.obj M))) ≅ (c.obj K)⟦n⟧) :=
  s.map fun s => c.mapIso (b.mapIso (α.app (S.obj M) ≪≫ (shiftFunctor C₁ n).mapIso (β.app M)) ≪≫
    (b.commShiftIso n).app _ ≪≫ (shiftFunctor C₂ n).mapIso s) ≪≫ (c.commShiftIso n).app K

variable (P : ObjectProperty C₁) [P.IsStableUnderShift ℤ]

/-- An isomorphism with a shift in a full subcategory, read on the objects. -/
theorem nonempty_obj_iso_shift {A B : P.FullSubcategory} {n : ℤ} (u : Nonempty (A ≅ B⟦n⟧)) :
    Nonempty (A.obj ≅ B.obj⟦n⟧) :=
  u.map fun u => P.ι.mapIso u ≪≫ (P.ι.commShiftIso n).app B

/-- An isomorphism with a shift between objects of a full subcategory. -/
theorem nonempty_iso_shift_of_obj {A B : P.FullSubcategory} {n : ℤ}
    (t : Nonempty (A.obj ≅ B.obj⟦n⟧)) : Nonempty (A ≅ B⟦n⟧) :=
  t.map fun t => P.fullyFaithfulι.preimageIso (t ≪≫ ((P.ι.commShiftIso n).app B).symm)

end Shifts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A smooth variety is smooth. -/
theorem smooth_smoothVariety (Z : SmoothVariety k) : Smooth Z.obj.hom :=
  Z.property.1

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A product of smooth varieties is smooth. -/
theorem smooth_prodObj (A B : SmoothVariety k) : Smooth (A.obj ⨯ B.obj).hom :=
  (prodVariety A B).property.1

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A product of smooth varieties is quasi-compact. -/
theorem quasiCompact_prodObj (A B : SmoothVariety k) : QuasiCompact (A.obj ⨯ B.obj).hom :=
  (prodVariety A B).property.2.2

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj

/-- The sections with support on a closed set, as a holonomic complex. -/
@[reducible] def holSupportedSections {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat)
    (N : Hol.{w} Z) : Hol.{w} Z :=
  ⟨_, holonomicComplexes_derivedSupportedSections E N.property⟩

/-- The inclusion of the sections with support. -/
@[reducible] def holSupportedSectionsι {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat)
    (N : Hol.{w} Z) : holSupportedSections E N ⟶ N :=
  ObjectProperty.homMk ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N.obj)

variable (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

/-- The sections with support on `E` vanish on the complement of `E`. -/
theorem vanishesOn_holSupportedSections {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat)
    (D : Z.obj.left.Opens) (hD : D = E.compl) (N : Hol.{w} Z) :
    I.operations.vanishesOn Z D (holSupportedSections E N) := by
  subst hD
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
    ((isZero_shriekPullback_openInclusion_iff Z D (holSupportedSections E N).property).2
      (supportOutside_derivedSupportedSections E (differentialOperatorSheaf Z.obj) N.obj))

variable {G X Y S : SmoothVariety k} {q : prodVariety G S ⟶ prodVariety Y S}
  {e : prodVariety X S ⟶ prodVariety Y S} [IsClosedImmersion (toSchemeHom e)]
  (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (E : Closeds (prodVariety G S).obj.left.toTopCat) (D : (prodVariety G S).obj.left.Opens)
  (hDE : D = E.compl) {off : X.obj.left.Opens}

/-- The complex whose sections with support give the lift of the family. -/
@[reducible] def familyTransfer (M : Hol.{w} X) : Hol.{w} (prodVariety G S) :=
  (P.holPull q).obj ((P.holPush e).obj ((P.holPull (prodVarietyFst X S)).obj M))

omit [IsClosedImmersion (toSchemeHom e)] in
/-- At the points off the complement of `E` the inclusion of the sections with support is
invertible. -/
theorem isIso_pull_holSupportedSectionsι (M : Hol.{w} X) (hDE : D = E.compl)
    (x : point (k := k) ⟶ prodVariety G S) (hx : pointImage x ∉ D) :
    IsIso ((P.holPull x).map (holSupportedSectionsι E (familyTransfer P (q := q) (e := e) M))) :=
  isIso_holPull_map_supportedSectionsι P E _ x (not_not.1 fun h => hx (by rw [hDE]; exact h))

include I hq he hDE in
/-- **The direct image to the parameter of the supported sections is constant.** -/
theorem constant_push_supportedSections [(I.operations.pull (toPoint S)).Full] {M : Hol.{w} X}
    (hM : I.operations.vanishesOn X off M) (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i)) :
    constantObjects I.operations S ((P.holPush (prodVarietySnd G S)).obj
      (holSupportedSections E (familyTransfer P (q := q) (e := e) M))) :=
  constant_push_of_sourceCharts P I hq he hM (holSupportedSectionsι E _)
    (vanishesOn_holSupportedSections P I E D hDE _)
    (isIso_pull_holSupportedSectionsι P E D M hDE) U₀ hsupp U hcover F

include I in
omit [IsClosedImmersion (toSchemeHom e)] in
/-- An isomorphism into the direct image along a map equal to an identity, read without it. -/
theorem nonempty_iso_of_push_id {A B C T T' V Z : SmoothVariety k} (hA : A = C) (hB : B = C)
    (hT : T = T') {f : A ⟶ B} (hf : HEq f (𝟙 C)) {l : A ⟶ X} {l' : C ⟶ X} (hl : HEq l l')
    {a : T ⟶ B} {a' : T' ⟶ C} (ha : HEq a a') {b : T ⟶ V} {b' : T' ⟶ V} (hb : HEq b b')
    {R : Hol.{w} Z ⥤ Hol.{w} V} {N : Hol.{w} Z} {M : Hol.{w} X}
    (c : Nonempty (R.obj ((P.holPush (𝟙 Z)).obj N) ≅
      (P.holPush b).obj ((P.holPull a).obj ((P.holPush f).obj ((P.holPull l).obj M))))) :
    Nonempty (R.obj N ≅ (P.holPush b').obj ((P.holPull a').obj ((P.holPull l').obj M))) := by
  subst hA hB hT
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain ⟨i⟩ : Nonempty (P.holPush (𝟙 Z) ≅ 𝟭 _) := I.operations.push_id Z
  obtain ⟨i'⟩ : Nonempty (P.holPush (𝟙 B) ≅ 𝟭 _) := I.operations.push_id B
  exact c.map fun c => R.mapIso (i.symm.app N) ≪≫ c ≪≫
    (P.holPush b).mapIso ((P.holPull a).mapIso (i'.app ((P.holPull l).obj M)))

include I hq he hDE in
/-- **The local form of the supported sections** on a source chart. -/
theorem nonempty_pull_supportedSections_iso {M : Hol.{w} X}
    (hM : I.operations.vanishesOn X off M) {U : X.obj.left.Opens}
    (F : SourceChart q e D off U) :
    Nonempty ((P.holPull (openInclusion (prodVariety G S)
        (familyOpen q e (prodVarietyFst X S) U))).obj
          (holSupportedSections E (familyTransfer P (q := q) (e := e) M)) ≅
      (P.holPush F.γ).obj ((P.holPull (prodVarietyFst F.source S)).obj
        ((P.holPull F.point₀).obj M))) :=
  nonempty_iso_of_push_id P I (by exact rfl) (by exact rfl) (by exact rfl) (by exact HEq.rfl)
    (by exact HEq.rfl) (by exact HEq.rfl) (by exact HEq.rfl)
    ((F.toFamilyChart hq he).nonempty_restrict_iso P I hM (holSupportedSectionsι E _)
      (vanishesOn_holSupportedSections P I E D hDE _)
      (isIso_pull_holSupportedSectionsι P E D M hDE)
      ⟨eqToIso (congrArg (fun g => (P.holPull g).obj M) (Category.id_comp _))⟩)

variable {M₀ : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  (hM₀ : IsHolonomicDModule M₀) (d δ : ℕ) [SmoothOfRelativeDimension δ S.obj.hom]

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The projection forgetting the parameter is smooth of the dimension of the parameters. -/
theorem smoothOfRelativeDimension_prodVarietyFst (Z : SmoothVariety k) :
    SmoothOfRelativeDimension δ (prodVarietyFst Z S).hom.left := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := δ)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension δ)
    (isPullback_prodVariety Z S).flip ‹_›

include I hq he hDE in
/-- **The supported sections of a module are in the single degree `-(d + δ)`.** -/
theorem isGE_isLE_supportedSections {M : Hol.{w} X} (hM : I.operations.vanishesOn X off M)
    (hM0 : M.obj.IsGE 0) (hM0' : M.obj.IsLE 0) (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*}
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i))
    (hd : ∀ i, SmoothOfRelativeDimension d (F i).point₀.hom.left) :
    (holSupportedSections E (familyTransfer P (q := q) (e := e) M)).obj.IsGE (-(d + δ : ℤ)) ∧
      (holSupportedSections E (familyTransfer P (q := q) (e := e) M)).obj.IsLE (-(d + δ : ℤ)) := by
  let A := holSupportedSections E (familyTransfer P (q := q) (e := e) M)
  let V : Option κ → (prodVariety G S).obj.left.Opens :=
    fun o => o.elim D fun i => familyOpen q e (prodVarietyFst X S) (U i)
  have hV : ∀ o, ∃ x, o ∈ V x := fun o => by
    by_cases ho : o ∈ familyOpen q e (prodVarietyFst X S) U₀
    · exact ⟨none, hsupp o ho⟩
    · obtain ⟨b, hb, hb₀⟩ : ∃ b, toSchemeHom e b = toSchemeHom q o ∧
          toSchemeHom (prodVarietyFst X S) b ∉ U₀ := by
        rw [mem_familyOpen] at ho
        push Not at ho
        exact ho
      obtain ⟨i, hi⟩ := (hcover _).resolve_left hb₀
      exact ⟨some i, (mem_familyOpen _ _ _).2 fun b' hb' =>
        (toSchemeHom e).isClosedEmbedding.injective (hb'.trans hb.symm) ▸ hi⟩
  have key : ∀ x, ((P.holPull (openInclusion _ (V x))).obj A).obj.IsGE (-(d + δ : ℤ)) ∧
      ((P.holPull (openInclusion _ (V x))).obj A).obj.IsLE (-(d + δ : ℤ)) := by
    rintro (- | i)
    · have hz := (holonomicComplexes _).ι.map_isZero
        (vanishesOn_holSupportedSections P I E D hDE (familyTransfer P (q := q) (e := e) M))
      exact ⟨TStructure.t.isGE_of_isZero hz _, TStructure.t.isLE_of_isZero hz _⟩
    · obtain ⟨c⟩ := nonempty_pull_supportedSections_iso P I hq he E D hDE hM (F i)
      have := (F i).isClosedImmersion_γ
      have := hd i
      have := smoothOfRelativeDimension_prodVarietyFst (S := S) δ (F i).source
      have a₁ := isGE_holPush_of_closedImmersion P (F i).γ _ _ (isGE_holPull_of_smooth P
        (prodVarietyFst (F i).source S) δ _ _ (isGE_holPull_of_smooth P (F i).point₀ d M 0 hM0))
      have a₂ := isLE_holPush_of_closedImmersion P (F i).γ _ _ (isLE_holPull_of_smooth P
        (prodVarietyFst (F i).source S) δ _ _ (isLE_holPull_of_smooth P (F i).point₀ d M 0 hM0'))
      rw [show (0 : ℤ) + -(d : ℤ) + -(δ : ℤ) + 0 = -(d + δ : ℤ) by omega] at a₁ a₂
      exact ⟨@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          ((holonomicComplexes _).ι.mapIso c).symm _ a₁,
        @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          ((holonomicComplexes _).ι.mapIso c).symm _ a₂⟩
  exact ⟨isGE_of_cover P I V hV A _ fun x => (key x).1,
    isLE_of_cover P I V hV A _ fun x => (key x).2⟩

omit [IsAlgClosed k] in
include hM₀ in
/-- The transfer of a module is the module of its pullback pushed forward, shifted by `δ`. -/
theorem nonempty_familyTransfer_iso :
    Nonempty ((familyTransfer P (q := q) (e := e)
        (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X)).obj ≅
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj ((pushforwardDModule e.hom).obj
        ((modulePullback (prodVarietyFst X S).hom).obj M₀))))⟦(δ : ℤ)⟧) := by
  have := smoothOfRelativeDimension_prodVarietyFst (S := S) δ X
  have := X.property.1
  have := (prodVariety X S).property.1
  have := (prodVariety Y S).property.1
  have := (prodVariety X S).property.2.2
  have : IsClosedImmersion e.hom.left := ‹_›
  have : Smooth (prodVarietyFst X S).hom.left :=
    SmoothOfRelativeDimension.smooth δ (prodVarietyFst X S).hom.left
  exact nonempty_iso_shift_of_iso (directImage e.hom) (shriekPullback q.hom)
    (shriekPullbackSmoothIso (prodVarietyFst X S).hom δ) (derivedInverseImageSingleIso _ 0)
    (nonempty_directImage_singleObj_iso e.hom ((modulePullback (prodVarietyFst X S).hom).obj M₀))

include I in
/-- Shifts of supported parts are supported parts. -/
theorem nonempty_shift_supportedSections_iso
    {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat) (N N₁ : Hol.{w} Z) (n : ℤ)
    (t : N ≅ N₁⟦n⟧) :
    Nonempty (holSupportedSections E N ≅ (holSupportedSections E N₁)⟦n⟧) := by
  let D : Z.obj.left.Opens := E.compl
  have key : ∀ N₀ : Hol.{w} Z, IsSupportPart I.operations D (holSupportedSectionsι E N₀) :=
    fun N₀ => isSupportPart_of_points P I _ (vanishesOn_holSupportedSections P I E D rfl N₀)
      fun x hx => isIso_holPull_map_supportedSectionsι P E N₀ x (not_not.1 hx)
  have h₁ : IsSupportPart I.operations D
      ((shiftFunctor _ n).map (holSupportedSectionsι E N₁) ≫ t.inv) := by
    refine isSupportPart_of_points P I _
      (vanishesOn_shift I.operations (key N₁).vanishesOn n) fun x hx => ?_
    have := isIso_holPull_map_supportedSectionsι P E N₁ x (not_not.1 hx)
    rw [Functor.map_comp]
    have : IsIso ((P.holPull x).map ((shiftFunctor _ n).map (holSupportedSectionsι E N₁))) :=
      (NatIso.isIso_map_iff ((P.holPull x).commShiftIso n) _).2
        ((shiftFunctor _ n).map_isIso ((P.holPull x).map (holSupportedSectionsι E N₁)))
    infer_instance
  exact ⟨(key N).iso h₁⟩

/-- The lift of a family: the cohomology in degree `-d` of the sections with support on `E` of the
inverse image of the pushed forward pullback of a module. -/
@[reducible] def supportedLift (M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)) :=
  (homologyFunctor _ (-(d : ℤ))).obj
    ((derivedSupportedSections E (differentialOperatorSheaf (prodVariety G S).obj)).obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj ((pushforwardDModule e.hom).obj
        ((modulePullback (prodVarietyFst X S).hom).obj M)))))

include I hM₀ in
/-- The supported sections of the transfer of a module are those of its pullback pushed forward,
shifted by `δ`. -/
theorem nonempty_supportedSections_transfer_iso :
    Nonempty ((holSupportedSections E (familyTransfer P (q := q) (e := e)
        (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))).obj ≅
      ((derivedSupportedSections E (differentialOperatorSheaf (prodVariety G S).obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj ((pushforwardDModule e.hom).obj
          ((modulePullback (prodVarietyFst X S).hom).obj M₀)))))⟦(δ : ℤ)⟧) := by
  let M : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM₀⟩
  obtain ⟨t⟩ := nonempty_familyTransfer_iso P (q := q) (e := e) hM₀ δ
  let N₁ : Hol.{w} (prodVariety G S) := ⟨(shriekPullback q.hom).obj ((singleFunctor _ 0).obj
      ((pushforwardDModule e.hom).obj ((modulePullback (prodVarietyFst X S).hom).obj M₀))), by
    refine (holonomicComplexes _).prop_of_iso ?_
      ((holonomicComplexes _).le_shift (-(δ : ℤ)) _ (familyTransfer P (q := q) (e := e) M).property)
    exact (shiftFunctor _ (-(δ : ℤ))).mapIso t ≪≫
      (shiftEquiv (DerivedCategory _) (δ : ℤ)).unitIso.symm.app _⟩
  obtain ⟨t'⟩ := nonempty_iso_shift_of_obj _ (B := N₁) ⟨t⟩
  exact nonempty_obj_iso_shift _ (nonempty_shift_supportedSections_iso P I E
    (familyTransfer P (q := q) (e := e) M) N₁ δ t')

include I hM₀ in
/-- When the supported sections of the transfer are in one degree, the other cohomology of the
lift vanishes. -/
theorem isZero_homology_supportedSections_of_ne
    (hA : (holSupportedSections E (familyTransfer P (q := q) (e := e)
      (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))).obj.IsGE (-(d + δ : ℤ)))
    (hA' : (holSupportedSections E (familyTransfer P (q := q) (e := e)
      (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))).obj.IsLE (-(d + δ : ℤ)))
    (m : ℤ) (hm : m ≠ -(d : ℤ)) :
    IsZero ((homologyFunctor _ m).obj
      ((derivedSupportedSections E (differentialOperatorSheaf (prodVariety G S).obj)).obj
        ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj ((pushforwardDModule e.hom).obj
          ((modulePullback (prodVarietyFst X S).hom).obj M₀)))))) := by
  obtain ⟨u⟩ := nonempty_supportedSections_transfer_iso P I E hM₀ δ (q := q) (e := e)
  refine IsZero.of_iso ?_ (((homologyFunctor _ 0).shiftIso (δ : ℤ) (m - δ) m (by omega)).app _).symm
  refine IsZero.of_iso ?_ ((homologyFunctor _ (m - δ)).mapIso u.symm)
  by_cases h : m < -(d : ℤ)
  · exact isZero_of_isGE _ (-(d + δ : ℤ)) (m - δ) (by omega)
  · exact isZero_of_isLE _ (-(d + δ : ℤ)) (m - δ) (by omega)

include I hM₀ in
/-- **The lift is the supported sections**, shifted to degree zero, when these are in one
degree. -/
theorem nonempty_supportedLift_iso
    (hA : (holSupportedSections E (familyTransfer P (q := q) (e := e)
      (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))).obj.IsGE (-(d + δ : ℤ)))
    (hA' : (holSupportedSections E (familyTransfer P (q := q) (e := e)
      (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))).obj.IsLE (-(d + δ : ℤ))) :
    ∃ hL : holonomicComplexes (prodVariety G S).obj
        ((singleFunctor _ 0).obj (supportedLift E d M₀ (q := q) (e := e))),
      Nonempty ((holSupportedSections E (familyTransfer P (q := q) (e := e)
        (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X)))⟦(-(d + δ : ℤ))⟧ ≅ ⟨_, hL⟩) := by
  let M : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM₀⟩
  let A := holSupportedSections E (familyTransfer P (q := q) (e := e) M)
  obtain ⟨s⟩ := nonempty_iso_single_homology A.obj (-(d + δ : ℤ))
  obtain ⟨u⟩ := nonempty_supportedSections_transfer_iso P I E hM₀ δ (q := q) (e := e)
  let h := (homologyFunctor _ (-(d + δ : ℤ))).mapIso u ≪≫
    ((homologyFunctor _ 0).shiftIso (δ : ℤ) (-(d + δ : ℤ)) (-(d : ℤ)) (by omega)).app _
  have hH := A.property.2 (-(d + δ : ℤ))
  have hL := holonomicComplexes_of_module (ObjectProperty.prop_of_iso IsHolonomicDModule h hH)
  let a : A.obj⟦(-(d + δ : ℤ))⟧ ≅
      (singleFunctor _ 0).obj (supportedLift E d M₀ (q := q) (e := e)) :=
    (shiftFunctor _ (-(d + δ : ℤ))).mapIso s ≪≫
      ((singleFunctors _).shiftIso (-(d + δ : ℤ)) 0 (-(d + δ : ℤ)) (add_zero _)).app _ ≪≫
      (singleFunctor _ 0).mapIso h
  exact ⟨hL, ⟨(holonomicComplexes _).fullyFaithfulι.preimageIso
    (((holonomicComplexes _).ι.commShiftIso (-(d + δ : ℤ))).app A ≪≫ a)⟩⟩

include I hq he hDE hM₀ δ in
/-- **The lift of a family is, up to shift, the supported sections, and its direct image to the
parameter is constant.** -/
theorem constant_push_supportedLift [(I.operations.pull (toPoint S)).Full]
    (hM : I.operations.vanishesOn X off (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i))
    (hd : ∀ i, SmoothOfRelativeDimension d (F i).point₀.hom.left) :
    ∃ hL : holonomicComplexes (prodVariety G S).obj
        ((singleFunctor _ 0).obj (supportedLift E d M₀ (q := q) (e := e))),
      constantObjects I.operations S ((P.holPush (prodVarietySnd G S)).obj ⟨_, hL⟩) :=
  zeta% clean% by
  let M : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM₀⟩
  let A := holSupportedSections E (familyTransfer P (q := q) (e := e) M)
  obtain ⟨hA, hA'⟩ := isGE_isLE_supportedSections P I hq he E D hDE d δ hM
    (inferInstanceAs (((singleFunctor _ 0).obj M₀).IsGE 0))
    (inferInstanceAs (((singleFunctor _ 0).obj M₀).IsLE 0)) U₀ hsupp U hcover F hd
  have hc := constant_push_supportedSections P I hq he E D hDE hM U₀ hsupp U hcover F
  obtain ⟨hL, ⟨a⟩⟩ := nonempty_supportedLift_iso P I E hM₀ d δ hA hA'
  refine ⟨hL, ?_⟩
  have := isTriangulated_constantObjects I.operations (S := S)
  refine (constantObjects I.operations S).prop_of_iso
    (((P.holPush (prodVarietySnd G S)).commShiftIso (-(d + δ : ℤ))).app A).symm ?_ |>
      (constantObjects I.operations S).prop_of_iso ((P.holPush (prodVarietySnd G S)).mapIso a)
  exact (constantObjects I.operations S).le_shift _ _ hc

include I hq he hDE hM₀ δ in
/-- **The lift of a family over a chart** is the direct image of the module pulled back to the
source, and off `E` it vanishes. -/
theorem exists_supportedLift_localForm
    (hM : I.operations.vanishesOn X off (⟨_, holonomicComplexes_of_module hM₀⟩ : Hol.{w} X))
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*}
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i))
    (hd : ∀ i, SmoothOfRelativeDimension d (F i).point₀.hom.left) :
    ∃ hL : holonomicComplexes (prodVariety G S).obj
        ((singleFunctor _ 0).obj (supportedLift E d M₀ (q := q) (e := e))),
      I.operations.vanishesOn (prodVariety G S) D ⟨_, hL⟩ ∧
      ∀ i, Nonempty ((shriekPullback (openInclusion (prodVariety G S)
          (familyOpen q e (prodVarietyFst X S) (U i))).hom).obj
            ((singleFunctor _ 0).obj (supportedLift E d M₀ (q := q) (e := e))) ≅
        (directImage (F i).γ.hom).obj ((singleFunctor _ 0).obj
          ((modulePullback (prodVarietyFst (F i).source S ≫ (F i).point₀).hom).obj M₀))) :=
  zeta% clean% by
  let M : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM₀⟩
  let A := holSupportedSections E (familyTransfer P (q := q) (e := e) M)
  obtain ⟨hA, hA'⟩ := isGE_isLE_supportedSections P I hq he E D hDE d δ hM
    (inferInstanceAs (((singleFunctor _ 0).obj M₀).IsGE 0))
    (inferInstanceAs (((singleFunctor _ 0).obj M₀).IsLE 0)) U₀ hsupp U hcover F hd
  obtain ⟨hL, ⟨a⟩⟩ := nonempty_supportedLift_iso P I E hM₀ d δ hA hA'
  refine ⟨hL, (I.operations.vanishesOn _ D).prop_of_iso a
    (vanishesOn_shift I.operations (vanishesOn_holSupportedSections P I E D hDE _) _),
    fun i => ?_⟩
  obtain ⟨c⟩ := nonempty_pull_supportedSections_iso P I hq he E D hDE hM (F i)
  obtain ⟨pc⟩ := I.operations.pullComp (prodVarietyFst (F i).source S) (F i).point₀
  let g := prodVarietyFst (F i).source S ≫ (F i).point₀
  have := smoothOfRelativeDimension_prodVarietyFst (S := S) δ (F i).source
  have := hd i
  have : SmoothOfRelativeDimension (δ + d) (toSchemeHom g) :=
    smoothOfRelativeDimension_comp (n := δ) (m := d) _ _
  obtain ⟨s⟩ := nonempty_shriekPullback_single_shift_iso g (δ + d) M₀
  let j := openInclusion (prodVariety G S) (familyOpen q e (prodVarietyFst X S) (U i))
  let n : ℤ := -(d + δ : ℤ)
  let b : (P.holPull j).obj ⟨_, hL⟩ ≅ (P.holPush (F i).γ).obj (((P.holPull g).obj M)⟦n⟧) :=
    (P.holPull j).mapIso a.symm ≪≫ ((P.holPull j).commShiftIso n).app A ≪≫
      (shiftFunctor _ n).mapIso (c ≪≫ (P.holPush _).mapIso (pc.app M)) ≪≫
        (((P.holPush (F i).γ).commShiftIso n).app _).symm
  exact ⟨(holonomicComplexes _).ι.mapIso b ≪≫ (directImage (F i).γ.hom).mapIso
    (((holonomicComplexes _).ι.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso s ≪≫
      (shiftFunctorCompIsoId _ ((δ + d : ℕ) : ℤ) n (by omega)).app _)⟩

end SatakePackage.LanglandsSatake

end
