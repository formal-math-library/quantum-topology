import Canon.Lemmas.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.CoveredKunneth

/-!
# The Künneth formula with supports

For an exact bifunctor on left D-modules, the Künneth formula for the free sheaves on the affine
charts gives that for the extensions by zero of coherent modules from all locally closed subsets:
a coherent module on a chart has resolutions by finite sums of the free sheaf, Mayer–Vietoris
sequences glue the charts, and an extension by zero is the quotient of those from two opens.

## Main results

* `SatakeTheory.kunneth_extendByZero`: the devissage in one variable.
* `SatakeTheory.bijective_product_extendByZero`: the Künneth formula with supports of the external
  product.
-/

universe w₁ w₂ w₃ v u u' v₂ u₂

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SheafOfModules

open scoped ZeroObject

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] [Smooth X.hom] in
/-- Extension by zero from an open is the sections supported in it. -/
def extendByZeroOpenIso (U : X.left.Opens)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    sectionsSupportedIn M U ≅ (extendByZero U.isOpen.isLocallyClosed).obj M :=
  let f := sectionsSupportedInOfLE M (U' := coborderOpens U.isOpen.isLocallyClosed)
    (show U ≤ _ from fun _ hx => subset_coborder hx) ≫ extendByZeroπ U.isOpen.isLocallyClosed M
  haveI : IsIso f := isIso_of_stalkAb f fun x => by
    by_cases hx : x ∈ U
    · have := isIso_stalkAb_extendByZeroπ U.isOpen.isLocallyClosed M hx
      have := isIso_stalkAb_sectionsSupportedInι M hx
      have := isIso_stalkAb_sectionsSupportedInι M
        (U := coborderOpens U.isOpen.isLocallyClosed) (subset_coborder hx)
      have : IsIso ((stalkAb (differentialOperatorSheaf X) x).map (sectionsSupportedInOfLE M
          (U' := coborderOpens U.isOpen.isLocallyClosed)
          (show U ≤ _ from fun _ hy => subset_coborder hy))) :=
        IsIso.of_isIso_fac_right (((stalkAb _ x).map_comp _ _).symm.trans
          (congrArg (stalkAb _ x).map (sectionsSupportedInOfLE_ι M _)))
      rw [Functor.map_comp]
      infer_instance
    · exact isIso_of_source_target_iso_zero _ (isZero_stalkAb_sectionsSupportedIn M hx).isoZero
        (isZero_stalkAb_extendByZero U.isOpen.isLocallyClosed M hx).isoZero
  asIso f

/-- A chart module is the quotient, on the chart, of a finite sum of free sheaves by a chart
module. -/
theorem exists_chartModule_cover {U : X.left.Opens} (hU : IsAffineOpen U)
    [IsNoetherianRing (differentialOperatorsOn X U)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) :
    ∃ (m : ℕ) (K : SheafOfModules.{u} (differentialOperatorSheaf X))
      (ι : K ⟶ ⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U)
      (p : (⨁ fun _ : Fin m => freeOn (differentialOperatorSheaf X) U) ⟶ M) (w : ι ≫ p = 0),
      IsChartModule U K ∧
        ((ShortComplex.mk ι p w).map (extendByZero U.isOpen.isLocallyClosed)).ShortExact := by
  let := SheafOfModules.hasExt (differentialOperatorSheaf X)
  let O : SheafOfModules.{u} (differentialOperatorSheaf X) := 0
  have hgen : ∀ q, q ≠ 0 → Subsingleton (Ext.{u}
      ((extendByZero U.isOpen.isLocallyClosed).obj (freeOn (differentialOperatorSheaf X) U))
      O q) := fun q _ => subsingleton_of_forall_eq 0 fun x => by
    rw [← Ext.comp_mk₀_id x, (isZero_zero _).eq_of_src (𝟙 O) 0, Ext.mk₀_zero, Ext.comp_zero]
  obtain ⟨K, F, ι, p, w, ⟨m, ⟨rfl⟩⟩, hK, hS, -⟩ :=
    (chartConcentration U U.isOpen.isLocallyClosed O 0 hU le_rfl hgen).cover M hM
  exact ⟨m, K, ι, p, w, hK, hS⟩

/-- A property closed under extensions that holds of the image of an object holds of the images of
its finite powers. -/
theorem prop_map_biproduct {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D]
    [Abelian D] (P : ObjectProperty D) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    (hext : ∀ S : ShortComplex D, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (G : C ⥤ D) [G.Additive] {F : C} (hF : P (G.obj F)) :
    ∀ m, P (G.obj (⨁ fun _ : Fin m => F)) := by
  intro m
  induction m with
  | zero =>
    refine P.prop_of_isZero (G.map_isZero ((IsZero.iff_id_eq_zero _).2 ?_))
    exact biproduct.hom_ext _ _ fun i => i.elim0
  | succ m ih =>
    let f : F ⟶ ⨁ fun _ : Fin (m + 1) => F := biproduct.ι (fun _ : Fin (m + 1) => F) 0
    let g : (⨁ fun _ : Fin (m + 1) => F) ⟶ ⨁ fun _ : Fin m => F :=
      biproduct.lift fun i => biproduct.π (fun _ : Fin (m + 1) => F) i.succ
    have w : f ≫ g = 0 := biproduct.hom_ext _ _ fun i => by
      simp [f, g, biproduct.ι_π_ne (fun _ : Fin (m + 1) => F) (Fin.succ_ne_zero i).symm]
    let σ : (ShortComplex.mk f g w).Splitting :=
      { r := biproduct.π (fun _ : Fin (m + 1) => F) 0
        s := biproduct.desc fun i => biproduct.ι (fun _ : Fin (m + 1) => F) i.succ
        f_r := biproduct.ι_π_self _ _
        s_g := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
          simp [g, biproduct.ι_π]
        id := by
          simp only [f, g, biproduct.lift_desc]
          rw [← biproduct.total, Fin.sum_univ_succ] }
    exact hext _ (σ.map G).shortExact hF ih

omit [CharZero k] in
/-- A class closed under extensions and cokernels of monomorphisms that contains the sections of
a module supported in every affine open with coordinates contains those supported in every compact
open. -/
theorem prop_sectionsSupportedIn_of_charts
    (P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X))) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms]
    (hcok : ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)), S.ShortExact →
      P S.X₁ → P S.X₂ → P S.X₃)
    (hext : ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)), S.ShortExact →
      P S.X₁ → P S.X₃ → P S.X₂)
    [QuasiSeparated X.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hM : ∀ {U : X.left.Opens}, IsAffineOpen U → ∀ {n : ℕ},
      CoordinateSystem k Γ(X.left, U) (Fin n) → P (sectionsSupportedIn M U))
    {V : X.left.Opens} (hV : IsCompact (V : Set X.left)) : P (sectionsSupportedIn M V) := by
  classical
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have hbot : P (sectionsSupportedIn M ⊥) := P.prop_of_isZero (isZero_of_stalkAb _ fun x =>
    isZero_stalkAb_sectionsSupportedIn M fun h => h)
  -- a compact open inside a chart
  have hchart : ∀ {U : X.left.Opens}, IsAffineOpen U → ∀ {n : ℕ},
      CoordinateSystem k Γ(X.left, U) (Fin n) → ∀ W ≤ U, IsCompact (W : Set X.left) →
        P (sectionsSupportedIn M W) := by
    intro U hU n c W hWU hW
    choose g hgW hxg using fun x : W => hU.exists_basicOpen_le (V := W) x (hWU x.2)
    obtain ⟨t, ht⟩ := hW.elim_finite_subcover
      (fun x : W => (X.left.basicOpen (g x) : Set X.left))
      (fun x => (X.left.basicOpen (g x)).isOpen)
      fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩
    have e : W = (t.image fun x => X.left.basicOpen (g x)).sup id := by
      refine le_antisymm (fun x hx => ?_) (Finset.sup_le fun T hT => ?_)
      · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
        exact SetLike.le_def.1 (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hy)) hxy
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hT
        exact hgW y
    rw [e]
    refine prop_sectionsSupportedIn_sup P hcok hext M hbot
      {T | ∃ g : Γ(X.left, U), T = X.left.basicOpen g} ?_ ?_ _ _ le_rfl fun T hT => ?_
    · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
      exact ⟨g * g', (X.left.basicOpen_mul g g').symm⟩
    · rintro _ ⟨g, rfl⟩
      exact hM (hU.basicOpen g) (basicOpenCoordinates X hU g c)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hT
      exact ⟨_, rfl⟩
  choose U hxU hU n hc using exists_isAffineOpen_coordinateSystem X
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover (fun x => (U x : Set X.left)) (fun x => (U x).isOpen)
    fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩
  let C : Set X.left.Opens := {W | IsCompact (W : Set X.left) ∧ ∃ x, W ≤ U x}
  have h := prop_sectionsSupportedIn_sup P hcok hext M hbot C
    (fun T hT W hW => ⟨QuasiSeparatedSpace.inter_isCompact _ _ T.isOpen hT.1 W.isOpen hW.1,
      hT.2.imp fun x hx => inf_le_of_left_le hx⟩)
    (fun T ⟨hT, x, hx⟩ => hchart (hU x) (hc x).some T hx hT) _
    (t.image fun x => V ⊓ U x) le_rfl fun W hW => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hW
      exact ⟨QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hV (U x).isOpen (hU x).isCompact,
        x, inf_le_right⟩
  have e : (t.image fun x => V ⊓ U x).sup id = V := by
    refine le_antisymm (Finset.sup_le fun W hW => ?_) fun x hx => ?_
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hW
      exact inf_le_left
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact SetLike.le_def.1 (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hy)) ⟨hx, hxy⟩
  rwa [e] at h

section Devissage

variable {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {D : Type u'} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ C₂ ⥤ D)
  [∀ M, (B.obj M).Additive] [∀ M, (B.obj M).Linear k]
  [∀ M, PreservesFiniteLimits (B.obj M)] [∀ M, PreservesFiniteColimits (B.obj M)]
  [∀ N, (B.flip.obj N).Additive] [∀ N, (B.flip.obj N).Linear k]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y Y' : C₂}
  (hfree : ∀ {U : X.left.Opens}, IsAffineOpen U → ∀ {n : ℕ},
    CoordinateSystem k Γ(X.left, U) (Fin n) →
      ExtExternal.kunneth k B A Y Y' (freeOn (differentialOperatorSheaf X) U))

include hfree in
/-- The Künneth formula for a chart module extended by zero from its chart. -/
theorem kunneth_extendByZero_chart [LocallyOfFiniteType X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsChartModule U M) :
    ExtExternal.kunneth k B A Y Y' ((extendByZero U.isOpen.isLocallyClosed).obj M) := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, U) :=
    IsLocallyNoetherian.component_noetherian (⟨U, hU⟩ : X.left.affineOpens)
  have := isNoetherianRing_differentialOperatorsOn U hU c
  let E := extendByZero (R := differentialOperatorSheaf X) U.isOpen.isLocallyClosed
  let F := freeOn (differentialOperatorSheaf X) U
  have hF : ExtExternal.kunneth k B A Y Y' (E.obj F) := by
    have : IsIso (sectionsSupportedInι F U) := isIso_of_stalkAb _ fun x => by
      by_cases hx : x ∈ U
      · exact isIso_stalkAb_sectionsSupportedInι F hx
      · exact isIso_of_source_target_iso_zero _
          (isZero_stalkAb_sectionsSupportedIn F hx).isoZero (isZero_stalkAb_freeOn hx).isoZero
    exact (ExtExternal.kunneth k B A Y Y').prop_of_iso
      ((asIso (sectionsSupportedInι F U)).symm ≪≫ extendByZeroOpenIso U F) (hfree hU c)
  let T : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun N => ∃ M', IsChartModule U M' ∧ E.obj M' = N
  refine ExtExternal.kunneth_of_cover B T (fun N hN => ?_) ⟨M, hM, rfl⟩
  obtain ⟨M', hM', rfl⟩ := hN
  obtain ⟨m, K, ι, p, w, hK, hS⟩ := exists_chartModule_cover hU hM'
  refine ⟨_, hS, rfl, ⟨K, hK, rfl⟩, ?_⟩
  exact prop_map_biproduct (ExtExternal.kunneth k B A Y Y')
    (fun _ hS h₁ h₃ => ObjectProperty.prop_X₂_of_shortExact _ hS h₁ h₃) E hF m

variable [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

include hfree in
/-- The Künneth formula for the sections of a coherent module supported in an open. -/
theorem kunneth_sectionsSupportedIn {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsCoherentDModule M) (V : X.left.Opens) :
    ExtExternal.kunneth k B A Y Y' (sectionsSupportedIn M V) := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := { }
  exact prop_sectionsSupportedIn_of_charts (ExtExternal.kunneth k B A Y Y')
    (fun S hS h₁ h₂ => ExtExternal.kunneth_X₃_of_shortExact (k := k) B A Y Y' hS h₁ h₂)
    (fun S hS h₁ h₃ => (ExtExternal.kunneth k B A Y Y').prop_X₂_of_shortExact hS h₁ h₃) M
    (fun {U} hU {n} c => (ExtExternal.kunneth k B A Y Y').prop_of_iso
      (extendByZeroOpenIso U M).symm
      (kunneth_extendByZero_chart B hfree hU c (isChartModule_of_isCoherentDModule U hU hM)))
    (NoetherianSpace.isCompact _)

include hfree in
/-- **The devissage.** With the Künneth formula for the free sheaves on charts, it holds for the
extensions by zero of a coherent module from locally closed subsets. -/
theorem kunneth_extendByZero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsCoherentDModule M) {Z : Set X.left} (hZ : IsLocallyClosed Z) :
    ExtExternal.kunneth k B A Y Y' ((extendByZero hZ).obj M) := by
  have hP := kunneth_sectionsSupportedIn B hfree hM
  have h := ExtExternal.kunneth_X₃_of_shortExact (k := k) B A Y Y'
    (shortExact_supportedQuotient M (exteriorOpens_le hZ)) (hP _) (hP _)
  have e : (extendByZero hZ).obj M =
      cokernel (sectionsSupportedInOfLE M (exteriorOpens_le hZ)) := rfl
  exact e ▸ h

end Devissage

section External

attribute [local instance] smooth_prod

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [QuasiCompact X.hom]
  [QuasiCompact Y.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [LocallyOfFiniteType X.hom]
  [LocallyOfFiniteType Y.hom]
  [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasExt.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
attribute [local instance] sectionsScalars in
/-- The Künneth formula for two free sheaves on charts and quasi-coherent targets. -/
theorem kunneth_freeOn_charts {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hA : isQuasicoherentDModule X A) {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hA' : isQuasicoherentDModule Y A') {U : X.left.Opens} (hU : IsAffineOpen U) {r : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin r)) {V : Y.left.Opens} (hV : IsAffineOpen V)
    {s : ℕ} (e : CoordinateSystem k Γ(Y.left, V) (Fin s)) :
    ExtExternal.kunneth k (externalProduct X Y) A (freeOn (differentialOperatorSheaf Y) V) A'
      (freeOn (differentialOperatorSheaf X) U) := by
  let W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V
  let F := ((externalProduct X Y).obj (freeOn (differentialOperatorSheaf X) U)).obj
    (freeOn (differentialOperatorSheaf Y) V)
  let E := ((externalProduct X Y).obj A).obj A'
  have := isIso_freePairingHom_externalProduct hU hV c e
  let θ : freeOn (differentialOperatorSheaf (X ⨯ Y)) W ≅ F :=
    asIso (freePairingHom (externalPairing X Y (freeOn (differentialOperatorSheaf X) U)
      (freeOn (differentialOperatorSheaf Y) V)))
  refine ExtExternal.kunneth_of_subsingleton _ _ _ _
    (Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
      (structureToDifferentialOperatorSheaf X) hU A hA)
    (Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
      (structureToDifferentialOperatorSheaf Y) hV A' hA') (fun l => ?_) ?_
  · have := Semipurity.subsingleton_ext_freeOn_of_isAffineOpen.{w₃}
      (structureToDifferentialOperatorSheaf (X ⨯ Y))
      (isAffineOpen_prodOpen (isPullback_prod_left X Y) hU hV) E
      (isQuasicoherentDModule_externalProduct X Y hA hA') l
    exact subsingleton_ext_source_of_iso θ (l + 1)
  · obtain ⟨μ, hμ⟩ := exists_addEquiv_externalPairing X Y hA hA' hU hV
    let σ₃ : (F ⟶ E) ≃+ DSections E W :=
      (AddEquiv.mk' θ.symm.homFromEquiv fun f g => Preadditive.comp_add _ _ _ θ.hom f g).trans
        (freeOnEquiv W E)
    refine bijective_lift_pairing_zero (externalProduct X Y) (freeOnLinearEquiv U A)
      (freeOnLinearEquiv V A') σ₃ μ fun f g => ?_
    refine Eq.trans ?_ (hμ _ _).symm
    change freeOnEquiv W E (θ.hom ≫ (((externalProduct X Y).map f).app _ ≫
      ((externalProduct X Y).obj A).map g)) = _
    refine (freeOnEquiv_comp θ.hom _).trans ?_
    refine (congrArg _ ((freeOnEquiv W F).apply_symm_apply _)).trans ?_
    refine (congrArg (((((externalProduct X Y).obj A).map g)).val.app (Opposite.op W))
      (externalProduct_map_app_externalPairing X Y f _ U V _ _)).trans ?_
    refine (externalProduct_obj_map_app_externalPairing A g U V _ _).trans ?_
    exact congrArg₂ (fun m n => (externalPairing X Y A A').app U V m n)
      (app_freeOnSection f) (app_freeOnSection g)

omit [IsSeparated X.hom] [IsSeparated Y.hom] in
/-- **The Künneth formula with supports**: products of extensions with supports of coherent
modules by quasi-coherent ones are the extensions of the external product of the supports. -/
theorem bijective_product_extendByZero {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hA : isQuasicoherentDModule X A) {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hA' : isQuasicoherentDModule Y A') {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsCoherentDModule M) {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : IsCoherentDModule N) {C : Set X.left} (hC : IsLocallyClosed C) {D : Set Y.left}
    (hD : IsLocallyClosed D) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) (externalProduct X Y) A
      ((extendByZero hD).obj N) A' ((extendByZero hC).obj M) n) := by
  have h₁ : ∀ {V : Y.left.Opens}, IsAffineOpen V → ∀ {s : ℕ},
      CoordinateSystem k Γ(Y.left, V) (Fin s) →
        ExtExternal.kunneth k (externalProduct X Y).flip A' ((extendByZero hC).obj M) A
          (freeOn (differentialOperatorSheaf Y) V) := fun {V} hV {s} e l =>
    (ExtExternal.bijective_product_flip (externalProduct X Y) _ _ _ _ l).2
      (kunneth_extendByZero (externalProduct X Y)
        (fun hU _ c => kunneth_freeOn_charts hA hA' hU c hV e) hM hC l)
  have hadd : ∀ P, ((externalProduct X Y).flip.flip.obj P).Additive := by
    rw [Functor.flip_flip]
    infer_instance
  have hlin : ∀ P, ((externalProduct X Y).flip.flip.obj P).Linear k := by
    rw [Functor.flip_flip]
    infer_instance
  have hfl : ∀ P, PreservesFiniteLimits ((externalProduct X Y).flip.flip.obj P) := by
    rw [Functor.flip_flip]
    infer_instance
  have hfc : ∀ P, PreservesFiniteColimits ((externalProduct X Y).flip.flip.obj P) := by
    rw [Functor.flip_flip]
    infer_instance
  exact (ExtExternal.bijective_product_flip (externalProduct X Y) _ _ _ _ n).1
    (kunneth_extendByZero (externalProduct X Y).flip h₁ hN hD n)

end External

end SatakeTheory

end
