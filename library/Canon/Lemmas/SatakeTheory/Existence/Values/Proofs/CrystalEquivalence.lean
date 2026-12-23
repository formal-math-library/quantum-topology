import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartOrthogonal
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalCharts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalLocalisation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The homotopy category of crystals is the derived category of D-modules

On a smooth separated scheme of finite type the crystals are the derived category of quasi-coherent
D-modules, a complex being exact in degree `-n` exactly when the values of its crystal at the smooth
charts have no homology in degree `n`.

## Main results

* `SatakeTheory.ChartsVanish`: vanishing at the smooth charts;
* `SatakeTheory.chartsVanish_iff_exactAt`: it is exactness of the complex;
* `SatakeTheory.exists_dModuleComplex_localisation`: all complexes localise to crystals;
* `SatakeTheory.exists_crystalEquivalence`: the equivalence with the derived category.
-/

universe u w

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open CobordismGeneral.Localisation (natEquiv_trans natEquiv_symm
  areNaturallyEquivalent_of_natEquiv)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat qcInclusion)
open SatakeTheory.SmoothCrystalsLight (toLandsIn landsInPairs)
open SatakeTheory.SmoothCrystalsLight.ReductionPoint (crystalFamily)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra SmoothCrystals.functionsModule
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The values of a crystal at the smooth charts have no homology in degree `n`. -/
def ChartsVanish {X : Over (Spec (CommRingCat.of k))}
    (F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) : Prop :=
  ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
    ∀ a, ((valueTuple (schemePrestack X).deRham F
      (dgPoint ((ofReductionPoint X).obj c))).obj a).toDGModule.HomologyVanishes n

variable (X : (smoothSeparatedFiniteType k).FullSubcategory)

/-- **A complex of D-modules is exact where the values of its crystal at the smooth charts
vanish.** -/
theorem chartsVanish_iff_exactAt
    {L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hL : ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
      (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
          (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
          (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (n : ℤ) :
    ChartsVanish (L.app _ (nerveEquiv.symm K)) n ↔ ((fromKFlat X.obj).obj K).ExactAt (-n) := by
  refine ⟨fun h => ?_, fun h c hs hc =>
    homologyVanishes_valueTuple_chart X (fun K z n => (hL K z n).2) hs hc K h⟩
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  choose W hW hx using fun x : X.obj.left =>
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  refine SmoothCrystals.isZero_of_openSections hW (fun x => ⟨x, (hx x).1⟩) fun i => ?_
  have := SmoothCrystals.smooth_functions (k := k) (hW i)
  let x : (SmoothCrystals.finiteTypePoints k Γ(X.obj.left, W i)).FullSubcategory :=
    ⟨⟨CommAlgCat.of k Γ(X.obj.left, W i), AlgHom.id k _⟩,
      inferInstanceAs (Algebra.FiniteType k Γ(X.obj.left, W i))⟩
  have hx : Function.Bijective x.obj.pt := Function.bijective_id
  obtain ⟨hs, hc⟩ := isOpenImmersion_toLandsIn (hW i) x hx
  have h₁ := (hL K _ n).1 (h ((toLandsIn (hW i)).obj x).obj hs hc)
  have he : (landsInPairs (hW i)).obj (x, K) = (((toLandsIn (hW i)).obj x).obj, K) := rfl
  rw [← he] at h₁
  have h₂ := exactAt_openSections_of_homologyVanishes (hW i) (x, K) hx h₁
  have h₃ : HomologicalComplex.ExactAt (((SmoothCrystals.openSections (hW i)).mapHomologicalComplex
    _).obj ((fromKFlat X.obj).obj K)) (-n) := h₂
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h₃
  exact h₃.of_iso ((((fromKFlat X.obj).obj K).sc (-n)).mapHomologyIso
    (SmoothCrystals.openSections (hW i))).symm

omit [CharZero k] in
/-- The quasi-isomorphisms of complexes of quasi-coherent D-modules are detected among all
D-modules. -/
theorem qcQuasiIso_eq_quasiIso (X : Over (Spec (CommRingCat.of k))) :
    qcQuasiIso X = HomologicalComplex.quasiIso (DModule X) (ComplexShape.up ℤ) := by
  have : (isQuasicoherentDModule X).ι.PreservesHomology :=
    { preservesKernels := fun {_ _} _ => (isQuasicoherentDModule X).preservesKernels_ι _
      preservesCokernels := fun {_ _} _ => (isQuasicoherentDModule X).preservesCokernels_ι _ }
  ext K K' f
  exact (HomologicalComplex.mem_quasiIso_iff _).trans
    ((HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
      (isQuasicoherentDModule X).ι).trans (HomologicalComplex.mem_quasiIso_iff _).symm)

/-- Quasi-isomorphic complexes are exact in the same degrees. -/
theorem exactAt_iff_of_mem_quasiIso {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℤ}
    {f : K ⟶ L} (hf : HomologicalComplex.quasiIso C (ComplexShape.up ℤ) f) (n : ℤ) :
    K.ExactAt n ↔ L.ExactAt n :=
  have := (HomologicalComplex.mem_quasiIso_iff _).1 hf
  exactAt_iff_of_quasiIsoAt f n

/-- **Complexes of D-modules localise to crystals**, all of them and not the K-flat ones only, a
complex being exact where the values of its crystal at the smooth charts vanish. -/
theorem exists_dModuleComplex_localisation
    {L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hloc : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) L)
    (hL : ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
      (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
          (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
          (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n) :
    ∃ c : nerve (CochainComplex (DModule X.obj) ℤ) ⟶
        (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (DModule X.obj)
        (ComplexShape.up ℤ))) c ∧
      AreNaturallyEquivalent (nerveMap (fromKFlat X.obj) ≫ c) L ∧
      ∀ (K : CochainComplex (DModule X.obj) ℤ) (n : ℤ),
        ChartsVanish (c.app _ (nerveEquiv.symm K)) n ↔ K.ExactAt (-n) := by
  have : X.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType X.property
  have := X.property.2.2
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
  obtain ⟨R, S, M, r, t, τ, σ, hR, hr, ht, hτ, hσ⟩ :=
    SmoothCrystals.exists_kFlatResolution_inverse X.obj
  have hc := isLocalizationAt_nerveMap_comp_of_zigzag hloc R (fromKFlat X.obj) hR
    (fun _ _ _ hf => hf) t r ht hr σ τ hσ hτ
  refine ⟨nerveMap R ≫ L, qcQuasiIso_eq_quasiIso X.obj ▸ hc, ?_, fun K n => ?_⟩
  · have h₁ := natEquiv_nerveMap_comp_of_app (loc := L) hloc.1 τ hτ
    have h₂ := natEquiv_nerveMap_comp_of_app (loc := L) hloc.1 σ hσ
    have e₁ : nerveMap (fromKFlat X.obj ⋙ R) = nerveMap (fromKFlat X.obj) ≫ nerveMap R := rfl
    have e₂ : nerveMap (𝟭 (isKFlatDModuleComplex X.obj).FullSubcategory) = 𝟙 _ := rfl
    rw [e₁, Category.assoc] at h₁
    rw [e₂, Category.id_comp] at h₂
    exact areNaturallyEquivalent_of_natEquiv (natEquiv_trans h₁ (natEquiv_symm h₂))
  · have e : (nerveMap R ≫ L).app (op ⦋0⦌) (nerveEquiv.symm K) =
        L.app (op ⦋0⦌) (nerveEquiv.symm (R.obj K)) :=
      congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    rw [e]
    refine (chartsVanish_iff_exactAt X hL (R.obj K) n).trans ?_
    rw [qcQuasiIso_eq_quasiIso] at hr ht
    have h₁ := exactAt_iff_of_mem_quasiIso (hr K) (-n)
    have h₂ := exactAt_iff_of_mem_quasiIso (ht K) (-n)
    exact h₁.trans h₂.symm

/-- Isomorphic sheaves have homology in the same degrees at each dg point. -/
theorem forall_homologyVanishes_iff_of_hoObj_iso {Y : Prestack k}
    {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : hoObj F ≅ hoObj F')
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple Y F' y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, (dgPoints.algebra Y).app _ y = algebraVertex R₀ :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  exact forall_homologyVanishes_iff_of_iso hR₀
    ((SSet.hoFunctor.map (pointValue hR₀)).toFunctor.mapIso e) n

/-- Isomorphic crystals vanish in the same degrees at the smooth charts. -/
theorem chartsVanish_iff_of_iso {X : Over (Spec (CommRingCat.of k))}
    {F F' : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌} (e : hoObj F ≅ hoObj F') (n : ℤ) :
    ChartsVanish F n ↔ ChartsVanish F' n :=
  forall_congr' fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    forall_homologyVanishes_iff_of_hoObj_iso e _ n

/-- **The homotopy category of crystals is the derived category of D-modules**, with homology seen
at the smooth charts. -/
theorem exists_crystalEquivalence [HasDerivedCategory.{w} (DModule X.obj)]
    {c : nerve (CochainComplex (DModule X.obj) ℤ) ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (DModule X.obj)
      (ComplexShape.up ℤ))) c)
    (hv : ∀ (K : CochainComplex (DModule X.obj) ℤ) (n : ℤ),
      ChartsVanish (c.app _ (nerveEquiv.symm K)) n ↔ K.ExactAt (-n)) :
    ∃ E : DerivedCategory (DModule X.obj) ⥤
        SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      E.IsEquivalence ∧
      Nonempty (DerivedCategory.Q ⋙ E ≅ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c)) ∧
      ∀ (K : DerivedCategory (DModule X.obj))
        (F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌), (E.obj K ≅ hoObj F) →
        ∀ n, ChartsVanish F n ↔
          IsZero ((DerivedCategory.homologyFunctor (DModule X.obj) (-n)).obj K) := by
  have : Quasicategory (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) := quasicategory_qcoh _
  let W := HomologicalComplex.quasiIso (DModule X.obj) (ComplexShape.up ℤ)
  let L := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map c)
  have : L.IsLocalization W := isLocalization_nerveToHo_comp hc
  let e := Localization.compUniqFunctor DerivedCategory.Q L W
  refine ⟨(Localization.uniq DerivedCategory.Q L W).functor,
    (Localization.uniq DerivedCategory.Q L W).isEquivalence_functor, ⟨e⟩, fun K F i n => ?_⟩
  let K₀ := DerivedCategory.Q.objPreimage K
  let j : DerivedCategory.Q.obj K₀ ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have i₀ : hoObj F ≅ hoObj (c.app _ (nerveEquiv.symm K₀)) :=
    i.symm ≪≫ (Localization.uniq DerivedCategory.Q L W).functor.mapIso j.symm ≪≫ e.app K₀
  refine (chartsVanish_iff_of_iso i₀ n).trans ((hv K₀ n).trans ?_)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((DerivedCategory.homologyFunctorFactors (DModule X.obj) (-n)).app K₀).symm.isZero_iff.trans
    ((DerivedCategory.homologyFunctor (DModule X.obj) (-n)).mapIso j).isZero_iff

end SatakeTheory

end
