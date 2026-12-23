import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.LanglandsTheory.Proofs.PerverseShift
import Canon.Lemmas.SatakeTheory.Existence.Values.LowestCohomology
import Canon.Lemmas.SatakeTheory.Existence.Values.NegatedPart
import Mathlib.CategoryTheory.Center.Basic

/-!
# Perverse crystals seen through windows

Let a central involution act on the crystals on a prestack, as the change of sign of a square root
does.  A *window* identifies the crystals that it negates, as far as they live on a closed part,
with the complexes in an abelian category supported on a closed part, and bounds at smooth charts
with bounds of cohomology.  Through a window an object of the abelian category placed in one degree
is perverse, and it is simple as soon as it is simple at all windows of an exhausting family.

## Main definitions and results

* `SatakeTheory.HasChartBound`: bounds at smooth charts.
* `SatakeTheory.IsCrystalWindow`: windows.
* `SatakeTheory.IsCrystalWindow.isPerverse`: perverse crystals from objects in one degree.
* `SatakeTheory.isSimplePerverse_of_windows`: simple perverse crystals.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory DerivedCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (P : ClassicalPrestack k)

/-- The values at the smooth quasi-finite charts of dimension `d` have no homology in degrees above
`s - d`. -/
def HasChartBound [IsAlgClosed k] (s : ℤ) (F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ d z, IsSmoothQuasiFiniteChart P d z → ∀ n : ℤ, s - d < n → ValueVanishes P F z n

theorem mem_perverseCoconnective_iff_hasChartBound [IsAlgClosed k]
    (F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ perverseCoconnective P ↔ HasChartBound P 0 F :=
  forall₄_congr fun d _ _ n => by simp [excludedDegrees]

/-- The homotopy category of crystals. -/
abbrev HoCrystals : Type (u + 1) := hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})

/-- Crystals can be added. -/
@[reducible] def preadditiveCrystals : Preadditive (HoCrystals P) :=
  hoPreadditive (isStableCategory_qcoh P.deRham)

attribute [local instance] preadditiveCrystals

variable {P} {F G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}

/-- The vanishing of values passes to retracts. -/
theorem valueVanishes_of_retract {z : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (r : Retract (hoObj F) (hoObj G)) (h : ValueVanishes P G z n) : ValueVanishes P F z n :=
  (valueVanishes_iff_evaluation P F z n).2 (forall_valueTuple_of_retract r z
    (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg)
    ((valueVanishes_iff_evaluation P G z n).1 h))

theorem HasChartBound.of_retract [IsAlgClosed k] (h : HasChartBound P s G)
    (r : Retract (hoObj F) (hoObj G)) : HasChartBound P s F :=
  fun d z hz n hn => valueVanishes_of_retract r (h d z hz n hn)

/-- Suspension raises bounds by one. -/
theorem hasChartBound_iff_of_isSuspension [IsAlgClosed k] (h : InfinityCat.IsSuspension _ F G) :
    HasChartBound P (s + 1) G ↔ HasChartBound P s F :=
  forall₃_congr fun d z _ => ⟨fun H n hn => by
    have := (valueVanishes_iff_of_isSuspension P h z (n + 1)).1 (H _ (by lia))
    rwa [add_sub_cancel_right] at this, fun H n hn =>
      (valueVanishes_iff_of_isSuspension P h z n).2 (H _ (by lia))⟩

/-- The crystals on which an element of the centre is minus one. -/
def negatedCrystals (c : CatCenter (HoCrystals P)) : ObjectProperty (HoCrystals P) :=
  fun Y => c.app Y = -𝟙 Y

/-- The complexes whose cohomology has a property. -/
def withCohomology {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
    (T : ObjectProperty A) : ObjectProperty (DerivedCategory A) :=
  fun K => ∀ n, T ((homologyFunctor A n).obj K)

/-- An object in one degree has the cohomology of the object. -/
theorem withCohomology_singleFunctor_iff {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] {T : ObjectProperty A}
    (hT : ∀ {M N : A} (i : M ⟶ N) [Mono i], T N → T M) (d : ℤ) {M : A} :
    withCohomology T ((singleFunctor A d).obj M) ↔ T M := by
  refine ⟨fun h => hT ((singleFunctorCompHomologyFunctorIso A d).inv.app M) (h d), fun hM n => ?_⟩
  by_cases hn : n = d
  · subst hn
    exact hT ((singleFunctorCompHomologyFunctorIso A n).hom.app M) hM
  · have hz : IsZero ((homologyFunctor A n).obj ((singleFunctor A d).obj M)) := by
      obtain hn | hn := lt_or_gt_of_ne hn
      · exact (isGE_iff ((singleFunctor A d).obj M) d).1 inferInstance n hn
      · exact (isLE_iff ((singleFunctor A d).obj M) d).1 inferInstance n hn
    have : Mono (0 : (homologyFunctor A n).obj ((singleFunctor A d).obj M) ⟶ M) :=
      ⟨fun _ _ _ => hz.eq_of_tgt _ _⟩
    exact hT 0 hM

/-- **Windows.**  The functors `U` and `V` to one category are a *window* between the crystals
negated by `c` and an abelian category when maps out of the crystals `S` and out of the complexes
supported in `T` are maps of their images, negated crystals have counterparts supported in `T`,
complexes supported in `T` have counterparts in `S`, and bounds at charts are bounds of the
cohomology, the degree `d` of the abelian category being that of perverse objects. -/
structure IsCrystalWindow [IsAlgClosed k] {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] {Q : Type*} [Category* Q] (c : CatCenter (HoCrystals P))
    (S : ObjectProperty (HoCrystals P)) (U : HoCrystals P ⥤ Q) (T : ObjectProperty A)
    (V : DerivedCategory A ⥤ Q) (d : ℤ) : Prop where
  /-- The supported crystals are negated. -/
  le_negated : S ≤ negatedCrystals c
  /-- Subobjects of supported objects are supported. -/
  of_mono {M N : A} (i : M ⟶ N) [Mono i] : T N → T M
  /-- Maps out of supported crystals are seen. -/
  bijective_source {F G : HoCrystals P} : S F → negatedCrystals c G →
    Function.Bijective (U.map : (F ⟶ G) → _)
  /-- Maps out of supported complexes are seen. -/
  bijective_window {K L : DerivedCategory A} : withCohomology T K →
    Function.Bijective (V.map : (K ⟶ L) → _)
  /-- Supported complexes have counterparts. -/
  exists_source {K : DerivedCategory A} : withCohomology T K →
    ∃ F, S F ∧ Nonempty (U.obj F ≅ V.obj K)
  /-- Negated crystals have counterparts. -/
  exists_window {G : HoCrystals P} : negatedCrystals c G →
    ∃ K, withCohomology T K ∧ Nonempty (U.obj G ≅ V.obj K)
  /-- Bounds at charts give bounds of the cohomology. -/
  isGE {G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {K : DerivedCategory A} {s : ℤ} :
    negatedCrystals c (hoObj G) → withCohomology T K → (U.obj (hoObj G) ≅ V.obj K) →
      HasChartBound P s G → K.IsGE (d - s)
  /-- Bounds of the cohomology give bounds at charts. -/
  hasChartBound {F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {K : DerivedCategory A} {s : ℤ} :
    S (hoObj F) → withCohomology T K → (U.obj (hoObj F) ≅ V.obj K) → K.IsGE (d - s) →
      HasChartBound P s F

namespace IsCrystalWindow

variable [IsAlgClosed k] {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A]
  {Q : Type*} [Category* Q] {c : CatCenter (HoCrystals P)} (hc : c * c = 1)
  {S : ObjectProperty (HoCrystals P)} {U : HoCrystals P ⥤ Q} {T : ObjectProperty A}
  {V : DerivedCategory A ⥤ Q} {d : ℤ}
  (h : IsCrystalWindow c S U T V d)

include hc h in
/-- **Complexes without cohomology above the degree are connective.** -/
theorem mem_leftOrthogonal (hF : S (hoObj F)) {K : DerivedCategory A} (hK : withCohomology T K)
    [K.IsLE d] (e : U.obj (hoObj F) ≅ V.obj K) :
    F ∈ leftOrthogonal _ (perverseCoconnective P) := by
  intro y hy y' hyy
  have hst := isStableCategory_qcoh P.deRham
  have : IsIdempotentComplete (HoCrystals P) :=
    isIdempotentComplete_of_stable.{u, u + 1} hst (isCocomplete_qcoh P.deRham)
  refine subsingleton_hom_of_negatedParts (t := fun X => c.app X) (fun f => c.naturality f)
    (fun X => (CatCenter.mul_app _ _ X).symm.trans (congrArg (fun z : CatCenter _ => z.app X) hc))
    (isIso_id_add_id P.deRham) (h.le_negated _ hF) fun G i r hir hG => ?_
  obtain ⟨g, rfl⟩ := Truncated.HomotopyCategory.mk_surjective G
  obtain ⟨L, hL, ⟨eL⟩⟩ := h.exists_window hG
  have : HasChartBound P (-1) g := HasChartBound.of_retract ((hasChartBound_iff_of_isSuspension
    hyy).1 ((mem_perverseCoconnective_iff_hasChartBound P y).1 hy)) ⟨i, r, hir⟩
  have : L.IsGE (d + 1) := sub_neg_eq_add d 1 ▸ h.isGE hG hL eL this
  exact subsingleton_hom_of_counterparts U V d e eL (h.bijective_source hF hG).1
    (h.bijective_window hK).2

include h in
/-- An object in one degree has supported cohomology. -/
theorem withCohomology_singleFunctor {M : A} (hM : T M) :
    withCohomology T ((singleFunctor A d).obj M) :=
  (withCohomology_singleFunctor_iff h.of_mono d).2 hM

include hc h in
/-- **An object of the abelian category placed in the degree is perverse.** -/
theorem isPerverse (hF : S (hoObj F)) {M : A} (hM : T M)
    (e : U.obj (hoObj F) ≅ V.obj ((singleFunctor A d).obj M)) : IsPerverse P F := by
  have hT := h.withCohomology_singleFunctor hM
  refine ⟨h.mem_leftOrthogonal hc hF hT e, (mem_perverseCoconnective_iff_hasChartBound P F).2
    (h.hasChartBound hF hT e ?_)⟩
  rw [sub_zero]
  infer_instance

end IsCrystalWindow

section Families

variable [IsAlgClosed k] {ι : Type*} {A : ι → Type*} [∀ i, Category* (A i)] [∀ i, Abelian (A i)]
  [∀ i, HasDerivedCategory.{w} (A i)] {Q : ι → Type*} [∀ i, Category* (Q i)]
  {c : CatCenter (HoCrystals P)} (hc : c * c = 1) {S : ι → ObjectProperty (HoCrystals P)}
  {U : ∀ i, HoCrystals P ⥤ Q i} {T : ∀ i, ObjectProperty (A i)}
  {V : ∀ i, DerivedCategory (A i) ⥤ Q i} {d : ι → ℤ}
  (h : ∀ i, IsCrystalWindow c (S i) (U i) (T i) (V i) (d i))

include hc h in
/-- **Simple perverse crystals**: at an exhausting family of windows the crystal is the counterpart
of simple objects and of zero. -/
theorem isSimplePerverse_of_windows
    (hexh : ∀ G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌, negatedCrystals c (hoObj G) →
      (∀ i K, withCohomology (T i) K → ((U i).obj (hoObj G) ≅ (V i).obj K) → K.IsGE (d i + 1)) →
        HasChartBound P (-1) G)
    {M : ∀ i, A i} (hM : ∀ i, T i (M i))
    (e : ∀ i, (U i).obj (hoObj F) ≅ (V i).obj ((singleFunctor (A i) (d i)).obj (M i)))
    (hF : ∀ i, S i (hoObj F) ∧ Simple (M i) ∨ IsZero (M i)) (hF' : ∃ i, ¬ IsZero (M i)) :
    IsSimplePerverse P F := by
  obtain ⟨i₀, hi₀⟩ := hF'
  obtain ⟨hS₀, _⟩ := (hF i₀).resolve_right hi₀
  have hst := isStableCategory_qcoh P.deRham
  have := hst.quasicategory
  have hperv := (h i₀).isPerverse hc hS₀ (hM i₀) (e i₀)
  have hneg := (h i₀).le_negated _ hS₀
  refine ⟨hperv, fun m hm f hf => ⟨fun _ hzero => ?_, fun hzero => ?_⟩⟩
  · have hz : IsZero (hoObj F) := (isZero_hoObj hzero).of_iso (asIso f).symm
    refine hi₀ ((IsZero.iff_id_eq_zero _).2 ((singleFunctor (A i₀) (d i₀)).map_injective
      (((h i₀).bijective_window ((h i₀).withCohomology_singleFunctor (hM i₀))).1 ?_)))
    obtain ⟨a, ha⟩ := ((h i₀).bijective_source hS₀ hneg).2
      ((e i₀).hom ≫ (V i₀).map ((singleFunctor _ (d i₀)).map (𝟙 _)) ≫ (e i₀).inv)
    obtain ⟨b, hb⟩ := ((h i₀).bijective_source hS₀ hneg).2
      ((e i₀).hom ≫ (V i₀).map ((singleFunctor _ (d i₀)).map 0) ≫ (e i₀).inv)
    rw [hz.eq_of_src a b, hb, cancel_epi, cancel_mono] at ha
    exact ha.symm
  have hmn : negatedCrystals c (hoObj m) := hf m hm (by
    have h₁ : c.app (hoObj m) ≫ f = f ≫ c.app (hoObj F) := (c.naturality f).symm
    have h₂ : c.app (hoObj F) = -𝟙 _ := hneg
    simp only [h₁, h₂, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      Category.id_comp])
  by_cases hall : ∀ i K, withCohomology (T i) K → ((U i).obj (hoObj m) ≅ (V i).obj K) →
      K.IsGE (d i + 1)
  · obtain ⟨y, hy⟩ := exists_isSuspension hst m
    have := hm.1 y ((mem_perverseCoconnective_iff_hasChartBound P y).2
      ((hasChartBound_iff_of_isSuspension (s := -1) hy).2 (hexh m hmn hall))) m hy
    obtain ⟨o, ho⟩ := hst.exists_zero
    exact (hzero (isZeroVertex_of_iso ((isZero_hoObj ho).iso
      ((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _))) ho)).elim
  push Not at hall
  obtain ⟨i, K, hK, em, hK'⟩ := hall
  have : K.IsGE (d i) := sub_zero (d i) ▸
    (h i).isGE hmn hK em ((mem_perverseCoconnective_iff_hasChartBound P m).1 hm.2)
  have hK₀ : ¬ IsZero ((homologyFunctor (A i) (d i)).obj K) := fun hz =>
    hK' ((isGE_iff _ _).2 fun n hn => by
      obtain rfl | hn := eq_or_lt_of_le (Int.lt_add_one_iff.1 hn)
      · exact hz
      · exact (isGE_iff K (d i)).1 inferInstance n hn)
  let R : ObjectProperty (HoCrystals P) :=
    fun Y => negatedCrystals c Y ∧ IsPerverse P Y.as.as
  let R' : ObjectProperty (HoCrystals P) :=
    fun Y => S i Y ∧ IsPerverse P Y.as.as
  have hR : R' ≤ R := fun Y hY => ⟨(h i).le_negated _ hY.1, hY.2⟩
  have hU : ∀ N N', R' N → R N' → Function.Bijective ((U i).map : (N ⟶ N') → _) :=
    fun _ _ hN hN' => (h i).bijective_source hN.1 hN'.1
  have hV : ∀ H L, T i H →
      Function.Bijective ((V i).map : ((singleFunctor (A i) (d i)).obj H ⟶ L) → _) :=
    fun _ _ hH => (h i).bijective_window ((h i).withCohomology_singleFunctor hH)
  have hP : ∀ H, T i H → ∃ N, R' N ∧
      Nonempty ((U i).obj N ≅ (V i).obj ((singleFunctor (A i) (d i)).obj H)) := fun H hH => by
    obtain ⟨N, hN, ⟨eN⟩⟩ := (h i).exists_source ((h i).withCohomology_singleFunctor hH)
    obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    exact ⟨_, ⟨hN, (h i).isPerverse hc hN hH eN⟩, ⟨eN⟩⟩
  have hf' : ∀ w, R w → Function.Injective fun g : w ⟶ hoObj m => g ≫ f :=
    fun w hw => hf w.as.as hw.2
  obtain ⟨hS, _⟩ | hz := hF i
  · exact isIso_of_counterparts (U i) (V i) hR (h i).of_mono hU hV hP ⟨hneg, hperv⟩ ⟨hmn, hm⟩ f hf'
      (e i) em (hK _) ⟨hS, hperv⟩ hK₀
  · obtain ⟨H, φ, -, -, -, ⟨eH⟩, _, -⟩ := exists_mono_of_counterparts (U i) (V i) hR
      (h i).of_mono hU hV hP ⟨hneg, hperv⟩ ⟨hmn, hm⟩ f hf' (e i) em (hK _)
    exact (hK₀ (((IsZero.iff_id_eq_zero H).2 ((cancel_mono φ).1 (hz.eq_of_tgt _ _))).of_iso
      eH.symm)).elim

end Families

end SatakeTheory

end
