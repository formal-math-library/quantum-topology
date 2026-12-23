import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekAssembly
import Canon.Lemmas.MainEquivalence.TStructure.InjectiveTuples
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.DescendedTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.TransportedTStructure
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanColimits
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable

/-!
# The t-structure of crystals from those on smooth charts

Let smooth charts reach every point of a prestack in groupoids and have smooth coproducts.  If the
crystals on the schemes of smooth points have t-structures that pullback along smooth maps keeps,
the crystals on the prestack have one, read on the charts.

## Main results

* `SatakeTheory.MainEquivalence.exists_tStructure_of_charts`
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet Triangulated
open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement
open LanglandsStatement (schemeDeRham)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh dgPoints underlyingPullback isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k) {Λ : Type (u + 1)}
  (a : Λ → X.obj)

section Level

variable {j : LabelledSimplex Λ} {b : X.obj} (ι : ∀ p, a (j.label p) ⟶ b)

/-- The dg points of the scheme of the coproduct of a tuple, with the tuple. -/
abbrev schemeTuples : (dgPoints (schemeDeRham (pointSpec b)) : SSet.{u + 1}) ⟶
    (tupleSlices a (classicalPoints X)).obj (op j) :=
  schemeSlice X (𝟙 (pointSpec b)) ≫ pointTuples X a ι

omit [CharZero k] in
/-- They lie over the dg points of the map of the coproduct. -/
theorem schemeTuples_base :
    schemeTuples X a ι ≫ (tupleSlicesBase a (classicalPoints X)).app (op j) =
      Prestack.dgPointsMap (deRhamMap (pointFunctor X (𝟙 (pointSpec b)))) := by
  rw [dgPointsMap_pointFunctor, Category.assoc]
  exact congrArg (_ ≫ ·) (Over.w (elementsOverMap (classicalPoints X) (coproductTuples X a ι)))

omit [CharZero k] in
/-- They lie over the algebras. -/
theorem schemeTuples_algebra :
    schemeTuples X a ι ≫ levelBase (tupleSlicesBase a (classicalPoints X))
      (dgPoints.algebra X.deRham) j = dgPoints.algebra (schemeDeRham (pointSpec b)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (schemeTuples_base X a ι)).trans ?_)
  exact Prestack.dgPointsMap_algebra _

/-- Sections over the tuples as crystals on the scheme of their coproduct. -/
def levelSheaf : (sectionsOver (moduleOneProj k) (levelBase (tupleSlicesBase a (classicalPoints X))
    (dgPoints.algebra X.deRham) j) : SSet.{u + 1}) ⟶ QCoh (schemeDeRham (pointSpec b)) :=
  restriction (moduleOneProj k) (schemeTuples X a ι) (schemeTuples_algebra X a ι) ≫
    (Prestack.sectionsIso (isCoCartesianFibration_moduleFamilyProj k) _).hom

/-- Crystals on the prestack as sections over the tuples. -/
def tupleSections (j : LabelledSimplex Λ) : (QCoh X.deRham : SSet.{u + 1}) ⟶
    sectionsOver (moduleOneProj k) (levelBase (tupleSlicesBase a (classicalPoints X))
      (dgPoints.algebra X.deRham) j) :=
  (Prestack.sectionsIso (isCoCartesianFibration_moduleFamilyProj k) X.deRham).inv ≫
    restriction (moduleOneProj k) ((tupleSlicesBase a (classicalPoints X)).app (op j)) rfl

/-- A crystal on the prestack gives its restriction to the coproduct. -/
theorem tupleSections_levelSheaf :
    tupleSections X a j ≫ levelSheaf X a ι = pointRestriction X b := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  refine Eq.trans ?_ ((Iso.inv_comp_eq _).2
    (Prestack.sectionsIso_hom_comp_underlyingPullback hM _).symm)
  rw [tupleSections, levelSheaf, Category.assoc]
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact (restriction_comp _ _).trans (restriction_congr _ _ (schemeTuples_base X a ι))

variable {ι} (hι : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p)

omit [CharZero k] in
/-- They are a section of the map to the dg points of the scheme. -/
theorem schemeTuples_tuplesScheme : schemeTuples X a ι ≫ tuplesScheme hι = 𝟙 _ := by
  rw [Category.assoc, pointTuples_tuplesScheme, schemeSlice_sliceScheme]

/-- The crystal of the section of a crystal. -/
theorem sheafSections_levelSheaf :
    Prestack.sheafSections (isCoCartesianFibration_moduleFamilyProj k) (tuplesScheme hι)
      (tuplesScheme_algebra hι) ≫ levelSheaf X a ι = 𝟙 _ := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  rw [levelSheaf, ← Category.assoc, Prestack.sheafSections_comp_restriction,
    Prestack.sheafSections,
    Category.assoc, Iso.inv_comp_eq, Category.comp_id]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact (restriction_congr _ (Category.id_comp _) (schemeTuples_tuplesScheme X a hι)).trans
    (restriction_id _ _)

include hι in
/-- Sections over the tuples are the crystals on the scheme of the coproduct. -/
theorem isEquivalence_levelSheaf : InfinityCat.IsEquivalence (levelSheaf X a ι) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  have := InfinityCat.quasicategory_of_iso
    (Prestack.sectionsIso hM (schemeDeRham (pointSpec b)))
  have hd : Descends (moduleOneProj k) (levelBase (tupleSlicesBase a (classicalPoints X))
      (dgPoints.algebra X.deRham) j) (schemeTuples X a ι) := by
    rw [← show _ = levelBase _ _ j from tuplesScheme_algebra hι]
    exact (descends_of_trivialFibration hq.1 (trivialFibrations_tuplesScheme hι)).of_comp_left
      (by rw [schemeTuples_tuplesScheme]; exact descends_id hq.1 _)
  exact IsEquivalence.comp ((descends_iff_isEquivalence _).1 hd) (isEquivalence_of_isIso _)

include hι in
/-- Sections over the tuples form a stable infinity-category. -/
theorem isStableCategory_tupleSections : IsStableCategory (sectionsOver (moduleOneProj k)
    (levelBase (tupleSlicesBase a (classicalPoints X)) (dgPoints.algebra X.deRham) j) :
      SSet.{u + 1}) :=
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := (isStableCategory_qcoh (schemeDeRham (pointSpec b))).quasicategory
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_sectionsOver hq.1 (levelBase (tupleSlicesBase a (classicalPoints X))
    (dgPoints.algebra X.deRham) j)
  isStableCategory_of_isEquivalence (Prestack.isEquivalence_sheafSections hM
    (trivialFibrations_tuplesScheme hι) (tuplesScheme_algebra hι)) (isStableCategory_qcoh _)

end Level

/-- A section of an equivalence is inverse to it. -/
theorem nonempty_obj_obj_iso {A B : Type*} [Category* A] [Category* B] {v : B ⥤ A} {e : A ⥤ B}
    [e.IsEquivalence] (h : v ⋙ e = 𝟭 B) (N : A) : Nonempty (v.obj (e.obj N) ≅ N) :=
  ⟨e.preimageIso (eqToIso (Functor.congr_obj h (e.obj N)))⟩

variable (P : ObjectProperty X.obj)
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  (hP : ∀ i, P (a i))
  (hpair : ∀ (i : Λ) (b : X.obj), P b → ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
    smoothPointMaps X n ∧
      ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (t : ∀ b : X.obj, P b →
    TStructure (StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))))
  (ht : ∀ {b c : X.obj} (hb : P b) (hc : P c) (g : b ⟶ c), smoothPointMaps X g → ∀ (n : ℤ) M,
    ((t b hb).le n M → (t c hc).le n
      ((StableHomotopy.map _ _ (underlyingPullback (pointMap g))).obj M)) ∧
    ((t b hb).ge n M → (t c hc).ge n
      ((StableHomotopy.map _ _ (underlyingPullback (pointMap g))).obj M)))

include ha hpair ht in
/-- **The t-structure of crystals from those on smooth charts.** -/
theorem exists_tStructure_of_charts :
    ∃ T : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)), ∀ n M,
      (T.le n M ↔ ∀ i, (t (a i) (hP i)).le n
        ((StableHomotopy.map _ _ (pointRestriction X (a i))).obj M)) ∧
      (T.ge n M ↔ ∀ i, (t (a i) (hP i)).ge n
        ((StableHomotopy.map _ _ (pointRestriction X (a i))).obj M)) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  obtain ⟨_, _⟩ := isMultiplicative_smoothPointMaps X
  choose b ι hb hι using fun j : InjectiveSimplex Λ =>
    exists_coproduct_tuple a P (smoothPointMaps X) hpair hP j.obj.label
  have hS := fun j => isStableCategory_tupleSections X a (hι j)
  have hd : Descends (moduleOneProj k) (dgPoints.algebra X.deRham)
      (replacement.desc (injectiveTuplesBase a (classicalPoints X))) :=
    descends_injectiveTuples a (classicalPoints X) hq _ (by
      have h := descends_moduleOne_of_moduleFamily (f := 𝟙 _)
        (by rw [Category.id_comp]; exact descends_reachedPoints X a ha)
      rwa [Category.id_comp] at h)
  -- t-structures on the sections over the tuples
  let V (j : InjectiveSimplex Λ) := Prestack.sheafSections hM (tuplesScheme (hι j))
    (tuplesScheme_algebra (hι j))
  have hV (j) : InfinityCat.IsEquivalence (V j) :=
    Prestack.isEquivalence_sheafSections hM (trivialFibrations_tuplesScheme (hι j)) _
  let v (j) := StableHomotopy.map (isStableCategory_qcoh _) (hS j) (V j)
  let e (j) := StableHomotopy.map (hS j) (isStableCategory_qcoh _) (levelSheaf X a (ι j))
  have hv (j) : (v j).IsEquivalence := StableHomotopy.isEquivalence_map (hV j)
  have he (j) : (e j).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_levelSheaf X a (hι j))
  have hve (j) : v j ⋙ e j = 𝟭 _ := by
    refine (StableHomotopy.map_comp (hD := hS j) _ _).symm.trans ?_
    rw [sheafSections_levelSheaf]
    exact congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)
  have hs (j) : ∃ τ : TStructure (StableHomotopy (hS j)), ∀ n N,
      (τ.le n N ↔ (t (b j) (hb j)).le n ((e j).obj N)) ∧
      (τ.ge n N ↔ (t (b j) (hb j)).ge n ((e j).obj N)) := by
    have := (isStableCategory_qcoh (schemeDeRham (pointSpec (b j)))).quasicategory
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh _)
      (hD := hS j) (hV j).preservesSmallColimits
    obtain ⟨τ, hτ⟩ := CoarseFunctor.exists_tStructure_of_equivalence (t (b j) (hb j)) (v j)
      fun K n => ⟨((v j).commShiftIso n).app K⟩
    refine ⟨τ, fun n N => ?_⟩
    obtain ⟨i⟩ := nonempty_obj_obj_iso (hve j) N
    exact ⟨((τ.le n).prop_iff_of_iso i).symm.trans (hτ _ n).1,
      ((τ.ge n).prop_iff_of_iso i).symm.trans (hτ _ n).2⟩
  choose τ hτ using hs
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  let D := sectionsDiagram (moduleOneProj k) (dgPoints.algebra X.deRham)
    (injectiveTuplesBase a (classicalPoints X))
  have hr (j : InjectiveSimplex Λ) : SSet.PreservesSmallColimits.{u} (tupleSections X a j.obj) := by
    obtain ⟨hA, hB, s, h₁, h₂⟩ := isEquivalence_levelSheaf X a (hι j)
    have hs : InfinityCat.IsEquivalence s :=
      ⟨hB, hA, levelSheaf X a (ι j), h₂.symm, h₁.symm⟩
    have h := h₁.comp_left (tupleSections X a j.obj)
    rw [Category.comp_id, ← Category.assoc (tupleSections X a j.obj),
      tupleSections_levelSheaf] at h
    exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h).2
      (PresentableObj.preservesSmallColimits_comp
        (preservesSmallColimits_underlyingPullback_field _) hs.preservesSmallColimits)
  have hD {i j : InjectiveSimplex Λ} (f : i ⟶ j) : SSet.PreservesSmallColimits.{u} (D.map f) ∧
      (∀ n M, (τ i).le n M → (τ j).le n ((StableHomotopy.map (hS i) (hS j) (D.map f)).obj M)) ∧
      ∀ n M, (τ i).ge n M → (τ j).ge n ((StableHomotopy.map (hS i) (hS j) (D.map f)).obj M) := by
    let φ := (AsSmall.down.map f.1.1).toOrderHom
    obtain ⟨s, hs, -⟩ := hι i fun p => eqToHom (congrArg a (f.1.2 p).symm) ≫ ι j (φ p)
    have hW : smoothPointMaps X s := by
      refine property_of_injective a P (smoothPointMaps X) hpair (l := j.obj.label) f.2 (hb i)
        (ι' := fun p => eqToHom (congrArg a (f.1.2 p)) ≫ ι i p) ?_ (hι j) fun p => ?_
      · intro z ψ
        obtain ⟨s, hs, hs'⟩ := hι i fun p => eqToHom (congrArg a (f.1.2 p).symm) ≫ ψ p
        exact ⟨s, fun p => by simp [hs p], fun s' h => hs' s' fun p => by simp [← h p]⟩
      · simp [hs p, φ]
    have hsq : underlyingPullback (pointMap s) ≫ V j = V i ≫ D.map f :=
      Prestack.sheafSections_square hM (pointMap s) (tuplesScheme_algebra (hι j))
        (tuplesScheme_algebra (hι i)) _ (map_op_levelBase f.1)
        (tuplesScheme_pointMap (hι j) (hι i) hs)
    have hpull : SSet.PreservesSmallColimits.{u} (underlyingPullback (pointMap s)) :=
      preservesSmallColimits_underlyingPullback_field _
    have hc (M) : Nonempty ((StableHomotopy.map _ (isStableCategory_qcoh _)
        (underlyingPullback (pointMap s))).obj ((e i).obj M) ≅
          (e j).obj ((StableHomotopy.map (hS i) (hS j) (D.map f)).obj M)) := by
      have hF : StableHomotopy.map _ (isStableCategory_qcoh _) (underlyingPullback (pointMap s)) ⋙
          v j = v i ⋙ StableHomotopy.map (hS i) (hS j) (D.map f) :=
        (StableHomotopy.map_comp _ _).symm.trans
          ((congrArg (StableHomotopy.map _ (hS j)) hsq).trans (StableHomotopy.map_comp _ _))
      obtain ⟨m⟩ := nonempty_obj_obj_iso (hve i) M
      exact ⟨eqToIso (Functor.congr_obj (hve j) _).symm ≪≫ (e j).mapIso
        (eqToIso (Functor.congr_obj hF _) ≪≫ (StableHomotopy.map _ (hS j) (D.map f)).mapIso m)⟩
    refine ⟨preservesSmallColimits_of_isEquivalence_comp (hV i) (hsq ▸
      PresentableObj.preservesSmallColimits_comp hpull (hV j).preservesSmallColimits),
        fun n M hM => (hτ j n _).1.2 ?_, fun n M hM => (hτ j n _).2.2 ?_⟩
    · exact ((t _ _).le n).prop_of_iso (hc M).some
        ((ht (hb i) (hb j) s hW n _).1 ((hτ i n M).1.1 hM))
    · exact ((t _ _).ge n).prop_of_iso (hc M).some
        ((ht (hb i) (hb j) s hW n _).2 ((hτ i n M).2.1 hM))
  obtain ⟨T, hT, hT'⟩ := exists_tStructure_of_descends.{u} hq hd (isStableCategory_qcoh X.deRham)
    (c := (Prestack.sectionsIso hM X.deRham).inv) (isEquivalence_of_isIso _) (E := D.obj) hS
    (d := fun j => 𝟙 _) (fun j => isEquivalence_of_isIso (𝟙 (D.obj j)))
    (r := fun j => tupleSections X a j.obj) (fun j => Category.comp_id _) hr τ
    fun {i j} f => ⟨D.map f, (hD f).1, (Category.comp_id _).trans (Category.id_comp _).symm,
      (hD f).2.1 0, (hD f).2.2 0⟩
  -- a tuple is read on its first member
  let R (c : X.obj) := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
    (pointRestriction X c)
  have hR {c d : X.obj} (hc : P c) (hd : P d) (g : c ⟶ d) (hg : smoothPointMaps X g) (n : ℤ) (M) :
      ((t c hc).le n ((R c).obj M) → (t d hd).le n ((R d).obj M)) ∧
        ((t c hc).ge n ((R c).obj M) → (t d hd).ge n ((R d).obj M)) := by
    have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
      (hD := isStableCategory_qcoh (schemeDeRham (pointSpec d)))
      (CoarseFunctor.Frame.areNaturallyEquivalent_pointRestriction g)
    rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
    obtain ⟨m⟩ := h
    exact ⟨fun h => ((t d hd).le n).prop_of_iso (m.app M) ((ht hc hd g hg n _).1 h),
      fun h => ((t d hd).ge n).prop_of_iso (m.app M) ((ht hc hd g hg n _).2 h)⟩
  have hread (j) (M) : (e j).obj ((StableHomotopy.map (isStableCategory_qcoh _) (hS j)
      (tupleSections X a j.obj)).obj M) = (R (b j)).obj M :=
    Functor.congr_obj ((StableHomotopy.map_comp _ _).symm.trans
      (congrArg (StableHomotopy.map _ _) (tupleSections_levelSheaf X a (ι j)))) M
  have hfirst (j) : smoothPointMaps X (ι j 0) :=
    property_of_injective a P (smoothPointMaps X) hpair (l := j.obj.label) (m := 0)
      (g := fun _ => 0) (fun p q _ => (Fin.fin_one_eq_zero p).trans (Fin.fin_one_eq_zero q).symm)
      (hP _) (ι' := fun _ => 𝟙 (a (j.obj.label 0))) (fun f => ⟨f 0, fun p => by
        obtain rfl := Fin.fin_one_eq_zero p
        exact Category.id_comp _, fun t ht => (Category.id_comp t).symm.trans (ht 0)⟩) (hι j)
      fun _ => Category.id_comp _
  have hlast (i : Λ) : ∃ s : b ⟨singleLabel i⟩ ⟶ a i, smoothPointMaps X s := by
    obtain ⟨s, hs, -⟩ := hι ⟨singleLabel i⟩ fun _ => 𝟙 (a i)
    have : IsIso s := ⟨ι ⟨singleLabel i⟩ 0, (hι ⟨singleLabel i⟩ _).unique (fun p => by
      obtain rfl := Fin.fin_one_eq_zero p
      exact ((reassoc_of% hs 0) _).trans (Category.id_comp _)) fun p => Category.comp_id _, hs 0⟩
    exact ⟨s, MorphismProperty.of_isIso _ s⟩
  refine ⟨T, fun n M => ⟨(hT n M).trans ⟨fun h i => ?_, fun h j => ?_⟩,
    (hT' n M).trans ⟨fun h i => ?_, fun h j => ?_⟩⟩⟩
  · obtain ⟨s, hs⟩ := hlast i
    exact (hR _ _ s hs n M).1 (hread _ M ▸ (hτ _ n _).1.1 (h ⟨singleLabel i⟩))
  · exact (hτ j n _).1.2 (hread j M ▸ (hR _ _ _ (hfirst j) n M).1 (h _))
  · obtain ⟨s, hs⟩ := hlast i
    exact (hR _ _ s hs n M).2 (hread _ M ▸ (hτ _ n _).2.1 (h ⟨singleLabel i⟩))
  · exact (hτ j n _).2.2 (hread j M ▸ (hR _ _ _ (hfirst j) n M).2 (h _))

end SatakeTheory.MainEquivalence

end
