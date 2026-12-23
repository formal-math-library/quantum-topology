import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointwiseCriterion
import Canon.Lemmas.InfinityCat.Replacement.Proofs.GivenArrow
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekAssembly
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.TupleLevels

/-!
# Universal arrows of crystals are seen on slices

Let `T : W' ⟶ W` be a map of prestacks in groupoids over `V`, and let smooth charts reach every
point of `V`.  An arrow from a crystal on `W'` to the pullback of one on `W` is universal as soon as
its restrictions to the slices at the coproducts of the charts are.

## Main results

* `SatakeTheory.CoarseFunctor.isUniversalArrow_of_crystalSlices`: edges of categories of crystals;
* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_of_isKeptUniversal`: on homotopy categories.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.replacement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh dgPoints underlyingPullback)
open LanglandsSpectral (sliceTotal)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {W' W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {Λ : Type (u + 1)} (a : Λ → V.obj)
  (ha : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (i : Λ) (b : V.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

omit [CharZero k] in
include ha in
/-- Charts that reach every point of the target reach the images of the points of the source. -/
theorem exists_reached_image (w : W.obj) (hw : IsReduced (W.p.obj w))
    (p : PrimeSpectrum (W.p.obj w)) :
    ∃ (i : {w : W.obj // ∃ i, Nonempty (a i ⟶ F.obj w)}) (w' : W.obj) (m : w ⟶ w'),
      Nonempty (i.1 ⟶ w') ∧ (W.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom) := by
  have key : ∀ {A A' : CommAlgCat.{u} k} (h : A = A') (p : PrimeSpectrum A'),
      ∃ p₀ : PrimeSpectrum A, ∀ {B : CommAlgCat.{u} k} (f : A ⟶ B) (g : A' ⟶ B),
        g = eqToHom h.symm ≫ f → f.hom.toRingHom.Smooth →
          p₀ ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) →
            g.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) := by
    rintro A _ rfl p
    refine ⟨p, fun f g hg hf hp => ?_⟩
    obtain rfl : g = f := hg.trans (Category.id_comp f)
    exact ⟨hf, hp⟩
  have hF : V.p.obj (F.obj w) = W.p.obj w := Functor.congr_obj F.w w
  obtain ⟨p₀, hp₀⟩ := key hF p
  obtain ⟨i, b, m, ⟨f⟩, hm, hp⟩ := ha (F.obj w) (hF ▸ hw) p₀
  obtain ⟨w', n, hn⟩ := W.exists_lift w (eqToHom hF.symm ≫ V.p.map m)
  have hB : V.p.obj b = W.p.obj w' :=
    (IsHomLift.codomain_eq W.p (eqToHom hF.symm ≫ V.p.map m) n).symm
  have hn' : W.p.map n = eqToHom hF.symm ≫ V.p.map m ≫ eqToHom hB := by
    simpa using IsHomLift.fac' W.p (eqToHom hF.symm ≫ V.p.map m) n
  obtain ⟨χ, -, -⟩ := V.existsUnique_factor m (F.map n)
    (eqToHom (hB.trans (Functor.congr_obj F.w w').symm))
    (by rw [show V.p.map (F.map n) = _ from Functor.congr_hom F.w n, hn']; simp)
  have key' : ∀ {B B' : CommAlgCat.{u} k} (h : B = B') (f : V.p.obj (F.obj w) ⟶ B),
      f.hom.toRingHom.Smooth → p₀ ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) →
        (f ≫ eqToHom h).hom.toRingHom.Smooth ∧
          p₀ ∈ Set.range (PrimeSpectrum.comap (f ≫ eqToHom h).hom.toRingHom) := by
    rintro B _ rfl f hf hp
    rw [eqToHom_refl, Category.comp_id]
    exact ⟨hf, hp⟩
  obtain ⟨h₁, h₂⟩ := key' hB _ hm hp
  exact ⟨⟨w', i, ⟨f ≫ χ⟩⟩, w', n, ⟨𝟙 w'⟩, hp₀ _ _ hn' h₁ h₂⟩

include ha in
/-- Sections descend along the tuples of charts of the images of the points. -/
theorem descends_imageTuples :
    Descends (moduleOneProj k) (dgPoints.algebra W.deRham)
      (replacement.desc (tupleSlicesBase a (imagePoints F))) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints W.deRham
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  refine descends_tupleSlices a (imagePoints F) hq _ ?_
  have h := descends_moduleOne_of_moduleFamily (f := 𝟙 _)
    (by
      rw [Category.id_comp]
      exact descends_reachedPoints W Subtype.val (exists_reached_image F a ha))
  rw [Category.id_comp] at h
  have e : W.reachedPoints (Subtype.val : {w : W.obj // ∃ i, Nonempty (a i ⟶ F.obj w)} → _) =
      receivingVertices a (imagePoints F) := by
    ext y
    exact ⟨fun ⟨⟨_, i, ⟨f⟩⟩, ⟨g⟩⟩ => ⟨i, ⟨f ≫ F.map g⟩⟩, fun h => ⟨⟨_, h⟩, ⟨𝟙 _⟩⟩⟩
  rwa [e] at h

section Level

variable {a} {j : LabelledSimplex Λ} {b : V.obj} {ι : ∀ p, a (j.label p) ⟶ b}
  (hι : ∀ {y : V.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p)

/-- Crystals on the slice at a coproduct of charts, as sections over the level. -/
def levelSections : (QCoh (sliceTotal F b).deRham : SSet.{u + 1}) ⟶
    sectionsOver (moduleOneProj k)
      (levelBase (tupleSlicesBase a (imagePoints F)) (dgPoints.algebra W.deRham) j) :=
  have := isIso_sliceLevel F a hι
  Prestack.sheafSections (isCoCartesianFibration_moduleFamilyProj k) (inv (sliceLevel F a ι))
    (by
      rw [IsIso.inv_comp_eq, levelBase, reassoc_of% sliceLevel_base, Prestack.dgPointsMap_algebra])

/-- They are all the sections. -/
theorem isEquivalence_levelSections : InfinityCat.IsEquivalence (levelSections F hι) := by
  have := quasicategory_dgAlgebra k
  have := isIso_sliceLevel F a hι
  exact Prestack.isEquivalence_sheafSections _
    (MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _) _

/-- The sections of a restricted crystal are the restricted sections. -/
theorem underlyingPullback_levelSections :
    underlyingPullback (deRhamMap (elementsProj W _)) ≫ levelSections F hι =
      (Prestack.sectionsIso (isCoCartesianFibration_moduleFamilyProj k) W.deRham).inv ≫
        restriction (moduleOneProj k) ((tupleSlicesBase a (imagePoints F)).app (op j)) rfl := by
  have := isIso_sliceLevel F a hι
  have hM := isCoCartesianFibration_moduleFamilyProj k
  rw [Prestack.underlyingPullback_eq_restriction hM, levelSections, Prestack.sheafSections]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, restriction_comp]
  exact congrArg (_ ≫ ·) (restriction_congr _ _ (by rw [IsIso.inv_comp_eq, sliceLevel_base]))

variable (T : W'.toBasedCategory ⥤ᵇ W.toBasedCategory)

omit [CharZero k] in
/-- The levels lie over each other as the base change asks. -/
theorem tupleSlicesMap_levelBase (j : LabelledSimplex Λ) :
    (tupleSlicesMap a (imagePoints F) (Prestack.dgPointsMap (deRhamMap T)) _
        (dgPointsMap_imagePoints F T)).app (op j) ≫
        levelBase (tupleSlicesBase a (imagePoints F)) (dgPoints.algebra W.deRham) j =
      levelBase (tupleSlicesBase a (imagePoints (T.comp F))) (dgPoints.algebra W'.deRham) j := by
  rw [levelBase, ← Category.assoc, tupleSlicesMap_base, Category.assoc,
    Prestack.dgPointsMap_algebra]

/-- Pullback of crystals between slices is restriction of their sections. -/
theorem levelSections_change :
    underlyingPullback (deRhamMap (sliceChange F T b)) ≫ levelSections (T.comp F) hι =
      levelSections F hι ≫ restriction (moduleOneProj k)
        ((tupleSlicesMap a (imagePoints F) (Prestack.dgPointsMap (deRhamMap T)) _
          (dgPointsMap_imagePoints F T)).app (op j)) (tupleSlicesMap_levelBase F T j) := by
  have := isIso_sliceLevel F a hι
  have := isIso_sliceLevel (T.comp F) a hι
  refine Prestack.sheafSections_square _ _ _ _ _ _ ?_
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← IsIso.comp_inv_eq, IsIso.inv_inv, sliceLevel_change]

end Level

include ha in
/-- **Universal arrows of crystals are seen on the slices at charts of the target.** -/
theorem isUniversalArrow_of_crystalSlices (T : W'.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {P : ObjectProperty V.obj} (hP : ∀ i, P (a i))
    (hpair : ∀ i b, P b → ∃ (c : V.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
      ∀ {y : V.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {M : (QCoh W'.deRham : SSet.{u + 1}) _⦋0⦌} {N : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    (η : Edge M ((underlyingPullback (deRhamMap T)).app _ N))
    (h : ∀ b, P b → ∃ η' : Edge
        ((underlyingPullback (deRhamMap (elementsProj W' ((T.comp F).toFunctor ⋙
          coyoneda.obj (op b))))).app _ M)
        ((underlyingPullback (deRhamMap (sliceChange F T b))).app _
          ((underlyingPullback (deRhamMap (elementsProj W _))).app _ N)),
      η'.edge = (underlyingPullback (deRhamMap (elementsProj W' _))).app _ η.edge ∧
        IsUniversalArrow (underlyingPullback (deRhamMap (sliceChange F T b))) η') :
    IsUniversalArrow (underlyingPullback (deRhamMap T)) η := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  have := fun W : Prestack k => InfinityCat.quasicategory_of_iso (Prestack.sectionsIso hM W)
  have hv : Prestack.dgPointsMap (deRhamMap T) ≫ dgPoints.algebra W.deRham =
      dgPoints.algebra W'.deRham := Prestack.dgPointsMap_algebra _
  have hsq : underlyingPullback (deRhamMap T) ≫ (Prestack.sectionsIso hM W'.deRham).inv =
      (Prestack.sectionsIso hM W.deRham).inv ≫
        restriction (moduleOneProj k) (Prestack.dgPointsMap (deRhamMap T)) hv := by
    rw [Prestack.underlyingPullback_eq_restriction hM]
    simp
  have hsq' : restriction (moduleOneProj k) (Prestack.dgPointsMap (deRhamMap T)) hv ≫
      (Prestack.sectionsIso hM W'.deRham).hom =
      (Prestack.sectionsIso hM W.deRham).hom ≫ underlyingPullback (deRhamMap T) := by
    rw [Prestack.underlyingPullback_eq_restriction hM]
    simp
  have key : IsUniversalArrow (restriction (moduleOneProj k)
      (Prestack.dgPointsMap (deRhamMap T)) hv) (carriedEdge hsq η) := by
    refine isUniversalArrow_restriction (P := tupleSlices a (imagePoints F))
      (P₀ := tupleSlices a (imagePoints (T.comp F))) hq
      (tupleSlicesMap a (imagePoints F) (Prestack.dgPointsMap (deRhamMap T)) _
        (dgPointsMap_imagePoints F T)) (Prestack.dgPointsMap (deRhamMap T)) hv
      (fun j => tupleSlicesMap_base a (imagePoints F) _ _ _ j) (tupleSlicesMap_levelBase F T)
      (descends_imageTuples F a ha) (descends_imageTuples (T.comp F) a ha) _ fun j => ?_
    obtain ⟨b, ι, hb, hι⟩ := exists_coproduct_tuple a P ⊤ (fun i b hb => by
      obtain ⟨c, m, n, hc, huniv⟩ := hpair i b hb
      exact ⟨c, m, n, hc, trivial, huniv⟩) hP j.label
    obtain ⟨η', hη', hu⟩ := h b hb
    have hsqj := levelSections_change F hι T
    have hN := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingPullback_levelSections F hι) (op ⦋0⦌)) N :)
    have hM₀ := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingPullback_levelSections (T.comp F) hι) (op ⦋0⦌)) M :)
    have he := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (underlyingPullback_levelSections (T.comp F) hι) (op ⦋1⦌)) η.edge :)
    have huj := hu.map_square (isEquivalence_levelSections F hι)
      (isEquivalence_levelSections (T.comp F) hι) hsqj
    refine ⟨(carriedEdge hsqj η').ofEq hM₀ (congrArg _ hN), ?_,
      huj.of_endpoints_eq hM₀ hN _ rfl⟩
    exact (congrArg ((levelSections (T.comp F) hι).app (op ⦋1⦌)) hη').trans he
  have hM₀ := (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Prestack.sectionsIso hM W'.deRham).inv_hom_id (op ⦋0⦌)) M :)
  have hN := (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Prestack.sectionsIso hM W.deRham).inv_hom_id (op ⦋0⦌)) N :)
  have he := (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Prestack.sectionsIso hM W'.deRham).inv_hom_id (op ⦋1⦌)) η.edge :)
  exact (key.map_square (isEquivalence_of_isIso _) (isEquivalence_of_isIso _)
    hsq').of_endpoints_eq hM₀ hN η he.symm

include ha in
/-- **Universal arrows of crystals are seen on the slices at charts of the target**, on homotopy
categories. -/
theorem isUniversalArrowTo_of_isKeptUniversal (T : W'.toBasedCategory ⥤ᵇ W.toBasedCategory)
    {P : ObjectProperty V.obj} (hP : ∀ i, P (a i))
    (hpair : ∀ i b, P b → ∃ (c : V.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
      ∀ {y : V.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {M : Prestack.qcohHo.obj (op W'.deRham)} {N : Prestack.qcohHo.obj (op W.deRham)}
    {η : M ⟶ (Prestack.sheafPullback (deRhamMap T)).obj N}
    (h : ∀ b, P b → Prestack.IsKeptUniversal (deRhamMap_sliceChange_comp F T b).symm η) :
    (Prestack.sheafPullback (deRhamMap T)).IsUniversalArrowTo η := by
  have := fun W : Prestack k => (Prestack.isStableCategory_qcoh W).quasicategory
  obtain ⟨M, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨N, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective N
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq η
  have key := isUniversalArrow_of_crystalSlices F a ha T hP hpair e fun b hb =>
    ⟨(e.map _).ofEq rfl (Prestack.underlyingPullback_app_of_eq
      (deRhamMap_sliceChange_comp F T b).symm N), rfl,
      Prestack.isUniversalArrow_of_isUniversalArrowTo _ _
        (Prestack.isUniversalArrowTo_homMk_map _ e (h b hb) _)⟩
  intro Z
  obtain ⟨z, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Z
  exact key.bijective_homMk z

end SatakeTheory.CoarseFunctor

end
