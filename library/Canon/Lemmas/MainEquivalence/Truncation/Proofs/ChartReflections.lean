import Canon.Lemmas.MainEquivalence.Truncation.Proofs.LevelReflections
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.VanishingOn
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ChartTStructure

/-!
# Reflections of crystals glue from charts

Let smooth charts reach every point of a prestack in groupoids and have smooth coproducts, and let
a triangulated class of crystals on the scheme of each smooth point be kept by inverse image along
smooth maps, such as the crystals that vanish on an open part.  If the restrictions of a crystal to
the charts have reflections into these classes that smooth maps keep, the crystal has a reflection
into the crystals with restrictions in the classes.

## Main results

* `SatakeTheory.MainEquivalence.exists_distTriang_of_charts`
-/

noncomputable section

universe u

open CategoryTheory SSet Pretriangulated
open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement
open LanglandsStatement (schemeDeRham)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh dgPoints underlyingPullback isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k)

/-- The crystals that vanish on a class of points form a triangulated subcategory. -/
instance (U : ObjectProperty X.obj) (b : X.obj) : (vanishingOn U b).IsTriangulated := by
  have hG {c : X.obj} (f : b ⟶ c) : IsExactFunctor (pointPullback f) :=
    StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero
    (C := StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b))))
  exact
    { exists_zero := ⟨Z, hZ, fun _ f _ _ => (hG f).isZero hZ⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ c f hf hc =>
        have ⟨_, h⟩ := hG f T hT
        Triangle.isZero₂_of_isZero₁₃ _ h (h₁ c f hf hc) (h₃ c f hf hc) }

/-- The restrictions of a crystal to the points are inverse images of each other. -/
theorem nonempty_pointPullback_iso {c d : X.obj} (g : c ⟶ d) (M) :
    Nonempty ((pointPullback g).obj ((StableHomotopy.map (isStableCategory_qcoh _) _
      (pointRestriction X c)).obj M) ≅ (StableHomotopy.map _ _ (pointRestriction X d)).obj M) := by
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (schemeDeRham (pointSpec d)))
    (CoarseFunctor.Frame.areNaturallyEquivalent_pointRestriction g)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  exact h.map fun i => i.app M

variable {Λ : Type (u + 1)} (a : Λ → X.obj) (P : ObjectProperty X.obj)
  (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  (hP : ∀ i, P (a i))
  (hpair : ∀ (i : Λ) (b : X.obj), P b → ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
    smoothPointMaps X n ∧
      ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (B : ∀ b : X.obj,
    ObjectProperty (StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))))
  [∀ b, (B b).IsTriangulated] [∀ b, (B b).IsClosedUnderIsomorphisms]
  (hB : ∀ {b c : X.obj} (g : b ⟶ c), P b → P c → smoothPointMaps X g → ∀ M, B b M →
    B c ((pointPullback g).obj M))

include ha hP hpair hB in
/-- **Reflections of crystals glue from charts.** -/
theorem exists_distTriang_of_charts (F : StableHomotopy (isStableCategory_qcoh X.deRham))
    (hF : ∀ i, ∃ (A Z : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec (a i)))))
      (u : A ⟶ (StableHomotopy.map _ _ (pointRestriction X (a i))).obj F)
      (w : (StableHomotopy.map _ _ (pointRestriction X (a i))).obj F ⟶ Z) (δ : Z ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk u w δ ∈ distTriang _ ∧ B (a i) Z ∧ ∀ {c : X.obj} (g : a i ⟶ c), P c →
          smoothPointMaps X g → (B c).leftOrthogonal ((pointPullback g).obj A)) :
    let Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh X.deRham)) := fun N =>
      ∀ i, B (a i) ((StableHomotopy.map _ _ (pointRestriction X (a i))).obj N)
    ∃ (A Z : StableHomotopy (isStableCategory_qcoh X.deRham)) (u : A ⟶ F) (w : F ⟶ Z)
      (δ : Z ⟶ A⟦(1 : ℤ)⟧), Triangle.mk u w δ ∈ distTriang _ ∧ Q.leftOrthogonal A ∧ Q Z := by
  intro Q
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  obtain ⟨_, _⟩ := isMultiplicative_smoothPointMaps X
  choose b ι hb hι using fun j : InjectiveSimplex Λ =>
    exists_coproduct_tuple a P (smoothPointMaps X) hpair hP j.obj.label
  have hd : Descends (moduleOneProj k) (dgPoints.algebra X.deRham)
      (replacement.desc (injectiveTuplesBase a (classicalPoints X))) :=
    descends_injectiveTuples a (classicalPoints X) hq _ (by
      have h := descends_moduleOne_of_moduleFamily (f := 𝟙 _)
        (by rw [Category.id_comp]; exact descends_reachedPoints X a ha)
      rwa [Category.id_comp] at h)
  have := fun W : Prestack k => (isStableCategory_qcoh W).quasicategory
  let D := sectionsDiagram (moduleOneProj k) (dgPoints.algebra X.deRham)
    (injectiveTuplesBase a (classicalPoints X))
  have hS (j : InjectiveSimplex Λ) : IsStableCategory (D.obj j) :=
    isStableCategory_tupleSections X a (hι j)
  -- sections over the tuples are the crystals on the schemes of the coproducts
  let V (j : InjectiveSimplex Λ) := Prestack.sheafSections hM (tuplesScheme (hι j))
    (tuplesScheme_algebra (hι j))
  have hV (j) : InfinityCat.IsEquivalence (V j) :=
    Prestack.isEquivalence_sheafSections hM (trivialFibrations_tuplesScheme (hι j)) _
  let v (j) := StableHomotopy.map (isStableCategory_qcoh _) (hS j) (V j)
  let e (j) := StableHomotopy.map (hS j) (isStableCategory_qcoh _) (levelSheaf X a (ι j))
  have he (j) : (e j).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_levelSheaf X a (hι j))
  have hve (j) : v j ⋙ e j = 𝟭 _ :=
    (StableHomotopy.map_comp (hD := hS j) _ _).symm.trans
      ((congrArg (StableHomotopy.map _ _) (sheafSections_levelSheaf X a (hι j))).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
  have hpull {c d : X.obj} (g : c ⟶ d) :
      SSet.PreservesSmallColimits.{u} (underlyingPullback (pointMap g)) :=
    preservesSmallColimits_underlyingPullback_field _
  have hD {i j : InjectiveSimplex Λ} (f : i ⟶ j) : ∃ s : b i ⟶ b j, smoothPointMaps X s ∧
      SSet.PreservesSmallColimits.{u} (D.map f) ∧
        pointPullback s ⋙ v j = v i ⋙ StableHomotopy.map (hS i) (hS j) (D.map f) := by
    let φ := (AsSmall.down.map f.1.1).toOrderHom
    obtain ⟨s, hs, -⟩ := hι i fun p => eqToHom (congrArg a (f.1.2 p).symm) ≫ ι j (φ p)
    have hsq : underlyingPullback (pointMap s) ≫ V j = V i ≫ D.map f :=
      Prestack.sheafSections_square hM (pointMap s) (tuplesScheme_algebra (hι j))
        (tuplesScheme_algebra (hι i)) _ (map_op_levelBase f.1)
        (tuplesScheme_pointMap (hι j) (hι i) hs)
    refine ⟨s, ?_, preservesSmallColimits_of_isEquivalence_comp (hV i) (hsq ▸
      PresentableObj.preservesSmallColimits_comp (hpull s) (hV j).preservesSmallColimits),
      (StableHomotopy.map_comp _ _).symm.trans ((congrArg (StableHomotopy.map _ (hS j)) hsq).trans
        (StableHomotopy.map_comp _ _))⟩
    refine property_of_injective a P (smoothPointMaps X) hpair (l := j.obj.label) f.2 (hb i)
      (ι' := fun p => eqToHom (congrArg a (f.1.2 p)) ≫ ι i p) ?_ (hι j) fun p => ?_
    · intro z ψ
      obtain ⟨s, hs, hs'⟩ := hι i fun p => eqToHom (congrArg a (f.1.2 p).symm) ≫ ψ p
      exact ⟨s, fun p => by simp [hs p], fun s' h => hs' s' fun p => by simp [← h p]⟩
    · simp [hs p, φ]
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
  let B' (j : InjectiveSimplex Λ) : ObjectProperty (StableHomotopy (hS j)) :=
    (B (b j)).inverseImage (e j)
  have hB'₁ (j) : (B' j).IsTriangulated := by
    obtain ⟨h₁, h₂⟩ : ∃ _ : (e j).CommShift ℤ, (e j).IsTriangulated :=
      StableHomotopy.exists_isTriangulated_map.{u} (hC := hS j) (hD := isStableCategory_qcoh _)
        (isEquivalence_levelSheaf X a (hι j)).preservesSmallColimits
    exact inferInstanceAs ((B (b j)).inverseImage (e j)).IsTriangulated
  have hr (j : InjectiveSimplex Λ) : SSet.PreservesSmallColimits.{u} (tupleSections X a j.obj) := by
    refine preservesSmallColimits_of_comp_isEquivalence (isEquivalence_levelSheaf X a (hι j)) ?_
    rw [tupleSections_levelSheaf]
    exact preservesSmallColimits_underlyingPullback_field _
  have hread (j) (M) : (e j).obj ((StableHomotopy.map (isStableCategory_qcoh _) (hS j)
      (tupleSections X a j.obj)).obj M) =
        (StableHomotopy.map _ (isStableCategory_qcoh _) (pointRestriction X (b j))).obj M :=
    Functor.congr_obj ((StableHomotopy.map_comp _ _).symm.trans
      (congrArg (StableHomotopy.map _ _) (tupleSections_levelSheaf X a (ι j)))) M
  have hB' {i j : InjectiveSimplex Λ} (f : i ⟶ j) (N) (hN : B' i N) :
      B' j ((StableHomotopy.map (hS i) (hS j) (D.map f)).obj N) := by
    obtain ⟨s, hs, -, hsq⟩ := hD f
    obtain ⟨m⟩ := nonempty_obj_obj_iso (hve i) N
    refine (B (b j)).prop_of_iso ((e j).mapIso (eqToIso (Functor.congr_obj hsq _) ≪≫
      (StableHomotopy.map (hS i) (hS j) (D.map f)).mapIso m)) ?_
    exact (congrArg (B (b j)) (Functor.congr_obj (hve j) _)).mpr (hB s (hb i) (hb j) hs _ hN)
  have hlevel (j : InjectiveSimplex Λ) : ∃ (A Z : StableHomotopy (hS j))
      (u : A ⟶ (StableHomotopy.map _ (hS j) (tupleSections X a j.obj)).obj F) (w : _ ⟶ Z)
      (δ : Z ⟶ A⟦(1 : ℤ)⟧), Triangle.mk u w δ ∈ distTriang _ ∧ B' j Z ∧
        ∀ {l : InjectiveSimplex Λ} (f : j ⟶ l), (B' l).leftOrthogonal
          ((StableHomotopy.map (hS j) (hS l) (D.map f)).obj A) := by
    obtain ⟨A, Z, u, w, δ, hT, hZ, hA⟩ := hF (j.obj.label 0)
    obtain ⟨m⟩ := nonempty_pointPullback_iso X (ι j 0) F
    obtain ⟨n⟩ := nonempty_obj_obj_iso (hve j) ((StableHomotopy.map _ (hS j)
      (tupleSections X a j.obj)).obj F)
    have h₁ : IsExactFunctor (pointPullback (ι j 0)) :=
      StableHomotopy.isExactFunctor_map.{u, u + 1} (hpull (ι j 0))
    have h₂ : IsExactFunctor (v j) :=
      StableHomotopy.isExactFunctor_map.{u, u + 1} (hV j).preservesSmallColimits
    obtain ⟨u', w', δ', hT'⟩ := exists_distTriang_map (h₁.comp h₂)
      ((v j).mapIso (m ≪≫ eqToIso (hread j F).symm) ≪≫ n) hT
    refine ⟨_, _, u', w', δ', hT', ?_, fun {l} f => ?_⟩
    · exact (congrArg (B (b j)) (Functor.congr_obj (hve j) ((pointPullback (ι j 0)).obj Z))).mpr
        (hB (ι j 0) (hP _) (hb j) (hfirst j) Z hZ)
    · obtain ⟨s, hs, -, hsq⟩ := hD f
      have hcomp : pointPullback (ι j 0 ≫ s) = pointPullback (ι j 0) ⋙ pointPullback s := by
        refine Eq.trans ?_ (StableHomotopy.map_comp _ _)
        rw [← Prestack.underlyingPullback_comp, ← pointMap_comp]
      have h₃ : IsExactFunctor (e l) := StableHomotopy.isExactFunctor_map.{u, u + 1}
        (isEquivalence_levelSheaf X a (hι l)).preservesSmallColimits
      intro N φ hN
      let ψ : (pointPullback (ι j 0 ≫ s)).obj A ≅ (e l).obj ((StableHomotopy.map (hS j) (hS l)
          (D.map f)).obj ((v j).obj ((pointPullback (ι j 0)).obj A))) :=
        eqToIso (Functor.congr_obj hcomp A) ≪≫ eqToIso (Functor.congr_obj (hve l) _).symm ≪≫
          (e l).mapIso (eqToIso (Functor.congr_obj hsq _))
      have key : ψ.hom ≫ (e l).map φ = 0 :=
        hA (ι j 0 ≫ s) (hb l) (MorphismProperty.comp_mem _ _ _ (hfirst j) hs) _ hN
      exact (e l).map_injective (((cancel_epi ψ.hom).1 (key.trans Limits.comp_zero.symm)).trans
        (h₃.map_zero _ _).symm)
  obtain ⟨A, Z, u, w, δ, hT, hA, hZ⟩ := exists_distTriang_of_descends.{u} hq hd
    (isStableCategory_qcoh X.deRham) (c := (Prestack.sectionsIso hM X.deRham).inv)
    (isEquivalence_of_isIso _) hS (r := fun j => tupleSections X a j.obj) (fun j => rfl) hr
    (fun f => (hD f).choose_spec.2.1) B' hB' F hlevel
  have hQ (N) : (∀ j, B' j ((StableHomotopy.map _ (hS j) (tupleSections X a j.obj)).obj N)) ↔
      Q N := by
    refine ⟨fun h i => ?_, fun h j => ?_⟩
    · obtain ⟨s, hs⟩ := hlast i
      obtain ⟨m⟩ := nonempty_pointPullback_iso X s N
      exact (B (a i)).prop_of_iso m (hB s (hb _) (hP i) hs _
        ((congrArg (B _) (hread ⟨singleLabel i⟩ N)).mp (h _)))
    · obtain ⟨m⟩ := nonempty_pointPullback_iso X (ι j 0) N
      exact (congrArg (B _) (hread j N)).mpr ((B (b j)).prop_of_iso m
        (hB (ι j 0) (hP _) (hb j) (hfirst j) _ (h _)))
  exact ⟨A, Z, u, w, δ, hT, fun N φ hN => hA φ ((hQ N).2 hN), (hQ Z).1 hZ⟩

end SatakeTheory.MainEquivalence

end
