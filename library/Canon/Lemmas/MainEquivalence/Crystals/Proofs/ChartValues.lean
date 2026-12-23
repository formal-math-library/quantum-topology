import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues

/-!
# Values of crystals at smooth points and complexes of modules

The value of a crystal at a point over a smooth algebra vanishes in the degrees in which the complex
of modules over the operators of the algebra has no cohomology.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.smoothPoint`: a point over a smooth algebra, as a point over the
  reduction.
* `SatakeTheory.CoarseFunctor.Joint.homologyVanishes_smoothPoint_iff`: the vanishing of values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits SSet DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals
open DerivedCategory (homologyFunctor)
open LanglandsTheory (CrystalPoint)
open LanglandsTheory.CrystalPoint (dgPoint isSeparated_of_fullSubcategory mapPoints ofReductionPoint
  schemePrestack smooth_of_fullSubcategory valueTuple_pullback_deRhamMap)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory sectionsAlgebra

variable {k : Type u} [Field k]

section Spectrum

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The identity of the spectrum of a smooth algebra, as a point over its reduction. -/
def spectrumPoint : ReductionPoint (algebraSpec k R).obj :=
  (ClassicalPoint.toReductionPoint (𝟙 ((algSpec (CommRingCat.of k)).obj
    (op (CommAlgCat.of k R))))).obj
      ⟨⟨.of k R, AlgHom.id k R⟩, inferInstanceAs (Algebra.FiniteType k R)⟩

/-- Its map to the spectrum is an isomorphism. -/
theorem isIso_spectrumPoint [CharZero k] : IsIso (spectrumPoint k R).2.left := by
  have : IsReduced R := Algebra.Smooth.isReduced_of_field k
  have : IsIso (ClassicalPoint.reduced (⟨.of k R, AlgHom.id k R⟩ : ClassicalPoint k R)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero _).2 fun _ hx =>
      (mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)).eq_zero,
        Ideal.Quotient.mk_surjective⟩
  exact inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (CommRingCat.of k)).map
    (ClassicalPoint.reduced (⟨.of k R, AlgHom.id k R⟩ : ClassicalPoint k R)).op ≫ 𝟙 _)))

end Spectrum

section Points

variable [CharZero k] {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- A point over a smooth algebra, as a point over its reduction. -/
def smoothPoint : CrystalPoint X :=
  (mapPoints (pointFunctor X (𝟙 (pointSpec w)))).obj
    ((ofReductionPoint (pointSpec w)).obj (spectrumPoint k (X.p.obj w)))

/-- The point over the reduction is an image of the point. -/
theorem nonempty_hom_smoothPoint : Nonempty (w ⟶ (smoothPoint w).pt) :=
  ⟨((sliceSection X (𝟙 (pointSpec w))).obj
    ((ofReductionPoint (pointSpec w)).obj (spectrumPoint k (X.p.obj w))).pt).2.down⟩

end Points

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [CharZero k]

/-- The value of a crystal on the spectrum of a smooth algebra vanishes in the degrees in which its
complex of modules has no cohomology. -/
theorem homologyVanishes_spectrumPoint_iff {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] {n : ℕ} (c : CoordinateSystem k R (Fin n))
    (F : StableHomotopy (isStableCategory_qcoh (schemePrestack (algebraSpec k R).obj).deRham))
    (i : ℤ) : (∀ a, ((valueTuple (schemePrestack (algebraSpec k R).obj).deRham F.as.as
        (dgPoint ((ofReductionPoint (algebraSpec k R).obj).obj (spectrumPoint k R)))).obj
          a).toDGModule.HomologyVanishes i) ↔
      IsZero ((homologyFunctor _ (-i)).obj ((moduleCrystal k R).inv.obj F)) := by
  let _ (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule X.obj) := HasDerivedCategory.standard _
  obtain ⟨E, hE, hloc, -, -, -, -, hR⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  have := (hE (algebraSpec k R)).isEquivalence
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := E (algebraSpec k R)) F
  have : IsIso (spectrumPoint k R).2.left := isIso_spectrumPoint k R
  have hW := isAffineOpen_algebraSpec k R
  refine ((hE (algebraSpec k R)).homologyVanishes_iff (F := F.as.as) e (c := spectrumPoint k R)
    (inferInstanceAs (Algebra.Smooth k R)) inferInstance hW
      (Set.range_eq_univ.2 (spectrumPoint k R).2.left.surjective) i).trans ?_
  obtain ⟨c'⟩ := c.nonempty_of_algEquiv (spectrumFunctions k R).symm
  have := hloc (algebraSpec k R)
  obtain ⟨u, -⟩ := hR.hasSameElements hW c' (spectrumFunctions k R) (-i)
  have h : sheafPullback ((schemeDeRham k).map ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (spectrumFunctions k R).toAlgHom).op ≫
        SmoothCrystalsLight.openPoint hW)) = 𝟭 _ := by
    refine (congrArg (fun f => sheafPullback ((schemeDeRham k).map f))
      (algSpec_map_openPoint k R)).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact sheafPullback_id _
  let e' : (sheafPullback ((schemeDeRham k).map ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (spectrumFunctions k R).toAlgHom).op ≫
        SmoothCrystalsLight.openPoint hW))).obj ((E (algebraSpec k R)).obj K) ≅ F :=
    eqToIso (Functor.congr_obj h _) ≪≫ e
  rw [← ((homologyFunctor (ModuleCat.{u} (differentialOperators k R)) (-i)).mapIso
    ((moduleCrystal k R).inv.mapIso e')).isZero_iff, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  exact (u K).toEquiv.subsingleton_congr

/-- **The value of a crystal at a point over a smooth algebra** vanishes in the degrees in which its
complex of modules has no cohomology. -/
theorem homologyVanishes_smoothPoint_iff {X : ClassicalPrestack k} (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n))
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (i : ℤ) :
    (∀ a, ((valueTuple X.deRham F.as.as (dgPoint (smoothPoint w))).obj
        a).toDGModule.HomologyVanishes i) ↔
      IsZero ((homologyFunctor _ (-i)).obj ((chartComplex w).obj F)) :=
  (iff_of_eq (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes i)
    (valueTuple_pullback_deRhamMap (pointFunctor X (𝟙 (pointSpec w))) F.as.as _).symm)).trans
      (homologyVanishes_spectrumPoint_iff c ((chartRestriction w).obj F) i)

end SatakeTheory.CoarseFunctor.Joint
