import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SpectrumPoints
import Canon.Lemmas.MainEquivalence.CasselmanShalika.GroundPairs
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OrbitCrystals
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChartPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedValues
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# The crystals of the Satake category at a pair of loops

The crystal of an intersection cohomology object at the pair of `1` and a loop over the ground field
in its open orbit is the unit up to a translate, by the dimension of the orbit.

## Main definitions

* `SatakeTheory.MainEquivalence.toGround`: the point of the spectrum of the ground field.
* `SatakeTheory.MainEquivalence.groundPairAt`: the pair.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_groundPairAt_unitObject_iso`: this statement.
* `SatakeTheory.MainEquivalence.nonempty_loopValue_pullback_groundPair_iso`: the value of the kernel.
-/

noncomputable section

universe w u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsSatake
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet (hoObj)
open SatakeTheory.CoarseFunctor (hoPull unitObject)

namespace SatakeTheory.MainEquivalence

section Pairs

variable {k : Type u} [Field k]

/-- The map from the final prestack to the spectrum of the ground field. -/
def toGround (k : Type u) [CommRing k] : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))).toBasedCategory :=
  ClassicalPrestack.toFunctor (fun R : CommAlgCat.{u} k => CommAlgCat.ofHom (Algebra.ofId k R))
    fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (g : LoopGroup k H k) (i : Fin 2)

/-- The pair of `1` and a loop, in one of the two orders. -/
@[reducible] def groundPairAt : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin 2)).toBasedCategory :=
  ((LoopFamily.ofGround (1 : LoopGroup k H k)).point.comp (groundPair g i)).comp (lastPair k H)

/-- The quotient of this pair. -/
theorem between_groundPairAt (R : CommAlgCat.{u} k) :
    LoopChain.between ((groundPairAt g i).obj R) 0 1 =
      (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H (![g, g⁻¹] i) := by
  let φ : LoopGroup k H k →* LoopGroup k H R :=
    (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H
  fin_cases i
  · change (φ 1)⁻¹ * φ g = φ g
    rw [map_one, inv_one, one_mul]
  · change (φ g)⁻¹ * φ 1 = φ g⁻¹
    rw [map_one, mul_one, map_inv]

variable {ρ : MatrixRealisation k H} {n : ℕ} {g i} (h : OneLabel.HasLevel ρ n (![g, g⁻¹] i))

include h in
/-- Its level. -/
theorem ofLevel_groundPairAt (R : CommAlgCat.{u} k) :
    ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ n 0 1
      ((groundPairAt g i).obj R) := by
  have h' := h.map (Algebra.ofId k R)
  exact (congrArg (OneLabel.HasLevel ρ n) ((between_groundPairAt g i R).trans
    (DiscChange.loops_ofUnit_one _ _))).mpr h'

variable [IsAlgClosed k] [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP) {V : ρ.SatakeCategory P}

/-- **The value of the crystal of a Satake object at a pair of loops** is that of a member. -/
theorem nonempty_groundPairAt_iso (hV : LevelFunctors.start V ≤ n) :
    Nonempty ((crystalPullback (groundPairAt g i)).obj ((satakeCrystal L).obj V) ≅
      (crystalPullback ((toGround k).comp (ofFunctorMap (coyonedaEquiv.symm (loopPointOver h) :
        coyoneda.obj (op (CommAlgCat.of k k)) ⟶
          (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient n k))))).obj
            ((L.crystal n).obj ⟨_, LevelFunctors.mem hV⟩)) := by
  have hF (R) := ofLevel_groundPairAt h R
  refine L.nonempty_pullback_iso_window (F := groundPairAt g i) hF hV
    (comp_windowAtlas_eq hF (fun (R : CommAlgCat.{u} k) => ?_) fun {R S} f => ?_)
  · exact mk_eq_mk_loopPointOver (map_loopPointOver h (CommAlgCat.ofHom (Algebra.ofId k R))) (hF R)
      (between_groundPairAt g i R).symm
  · refine jet_arc_eq_one (φ := f) rfl (map_one _) ((map_one _).trans ?_)
    have key {G : Type u} [Group G] {a b : G} (h : a = b) : 1 = b⁻¹ * 1 * a := by
      rw [h, mul_one, inv_mul_cancel]
    have key (g : LoopGroup k H k) := key
      ((LoopFamily.ofGround g).loops_loop (Z := ClassicalPrestack.base k) f)
    fin_cases i
    · exact key 1
    · exact key g

/-- **The value at `1` of the kernel with one point fixed.** -/
theorem nonempty_loopValue_pullback_groundPair_iso (g : LoopGroup k H k) (i : Fin 2) :
    Nonempty (loopValue ((colourPullback (deRhamMap (groundPair g i))).obj (satakeKernel L V)) 1 ≅
      (toSheafColours _).obj ((crystalPullback (groundPairAt g i)).obj
        ((satakeCrystal L).obj V))) := by
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
  rw [loopValue, satakeKernel, Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback,
    Tori.toSkeleton_colourPullback, ← OneLabel.pullbackClass_deRhamMap_comp,
    ← OneLabel.pullbackClass_deRhamMap_comp, ← Tori.toSkeleton_colourPullback]
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨((toSheafColoursIso (deRhamMap (groundPairAt g i))).app ((satakeCrystal L).obj V)).symm⟩

end Pairs

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

/-- **The value at a rational point** of a crystal on a scheme that becomes a translate of the unit
on the spectrum of the ground field. -/
theorem nonempty_toGround_iso {k : Type u} [Field k] [CharZero k] {Y : Over (Spec (.of k))}
    (y : (algSpec (.of k)).obj (op (.of k k)) ⟶ Y) {M : Crystals (schemePrestack Y)} {m : ℤ}
    (e : (hoPull ((schemeDeRham k).map y)).obj M ≅ (unitObject (schemePrestack _).deRham)⟦m⟧) :
    Nonempty ((crystalPullback ((toGround k).comp (ofFunctorMap (coyonedaEquiv.symm y :
        coyoneda.obj (op (CommAlgCat.of k k)) ⟶ (Scheme.schemePoints (.of k)).obj Y)))).obj M ≅
      ((unitObject (ClassicalPrestack.base k).deRham)⟦m⟧ : StableHomotopy _)) := by
  let A := (toGround k).comp (ofFunctorMap (toSpectrumPoints (.of k k)))
  have h : (toGround k).comp (ofFunctorMap (coyonedaEquiv.symm y :
      coyoneda.obj (op (CommAlgCat.of k k)) ⟶ (Scheme.schemePoints (.of k)).obj Y)) =
      A.comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map y)) :=
    congrArg (fun β => (toGround k).comp (ofFunctorMap β)) (coyonedaEquiv_symm_eq y)
  rw [h, crystalPullback_comp]
  obtain ⟨e'⟩ := nonempty_hoPull_unitObject_shift (deRhamMap A) m
  exact ⟨(crystalPullback A).mapIso e ≪≫ e'⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) {κ : X →+ ℤ} (hκ : P.IsDominant κ)
  {V : ρ.SatakeCategory P} (hV : ρ.IsIntersectionCohomologySystem P κ V) {g : LoopGroup k H k}
  {i : Fin 2} (hg : loopQuotientPoint k H (CommAlgCat.of k k) (![g, g⁻¹] i) ∈ P.arcOrbit κ)

include hH hE hloc hpull hE₀ hρ hLE hκ hV hg

/-- **The crystal of intersection cohomology at a pair of loops** in the open orbit. -/
theorem nonempty_groundPairAt_unitObject_iso :
    Nonempty ((crystalPullback (groundPairAt g i)).obj ((satakeCrystal L).obj V) ≅
      ((unitObject (ClassicalPrestack.base k).deRham)⟦-(κ P.twoRho)⟧ : StableHomotopy _)) := by
  obtain ⟨m, hm⟩ := hV
  obtain ⟨n₀, hn₀⟩ := exists_hasLevel ρ (![g, g⁻¹] i)
  obtain ⟨n, hn, hmn, hs⟩ : ∃ n, n₀ ≤ n ∧ m ≤ n ∧ LevelFunctors.start V ≤ n :=
    ⟨max n₀ (max m (LevelFunctors.start V)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have h : OneLabel.HasLevel ρ n (![g, g⁻¹] i) := hn₀ n hn
  obtain ⟨M, hM, ⟨e⟩⟩ : ∃ M : DModule (ambientSmooth ρ n).obj,
      ρ.IsIntersectionCohomology P n κ M.obj ∧
      Nonempty ((crystalPullback (groundPairAt g i)).obj ((satakeCrystal L).obj V) ≅
        (crystalPullback ((toGround k).comp (ofFunctorMap (coyonedaEquiv.symm (loopPointOver h) :
          coyoneda.obj (op (CommAlgCat.of k k)) ⟶
            (Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient n k))))).obj
              ((E (ambientSmooth ρ n)).obj ((singleFunctor _ (levelDegree ρ n)).obj M))) := by
    obtain ⟨e⟩ := nonempty_groundPairAt_iso h L hs
    rw [crystal_obj_eq hLE] at e
    refine ⟨_, ?_, ⟨e⟩⟩
    exact hm n hmn
  have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op (.of k k))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of k)))
  obtain ⟨e'⟩ := nonempty_hoPull_intersectionCohomology_iso hH hE hloc hpull hE₀ hρ hκ
    hM (S := (algSpec (.of k)).obj (op (.of k k))) (loopPointOver h) (by
      rintro _ ⟨p, rfl⟩
      obtain rfl : p = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
      have hb := OneLabel.hasLevel_iff_isBounded.1 h
      have e := windowPoint_eq_loopPoint h
      exact congr($e (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P n κ).mpr
        ((ρ.schubertCell_inter_closedPoints hH P hκ).superset
          ((ρ.loopClosedPoint_mem_levelPoints hH P hb).2 hg)).1)
  obtain ⟨e''⟩ := nonempty_toGround_iso _ e'
  exact ⟨e ≪≫ e''⟩

end SatakeTheory.MainEquivalence

end
