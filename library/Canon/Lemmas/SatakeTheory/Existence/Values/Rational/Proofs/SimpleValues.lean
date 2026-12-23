import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules
import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.PointValues
import Canon.Lemmas.SatakeTheory.PointWindow.OrbitWindows

/-!
# The half-twisted crystal of an intersection cohomology module

The half-twisted crystal over one label of the system of the intersection cohomology modules of a
dominant cocharacter restricts to the simple crystal of this weight on the affine Grassmannian at
every rational point.

## Main results

* `SatakeTheory.isSimplePerverse_of_iso_systemCrystal`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The inclusion of the charted points at a rational point. -/
@[reducible] def chartedPointsι : (chartedFibre 𝒜 F x hH).toBasedCategory ⥤ᵇ
    (grassmannianGerbeAt (H := H) x).toBasedCategory :=
  restrictPointsι (grassmannianGerbeAt (H := H) x) (isChartedAt 𝒜 F x) (isChartedAt.map hH)

/-- Points have charts with spinors smooth locally. -/
theorem liftsSmoothLocally_chartedPointsι : LiftsSmoothLocally (chartedPointsι hH 𝒜 F x) :=
  fun a _ p =>
    have ⟨b, m, hb, hm⟩ := holdsSmoothLocally_isChartedAt hH a p
    ⟨⟨b, hb⟩, m, hm⟩

/-- Charted points with finite rational fibres have such fibres among all points. -/
theorem hasFiniteRationalFibres_chartedPointsι {a : (chartedFibre 𝒜 F x hH).obj}
    (ha : HasFiniteRationalFibres _ a) :
    HasFiniteRationalFibres _ ((chartedPointsι hH 𝒜 F x).obj a) :=
  hasFiniteRationalFibres_obj _ (fun _ _ _ h => h.map
    (isChartedAt 𝒜 F x).fullyFaithfulι.preimageIso) ha

variable {x} (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- Pullback of crystals to the charted points. -/
theorem crystalPullback_chartedRooted (C : Crystals (localFibre hL (identity (heckeColour 0)))) :
    (crystalPullback (chartedRooted hH 𝒜 F hL x)).obj C =
      (hoPullback (chartedPointsι hH 𝒜 F x)).obj ((crystalPullback
        ((grassmannianGerbeAt.inclusion x).comp (grassmannianRooted hL 0))).obj C) := by
  have h : chartedRooted hH 𝒜 F hL x = (chartedPointsι hH 𝒜 F x).comp
    ((grassmannianGerbeAt.inclusion x).comp (grassmannianRooted hL 0)) := BasedFunctor.comp_assoc ..
  rw [h]
  exact Functor.congr_obj (crystalPullback_comp (chartedPointsι hH 𝒜 F x) _) C

variable [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {σ : MatrixRealisation k H} {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) {N : ℕ}

section Orbits

variable (c : ((chartedClass hH 𝒜 F ht).levelPart σ N).obj)

include hμ

/-- Rational points with a window in the Schubert variety lie in the closure of the orbit. -/
theorem mem_orbitClosurePoints_of_window (hN : σ.IsBounded N (P.loopPoint μ))
    (e : (grassmannianGerbeAt (H := H) x).p.obj c.obj.obj ≅ CommAlgCat.of k k)
    (h : ¬ Set.range (((chartedClass hH 𝒜 F ht).window σ N).obj c).2.left ⊆
      (σ.schubertVariety P N μ)ᶜ) : c.obj.obj ∈ pointsOver x (orbitClosurePoints P x μ) := by
  let a : (levelFibre ht σ N).obj := ⟨c.obj.obj, c.property⟩
  obtain ⟨g, -, hr, -⟩ := exists_range_fibreWindow_eq P ht a e
  refine (mem_orbitClosurePoints_iff P ht hH hμ a e hN).2 ?_
  rw [hr, Set.singleton_subset_iff]
  by_contra h'
  exact h (hr.trans_subset (Set.singleton_subset_iff.2 h'))

attribute [local instance] zariskiTopologyPoints in
/-- Rational points off the orbit in its closure have a window in the boundary. -/
theorem not_range_window_subset {b : (grassmannianGerbeAt (H := H) x).obj}
    (hb : b ∈ pointsOver x (orbitClosurePoints P x μ \ orbitPoints P x μ))
    (e : (grassmannianGerbeAt (H := H) x).p.obj b ≅ CommAlgCat.of k k) (j : c.obj.obj ≅ b) :
    ¬ Set.range (((chartedClass hH 𝒜 F ht).window σ N).obj c).2.left ⊆
      (closure (σ.levelPoints N (closure (P.arcOrbit μ) \ P.arcOrbit μ)))ᶜ := fun h => by
  let a : (levelFibre ht σ N).obj := ⟨c.obj.obj, c.property⟩
  let e' : (levelFibre ht σ N).p.obj a ≅ CommAlgCat.of k k :=
    (grassmannianGerbeAt (H := H) x).p.mapIso j ≪≫ e
  have ha (l : Λ →+ ℤ) := mem_orbitPoints_iff_of_iso P ht j e l
  obtain ⟨g, -, hr, -⟩ := exists_range_fibreWindow_eq P ht a e'
  have hs := range_fibreWindow_subset_boundary P ht hH hμ a e' (by
    simp only [pointsOver_sdiff, Set.mem_sdiff, mem_pointsOver_orbitClosurePoints] at hb ⊢
    simpa only [← ha] using hb)
  rw [hr, Set.singleton_subset_iff] at hs
  exact h (hr.symm.subset (Set.mem_singleton _)) hs

end Orbits

variable (hσ : IsSelfDual σ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
  {hQ : ∀ N M, σ.IsSatakeModule P N M → σ.IsSatakeModule P (N + 1)
    ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals σ hQ} (hLE : L.crystal = levelCrystal σ P E) {A : σ.SatakeCategory P}

omit [IsAlgClosed k] in
/-- A window whose scheme has another name. -/
private theorem isCounterpart_of_eq {Z : ClassicalPrestack k} {β : Z.baseCenter}
    {W : SchemeWindow Z β} {Y : (smoothSeparatedFiniteType k).FullSubcategory} (hY : Y = W.scheme)
    {R : W.source.toBasedCategory ⥤ᵇ (CrystalPoint.schemePrestack Y.obj).toBasedCategory}
    (hR : HEq R W.toScheme) {d : ℕ} (hd : d = W.dim) {C : Type*} [Category* C]
    {ι : C ⥤ DModule Y.obj} {K : C ⥤ HoCrystals (CrystalPoint.schemePrestack Y.obj)}
    (hK : K = ι ⋙ DerivedCategory.singleFunctor _ d ⋙ E Y) {M : C} {G : HoCrystals Z}
    (i : Nonempty ((hoPullback W.toPoints).obj G ≅ (hoPullback R).obj (K.obj M)))
    {M' : DModule W.scheme.obj} (hM : HEq (ι.obj M) M') :
    IsCounterpart (hoPullback W.toPoints) (E W.scheme ⋙ hoPullback W.toScheme) W.dim M' G := by
  subst hY hd hK
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hM
  exact ⟨i⟩

set_option linter.unusedSectionVars false in
include hLE in
/-- **The D-modules at the windows** of the crystal of a system are its members. -/
private theorem isCounterpart_pointWindow (hN : LevelFunctors.start A ≤ N)
    {W : SchemeWindow (chartedFibre 𝒜 F x hH) _} (hW : W = pointWindow hH P 𝒜 F ht hσ N)
    {M : DModule W.scheme.obj} (hM : HEq ((ObjectProperty.ιOfLE (isSatakeModule_le σ P N)).obj
      ⟨_, LevelFunctors.mem hN⟩) M) :
    IsCounterpart (hoPullback W.toPoints) (E W.scheme ⋙ hoPullback W.toScheme) W.dim M
      ((crystalPullback (chartedRooted hH 𝒜 F hL x)).obj
        (systemCrystal hH 𝒜 F hL L (R := k) A)) := by
  subst hW
  have e := nonempty_pointWindow_iso hH P 𝒜 F hL ht hσ L (R := k) hN
  rw [hLE] at e
  exact isCounterpart_of_eq (W := pointWindow hH P 𝒜 F ht hσ N) (Y := ambientSmooth σ N) rfl HEq.rfl
    (d := levelDegree σ N) rfl (levelCrystal_eq σ P E N) e hM

set_option linter.unusedSectionVars false in
include hσ hLE hμ in
/-- **The restriction of the crystal of a system of intersection cohomology modules** to the affine
Grassmannian at a rational point. -/
theorem isSimplePerverse_of_iso_systemCrystal (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (hA : σ.IsIntersectionCohomologySystem P μ A)
    {G : (Prestack.QCoh (grassmannianGerbeAt (H := H) x).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj G ≅ (crystalPullback ((grassmannianGerbeAt.inclusion x).comp
      (grassmannianRooted hL 0))).obj (systemCrystal hH 𝒜 F hL L (R := k) A)) :
    IsSimplePerverse _ G ∧ IsSupportedIn _ G (pointsOver x (orbitClosurePoints P x μ)) ∧
      ¬ IsSupportedIn _ G (pointsOver x (orbitClosurePoints P x μ \ orbitPoints P x μ)) := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  obtain ⟨t, ht⟩ := LoopFamilies.exists_uniformizer (ratPoint x)
  obtain ⟨m, hm⟩ := hA
  let N₀ := max (LevelFunctors.start A) m
  have hN (i : {N // N₀ ≤ N}) : LevelFunctors.start A ≤ i.1 := (le_max_left _ _).trans i.2
  have hIC (i : {N // N₀ ≤ N}) := hm i.1 ((le_max_right _ _).trans i.2)
  let V (i : {N // N₀ ≤ N}) := pointWindow hH P 𝒜 F ht hσ i.1
  let M (i : {N // N₀ ≤ N}) : DModule (V i).scheme.obj :=
    (ObjectProperty.ιOfLE (isSatakeModule_le σ P i.1)).obj ⟨_, LevelFunctors.mem (hN i)⟩
  let Φ := chartedPointsι hH 𝒜 F x
  have eG := (hoPullback Φ).mapIso e ≪≫ eqToIso (crystalPullback_chartedRooted hH 𝒜 F hL _).symm
  have he (i : {N // N₀ ≤ N}) := (isCounterpart_pointWindow hH 𝒜 F hL P ht hσ hLE (hN i)
    (W := V i) rfl (M := M i) HEq.rfl).of_iso eG.symm
  have hs (i : {N // N₀ ≤ N}) : Simple (M i) := simple_intersectionCohomology hH P σ hμ (hIC i)
  have hoff (i : {N // N₀ ≤ N}) := dModulesOff_intersectionCohomology hH P σ hμ (M := M i) (hIC i)
  have hM (i : {N // N₀ ≤ N}) : dModulesOff (V i).scheme (V i).compl (M i) := fun W hW hWU =>
    hoff i W hW (hWU.trans (Set.compl_subset_compl.2 (closure_mono
      (Set.image_mono fun _ (hg : _ ∧ _) => ⟨hg.1, trivial⟩))))
  have hΦ := liftsSmoothLocally_chartedPointsι hH 𝒜 F x
  have hfin (a : (chartedFibre 𝒜 F x hH).obj) := hasFiniteRationalFibres_chartedPointsι hH 𝒜 F x
    (a := a)
  have hV : AreExhausting V := areExhausting_pointWindow hH P 𝒜 F ht hσ N₀
  have hE' (i : {N // N₀ ≤ N}) := hE (V i).scheme
  let i₀ : {N // N₀ ≤ N} := ⟨N₀, le_rfl⟩
  have : Nonempty {N // N₀ ≤ N} := ⟨i₀⟩
  refine ⟨isSimplePerverse_of_schemeWindows hΦ hfin hV hE' hM he
      (isEquivalence_chartedFibre hH) (pointSign_mul_self x) ((map_mul _ _ _).symm.trans
        ((congrArg _ (pointSign_mul_self x)).trans (map_one _))) (fun _ => rfl) fun i =>
          (isClosedUnderIsomorphisms_negatedCrystalsOff _ _).of_iso eG.symm
            (negatedCrystalsOff_pointWindow hH P 𝒜 F hL ht hσ L (R := k) (hN i)),
    isSupportedIn_of_schemeWindows hΦ hV hE' hM he
      (fun i => ⟨(σ.schubertVariety P i.1 μ)ᶜ, isClosed_closure.isOpen_compl⟩) hoff
        fun i b ⟨j⟩ => mem_orbitClosurePoints_of_window hH 𝒜 F P ht hμ b.1 (hIC i).1 j,
    fun h => not_dModulesOff_boundary hH P σ hμ (hIC i₀)
      (dModulesOff_of_isSupportedIn hfin hE' hM he h i₀ _ fun b c hc ⟨j⟩ ⟨j'⟩ =>
        not_range_window_subset hH 𝒜 F P ht hμ b.1 hc j j')⟩

end SatakeTheory

end
