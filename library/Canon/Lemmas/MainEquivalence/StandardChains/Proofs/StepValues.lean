import Canon.Lemmas.MainEquivalence.Hecke.Proofs.InvertibleOnOrbits
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WindowValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardJoins
import Canon.Lemmas.MainEquivalence.StandardChains.StandardMoves
import Canon.Lemmas.MainEquivalence.StandardChains.StepClasses

/-!
# The values of crystals with the windows of a weight at standard chains with one step

A crystal on the chains with one step may have the windows of the intersection cohomology of a
dominant cocharacter `κ`.  The class of a standard chain, or of a modification by `κ`, is that of
the loop `t^κ`, whose lattices lie in the open orbit of `κ`.  So the value of the crystal at such a
chain over a smooth algebra is, smooth locally, the structure sheaf in the degree `⟨2ρ, κ⟩`.

## Main results

* `MainEquivalence.range_classWindow_subset_schubertCell`: the lattices of `t^κ`.
* `MainEquivalence.exists_class_eq_shift_of_isCocharacterStep`: values at modifications by `κ`.
* `MainEquivalence.exists_class_eq_shift_of_isStandard`: values at standard chains.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory (loopTranslation)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass schemeDeRham structureSheaf
  underlyingPullback)
open LanglandsStatement.FactorisationOperation (identity Reaches Label)
open LanglandsSpectral
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.CoarseFunctor (unitObject)
open SSet (hoObj)

namespace MainEquivalence

/-- Maps from an affine scheme to a curve go locally to affine opens with coordinates. -/
theorem exists_smooth_le_preimage {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} (y : testScheme R ⟶ X)
    (p : PrimeSpectrum R) : ∃ (B : CommAlgCat.{u} k) (f : R ⟶ B) (q : PrimeSpectrum B)
      (V : X.left.Opens) (s : Γ(X.left, V)), f.hom.toRingHom.Smooth ∧
        PrimeSpectrum.comap f.hom.toRingHom q = p ∧ IsAffineOpen V ∧ IsCoordinate X.hom s ∧
          ⊤ ≤ (testHom f ≫ y).left ⁻¹ᵁ V := by
  obtain ⟨V, hp, hV, s, hs⟩ := exists_isCoordinate X.hom (y.left p)
  obtain ⟨r, hr, hr'⟩ : ∃ r : R, p ∈ PrimeSpectrum.basicOpen r ∧
      ∀ q ∈ PrimeSpectrum.basicOpen r, y.left q ∈ V := by
    obtain ⟨_, ⟨r, rfl⟩, hr, hr'⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ (y.left ⁻¹ᵁ V).1 from hp) (y.left ⁻¹ᵁ V).2
    exact ⟨r, hr, fun _ h => hr' h⟩
  have h := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  obtain ⟨q, hq⟩ := h.ge hr
  exact ⟨.of k (Localization.Away r), CommAlgCat.ofHom (IsScalarTower.toAlgHom k R _), q, V, s,
    RingHom.smooth_algebraMap.2 (.of_isLocalization_Away r), hq, hV, hs, fun a _ =>
      hr' _ (h.le ⟨a, rfl⟩)⟩

section Loops

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) (κ : Λ →+ ℤ) {σ : MatrixRealisation k H} {N : ℕ}

/-- The classes of the loops `t^κ` over all algebras. -/
theorem map_loopTorsorClass_loopTranslation {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (torsorGrassmannian (hopfGroup k H)).map f (loopTorsorClass k H R (loopTranslation T κ R)) =
      loopTorsorClass k H S (loopTranslation T κ S) := by
  rw [OneLabel.map_loopTorsorClass, LanglandsTheory.pointsMap_cocharacterUnitPoint]
  exact congrArg (fun v => loopTorsorClass k H S (LanglandsTheory.cocharacterUnitPoint T κ v))
    (Units.ext ((HahnSeries.map_single (f.hom : R →+* S).toAddMonoidHom.toZeroHom).trans
      (congrArg _ (map_one f.hom))))

/-- The classes of the loops `t^κ` come from that over the ground field. -/
theorem map_loopTorsorClass_loopPoint (R : CommAlgCat.{u} k) :
    (torsorGrassmannian (hopfGroup k H)).map (CommAlgCat.ofHom (Algebra.ofId k R))
        (loopTorsorClass k H (.of k k) (T.loopPoint κ)) =
      loopTorsorClass k H R (loopTranslation T κ R) := by
  rw [← FurtherNotions.SchubertVariety.loopTranslation_self]
  exact map_loopTorsorClass_loopTranslation T κ _

variable {T κ}

/-- The classes of the loops `t^κ` have the level of `t^κ`. -/
theorem isLoopClass_loopTranslation (hN : σ.IsBounded N (T.loopPoint κ)) (R : CommAlgCat.{u} k) :
    IsLoopClass σ N (loopTorsorClass k H R (loopTranslation T κ R)) :=
  map_loopTorsorClass_loopPoint T κ R ▸ IsLoopClass.map ⟨_, hasLevel_iff_isBounded.2 hN, rfl⟩ _

/-- **The lattices of the loop `t^κ`** lie in the orbit of `κ`. -/
theorem range_classWindow_subset_schubertCell [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (hκ : T.IsDominant κ) (hN : σ.IsBounded N (T.loopPoint κ))
    {R : CommAlgCat.{u} k} {c : (torsorGrassmannian (hopfGroup k H)).obj R}
    (hc : IsLoopClass σ N c) (h : c = loopTorsorClass k H R (loopTranslation T κ R)) :
    Set.range (classWindow hc).left ⊆ σ.schubertCell T N κ := by
  have hN' := hasLevel_iff_isBounded.2 hN
  have hc₀ : IsLoopClass σ N (loopTorsorClass k H (.of k k) (T.loopPoint κ)) := ⟨_, hN', rfl⟩
  obtain rfl := (map_loopTorsorClass_loopPoint T κ R).trans h.symm
  rintro _ ⟨p, rfl⟩
  have e : (classWindow hc).left p = σ.loopClosedPoint N (T.loopPoint κ) := by
    rw [← map_classWindow hc₀ (CommAlgCat.ofHom (Algebra.ofId k R))]
    refine (congrArg (classWindow hc₀).left (Subsingleton.elim (α := PrimeSpectrum k) _
      (IsLocalRing.closedPoint k))).trans ?_
    exact congr($((classWindow_left hc₀ hN' rfl).trans (windowPoint_eq_loopPoint hN'))
      (IsLocalRing.closedPoint k))
  rw [e]
  exact (FurtherNotions.SchubertVariety.loopPoint_mem_schubertCell hH T σ hκ hN (a := 1) (b := 1) (by
    rw [map_one, one_mul, mul_one, FurtherNotions.SchubertVariety.loopTranslation_self])).2

end Loops

section Values

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}

include hE hloc hpull hE₀ in
/-- **The value at a chain with one step and the class of `t^κ`** of a crystal with the windows of
`κ` is, smooth locally, the structure sheaf in the degree `⟨2ρ, κ⟩`. -/
theorem exists_class_eq_shift_of_openClass (hκ : T.IsDominant κ) {V : X.left.Opens}
    {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
    (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {w : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (hr : _root_.IsReduced w.1.chain.algebra) {f : _} {hf : _}
    {hA : IsLabelIn V (⟨w.1, w.2, f, hf⟩ : RootedGrassmannianPoint k H X 0)}
    (hc : openClass hV hs hA = loopTorsorClass k H w.1.chain.algebra (loopTranslation T κ _))
    (p : PrimeSpectrum ((localFibre hL _).p.obj w)) :
    ∃ (v : (localFibre hL (identity (heckeColour.{u} 0))).obj) (m : w ⟶ v),
      ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
      pullbackClass (deRhamMap (pointsTo v)) (sheafClass J.as.as) = sheafClass
        ((unitObject (affineBase ((localFibre hL _).p.obj v)).deRham)⟦-(κ T.twoRho)⟧).as.as := by
  let b : (openGrassmannian H V).obj :=
    ⟨⟨⟨w.1, w.2, f, hf⟩, LanglandsTheory.Grassmannian.hasBaseChanges_point hH _⟩, hA⟩
  obtain ⟨N, hN⟩ := σ.exists_isBounded (T.loopPoint κ)
  obtain ⟨M, hM⟩ := σ.exists_isIntersectionCohomology hH T hκ hN
  let I : DModule (ambientSmooth σ N).obj := ⟨M, isQuasicoherent_of_isHolonomic hM.2.1⟩
  obtain ⟨i⟩ := hJ.nonempty_iso (I := I) hM
  obtain ⟨b', m, ⟨hc', ⟨j⟩⟩, hm, hp⟩ := exists_hasWindowValue hV hs hL J _ hH 𝒜 F T hσ i (a := b)
    hr ((congrArg (IsLoopClass σ N) hc).mpr (isLoopClass_loopTranslation hN _)) p
  let v := openPointChain hL b'
  refine ⟨v, (LocalHecke.grassmannianChains hL 0).map m.hom, hm, hp, ?_⟩
  have hc₁ : (movingClass hV hs).cls b' = loopTorsorClass k H _ (loopTranslation T κ _) := by
    rw [← (movingClass hV hs).map_cls m]
    exact (congrArg _ hc).trans (map_loopTorsorClass_loopTranslation T κ _)
  have hr' : _root_.IsReduced ((openGrassmannian H V).p.obj b') := isReduced_of_smoothHom hm hr
  have : AlgebraicGeometry.IsReduced (testScheme ((openGrassmannian H V).p.obj b')).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of ((openGrassmannian H V).p.obj b'))))
  obtain ⟨l⟩ := nonempty_hoPull_intersectionCohomology_iso hH hE hloc hpull hE₀ hσ hκ (M := I) hM
    (classWindow hc') (range_classWindow_subset_schubertCell hH hκ hN hc' hc₁)
  obtain ⟨t⟩ := nonempty_colourPullback_pointsTo_iso v J
  obtain ⟨r⟩ := RK1.nonempty_iso_hoPullback_shift
    (deRhamMap (toSpec ((localFibre hL (identity (heckeColour.{u} 0))).p.obj v))) (-(κ T.twoRho))
  exact (Prestack.pullbackClass_sheafClass _ J.as.as).trans
    (Quotient.sound ⟨(toSheafColoursIso _).app J ≪≫ t ≪≫
      (toSheafColours _).mapIso ((OneLabel.crystalPullback (toSpec _)).mapIso (j ≪≫ l) ≪≫ r)⟩)

include hE hloc hpull hE₀ in
/-- **The value at a modification by `κ`** of a crystal with the windows of `κ` is, smooth locally,
the structure sheaf in the degree `⟨2ρ, κ⟩`. -/
theorem exists_class_eq_shift_of_isCocharacterStep (hκ : T.IsDominant κ) {V : X.left.Opens}
    {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {w : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (hw : IsCocharacterStep T κ V w.1.chain) [Algebra.Smooth k ((localFibre hL _).p.obj w)]
    (p : PrimeSpectrum ((localFibre hL _).p.obj w)) :
    ∃ (v : (localFibre hL (identity (heckeColour.{u} 0))).obj) (m : w ⟶ v),
      ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
      pullbackClass (deRhamMap (pointsTo v)) (sheafClass J.as.as) = sheafClass
        ((unitObject (affineBase ((localFibre hL _).p.obj v)).deRham)⟦-(κ T.twoRho)⟧).as.as := by
  obtain ⟨hl, h, s₀, hs₀, s₁, hs₁, f, u, hf, hu, hb⟩ := hw
  have hA : IsLabelIn V (⟨w.1, w.2, s₀, hs₀⟩ : RootedGrassmannianPoint k H X 0) := hl
  exact exists_class_eq_shift_of_openClass hH 𝒜 F hσ hE hloc hpull hE₀ hκ hJ
    (isReduced_of_smooth k ((localFibre hL _).p.obj w))
      (openClass_eq_of_isMove T κ hV hs hA hf hu hb) p

include hE hloc hpull hE₀ in
/-- **The value at a standard chain with one step** of a crystal with the windows of `κ` is, smooth
locally, the structure sheaf in the degree `⟨2ρ, κ⟩`. -/
theorem exists_class_eq_shift_of_isStandard (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {e : Fin (identity (heckeColour.{u} 0)).src.index.card →
      Label (identity (heckeColour.{u} 0)) → ℤ}
    {he : ∀ a j, e a j ≠ 0 → Reaches (identity (heckeColour.{u} 0)) a j} (he' : ∀ a j, e a j = 1)
    {w : (localFibre hL (identity (heckeColour.{u} 0))).obj} (hw : IsStandard hL T κ e he w)
    [Algebra.Smooth k ((localFibre hL _).p.obj w)] (p : PrimeSpectrum ((localFibre hL _).p.obj w)) :
    ∃ (v : (localFibre hL (identity (heckeColour.{u} 0))).obj) (m : w ⟶ v),
      ((localFibre hL _).p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap ((localFibre hL _).p.map m).hom.toRingHom) ∧
      pullbackClass (deRhamMap (pointsTo v)) (sheafClass J.as.as) = sheafClass
        ((unitObject (affineBase ((localFibre hL _).p.obj v)).deRham)⟦-(κ T.twoRho)⟧).as.as := by
  have hi : ∀ i j : Label w.1.chain.operation, i = j := by
    have h : w.1.chain.operation = identity (heckeColour.{u} 0) := w.2
    rw [h]
    exact fun i j => Subsingleton.elim (α := Fin 1) i j
  obtain ⟨B, f, q, V, s, hf, rfl, hV, hs, hl⟩ := exists_smooth_le_preimage (w.1.chain.points 0) p
  obtain ⟨w', m, e', hm', hm, q', hq'⟩ :=
    exists_smooth_map (X := localFibre hL (identity (heckeColour.{u} 0))) w f hf q
  have hl' (i) : ⊤ ≤ (w'.1.chain.points i).left ⁻¹ᵁ V := by
    have h : w'.1.chain.points i = testHom (eqToHom e') ≫ testHom f ≫ w.1.chain.points 0 :=
      ((RootedChainPoint.Hom.chain m.1).points_eq i).trans
        ((congrArg₂ (fun a b => testHom a ≫ w.1.chain.points b) hm' (hi _ 0)).trans
          ((congrArg (· ≫ _) (PuncturedDiscData.testHom_comp _ _)).trans (Category.assoc _ _ _)))
    exact h ▸ le_preimage_comp _ hl
  obtain ⟨R, x, hx, z, n, hn, hz⟩ := hw.of_hom m
  obtain ⟨s₀, hs₀, hA, hc⟩ := exists_frame_of_units hV hs rfl w'.2 hl' hz he' hn
  obtain ⟨v, m', hm₁, ⟨q'', rfl⟩, h⟩ := exists_class_eq_shift_of_openClass hH 𝒜 F hσ hE hloc hpull
    hE₀ hκ (hJ hV hs) (isReduced_of_smoothHom hm (isReduced_of_smooth k _)) hc q'
  refine ⟨v, m ≫ m', ?_, ⟨q'', Eq.trans ?_ hq'⟩, h⟩
  · rw [Functor.map_comp]
    exact hm.comp hm₁
  · rw [Functor.map_comp]
    rfl

end Values

end MainEquivalence

end
