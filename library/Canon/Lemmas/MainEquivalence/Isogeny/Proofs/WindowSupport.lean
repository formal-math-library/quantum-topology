import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.MainEquivalence.Isogeny.MovingLoops
import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointVanishing
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenTwists

/-!
# Supports of crystals with the windows of a weight

A crystal of the Hecke action with the windows of a weight `κ` is, near each label, the intersection
cohomology of the closure of the orbit of `t^κ`.  So over algebraically closed fields it vanishes at
the chains of the points of the Beilinson–Drinfeld Grassmannian whose loops have a position outside
that closure.

## Main results

* `MainEquivalence.exists_arc_mul_constantLoop`: loops of a position are moved to the constant one.
* `MainEquivalence.vanishesAt_grassmannianChains`: vanishing at the points of constant loops.
* `MainEquivalence.vanishesAt_of_position`: vanishing at the points of another position.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClosedSupport (pointRange)
open LanglandsTheory (loopTranslation)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsSpectral
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.Tori (VanishesAt vanishesAt_obj_iff)

namespace MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section Loops

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}

/-- A loop of position `l` over a field is moved by an arc to one with the class of `t^l`. -/
theorem exists_arc_mul_constantLoop {R : CommAlgCat.{u} k} (e : R ≅ CommAlgCat.of k K)
    {g : LoopGroup k H R} {l : Λ →+ ℤ} {c d : ArcGroup k H K}
    (hc : (torsorGrassmannian (hopfGroup k H)).map e.hom (loopTorsorClass k H R g) =
      loopTorsorClass k H (CommAlgCat.of k K) (ArcGroup.toLoopGroup k H K c *
        loopTranslation T l K * ArcGroup.toLoopGroup k H K d)) :
    ∃ γ : ArcGroup k H R, loopTorsorClass k H R (ArcGroup.toLoopGroup k H R γ * g) =
      (torsorGrassmannian (hopfGroup k H)).map (CommAlgCat.ofHom (Algebra.ofId k R))
        (loopTorsorClass k H (CommAlgCat.of k k) (T.loopPoint l)) := by
  have he : Function.Injective ((torsorGrassmannian (hopfGroup k H)).map e.hom) :=
    ((torsorGrassmannian (hopfGroup k H)).mapIso e).toEquiv.injective
  have hγ : ArcGroup.toLoopGroup k H K c⁻¹ = pointsMap k H (LaurentSeries.mapCoeffAlgHom e.hom.hom)
      (ArcGroup.toLoopGroup k H R (pointsMap k H (PowerSeries.mapAlgHom e.inv.hom) c⁻¹)) := by
    refine Eq.trans ?_ congr($((arcGroupToLoopGroup k H).naturality e.hom) _)
    refine congrArg (ArcGroup.toLoopGroup k H K) ?_
    exact congr($(((arcGroupFunctor k H).mapIso e).inv_hom_id) c⁻¹).symm
  rw [OneLabel.map_loopTorsorClass, mul_assoc] at hc
  obtain ⟨a, ha⟩ := OneLabel.loopTorsorClass_eq_iff.1 hc
  refine ⟨pointsMap k H (PowerSeries.mapAlgHom e.inv.hom) c⁻¹, he ?_⟩
  rw [← Functor.map_comp_apply, OneLabel.map_loopTorsorClass,
    OneLabel.map_loopTorsorClass, map_mul, ← hγ]
  refine (OneLabel.loopTorsorClass_eq_iff.2 ⟨a, ?_⟩).trans
    (loopTorsorClass_mul k H (CommAlgCat.of k K) _ d)
  rw [mul_assoc, ha, map_inv, inv_mul_cancel_left,
    FurtherNotions.SchubertVariety.loopTranslation_eq_map, LoopGroup.map,
    mapAlgHom_eq_mapCoeffAlgHom, Subsingleton.elim (Algebra.ofId k K)]

end Loops

variable [IsAlgClosed K]

/-- A point over an algebraically closed field is reached from its smooth extensions. -/
theorem nonempty_hom_of_smooth {P : ClassicalPrestack k} {a b : P.obj} (m : a ⟶ b)
    (e : P.p.obj a ≅ CommAlgCat.of k K) (hm : (P.p.map m).hom.toRingHom.Smooth)
    [Nontrivial (P.p.obj b)] : Nonempty (b ⟶ a) := by
  obtain ⟨q, hq⟩ := exists_retraction_of_isAlgClosed e (P.p.map m) hm
  obtain ⟨χ, -, -⟩ := P.exists_factor m (𝟙 a) q ((P.p.map_id a).trans hq.symm)
  exact ⟨χ⟩

/-- A crystal vanishes at a point when it does over the maps out of the point. -/
theorem vanishesAt_iff_zeroOver [CharZero k] {W : ClassicalPrestack k} {M : Crystals W}
    {a : W.obj} : VanishesAt M a ↔ ZeroOver {b | Nonempty (a ⟶ b)} M := by
  refine ⟨fun h y ⟨f⟩ => zeroOver_of_isZero_crystalPullback h y ⟨⟨_, f⟩, rfl⟩, fun h =>
    (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y => ?_⟩
  exact zeroOver_crystalPullback (O' := Set.univ)
    (F := ClassicalPrestack.elementsProj W (coyoneda.obj (.op a))) (fun x _ => Nonempty.intro x.2)
      h y trivial

section Support

variable {H : Type u} [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} {N : ℕ}

/-- The point of the class of a constant loop avoids the closed sets that the loop avoids. -/
theorem range_classWindow_subset_compl [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (T : BorelTorus k H Λ)
    {R : CommAlgCat.{u} k} {c : (torsorGrassmannian (hopfGroup k H)).obj R}
    (hc : IsLoopClass σ N c) {g : LoopGroup k H k} (hN : OneLabel.HasLevel σ N g)
    (h : c = (torsorGrassmannian (hopfGroup k H)).map (CommAlgCat.ofHom (Algebra.ofId k R))
      (loopTorsorClass k H (CommAlgCat.of k k) g))
    {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hZ : IsClosed Z)
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∉ Z) :
    Set.range (classWindow hc).left ⊆ (closure (σ.levelPoints N Z))ᶜ := by
  subst h
  rintro _ ⟨p, rfl⟩ hp
  have hc₀ : IsLoopClass σ N (loopTorsorClass k H (CommAlgCat.of k k) g) := ⟨g, hN, rfl⟩
  have e : (classWindow hc).left p = σ.loopClosedPoint N g := by
    rw [← map_classWindow hc₀ (CommAlgCat.ofHom (Algebra.ofId k R))]
    refine (congrArg (classWindow hc₀).left (Subsingleton.elim (α := PrimeSpectrum k) _
      (IsLocalRing.closedPoint k))).trans ?_
    exact congr($((classWindow_left hc₀ hN rfl).trans (windowPoint_eq_loopPoint hN))
      (IsLocalRing.closedPoint k))
  refine hg ((σ.loopClosedPoint_mem_levelPoints hH T (hasLevel_iff_isBounded.1 hN)).1 ?_)
  rw [← σ.closure_levelPoints_inter_closedPoints_eq hH T hZ, ← e]
  exact ⟨hp, e ▸ σ.isClosed_loopClosedPoint _⟩

/-- The crystal of `IC_κ` vanishes off the closure of its orbit. -/
theorem zeroOver_of_isIntersectionCohomology
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y)) {κ : Λ →+ ℤ}
    {I : DModule (ambientSmooth σ N).obj} (hI : σ.IsIntersectionCohomology T N κ I.obj) (n : ℤ) :
    ZeroOver {x | pointRange x ⊆ (closure (σ.levelPoints N (closure (T.arcOrbit κ))))ᶜ}
      ((E (ambientSmooth σ N)).obj ((DerivedCategory.singleFunctor _ n).obj I)) := by
  let Y : TopologicalSpace.Closeds (σ.latticeAmbient N k).left :=
    .closure (σ.levelPoints N (closure (T.arcOrbit κ)))
  have h : IsZeroOn I.obj Y.compl := fun U hU => hI.2.2.1 U fun _ hx hxc => hU hx
    (closure_minimal (Set.sdiff_subset.trans
      (σ.schubertVariety_subset_closure_levelPoints T κ)) isClosed_closure hxc)
  exact fun y hy n => ((hE (ambientSmooth σ _)).vanishesOn_single (Iso.refl _) h).homologyVanishes
    hy n

end Support

variable {H : Type u} [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)

/-- **A point over an algebraically closed field comes from the window** of a level of its loop. -/
theorem exists_window_hom {a : (grassmannianGerbe k H X 0).obj} (ha : IsLabelIn V a.obj)
    (e : a.obj.point.chain.algebra ≅ CommAlgCat.of k K) {N : ℕ}
    (hN : IsLoopClass σ N (openClass hV hs ha)) :
    ∃ w : (openSchemeWindow hV hs hH 𝒜 F T hσ N).source.obj,
      Nonempty (a ⟶ ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.obj w).obj.obj) ∧
        Nonempty (((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.obj w).obj.obj ⟶ a) := by
  let A : (openGrassmannian H V).obj := ⟨a, ha⟩
  have hK : Nonempty (PrimeSpectrum ((openGrassmannian H V).p.obj A)) := by
    have : Nontrivial a.obj.point.chain.algebra := (CommAlgCat.algEquivOfIso e).toEquiv.nontrivial
    exact inferInstanceAs (Nonempty (PrimeSpectrum a.obj.point.chain.algebra))
  obtain ⟨p⟩ := hK
  obtain ⟨y, m, hy, hm, ⟨q, -⟩⟩ := holdsSmoothLocally_isChartedIn (𝒜 := 𝒜) (F := F) hH A p
  have : Nontrivial ((openGrassmannian H V).p.obj y) := q.nontrivial
  obtain ⟨χ⟩ := nonempty_hom_of_smooth m e hm
  let B : (chartedOpen V 𝒜 F hH).obj := ⟨A, isChartedIn.map hH χ hy⟩
  obtain ⟨w, m', hm', ⟨q', -⟩⟩ :=
    (openSchemeWindow hV hs hH 𝒜 F T hσ N).coversLocus_toPoints.exists_smooth B hN
      (isReduced_of_injective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1) p
  have : Nontrivial ((chartedOpen V 𝒜 F hH).p.obj
    ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.obj w)) := q'.nontrivial
  obtain ⟨χ'⟩ := nonempty_hom_of_smooth m' e hm'
  exact ⟨w, ⟨m'.hom.hom⟩, ⟨χ'.hom.hom⟩⟩

include hH T in
/-- The lattices of points of a level with the class of a constant loop avoid the closed sets that
the loop avoids. -/
theorem pointRange_openWindow_subset_compl {N : ℕ} {a : (grassmannianGerbe k H X 0).obj}
    (ha : IsLabelIn V a.obj) {g : LoopGroup k H k} (hN : OneLabel.HasLevel σ N g)
    (hc : openClass hV hs ha = (torsorGrassmannian (hopfGroup k H)).map
      (CommAlgCat.ofHom (Algebra.ofId k a.obj.point.chain.algebra))
        (loopTorsorClass k H (CommAlgCat.of k k) g))
    {Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hZ : IsClosed Z)
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∉ Z)
    {b : ((movingClass hV hs).levelPart σ N).obj} (m : a ⟶ b.obj.obj) :
    pointRange ((ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map prod.snd)).obj
      ((openWindow hV hs σ N).obj b)) ⊆ (closure (σ.levelPoints N Z))ᶜ := by
  have h : openPoint b ≫ prod.snd = classWindow b.property := prod.lift_snd _ _
  refine (congrArg (fun f : testScheme _ ⟶ σ.latticeAmbient N k => Set.range f.left) h).trans_subset
    (range_classWindow_subset_compl hH T b.property hN ?_ hZ hg)
  refine (openClass_hom hV hs ha b.obj.property m.hom).trans ?_
  rw [hc, ← Functor.map_comp_apply]
  exact congrArg (fun f => (torsorGrassmannian (hopfGroup k H)).map f _)
    (CommAlgCat.hom_ext (Subsingleton.elim _ _))

variable {hV hs hH 𝒜 F T hσ}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}

include hE in
theorem vanishesAt_grassmannianChains (hκ : T.IsDominant κ)
    (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {a : (grassmannianGerbe k H X 0).obj} (ha : IsLabelIn V a.obj)
    (e : a.obj.point.chain.algebra ≅ CommAlgCat.of k K) {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∉ closure (T.arcOrbit κ))
    (hc : openClass hV hs ha = (torsorGrassmannian (hopfGroup k H)).map
      (CommAlgCat.ofHom (Algebra.ofId k a.obj.point.chain.algebra))
        (loopTorsorClass k H (CommAlgCat.of k k) g)) :
    VanishesAt J ((LocalHecke.grassmannianChains hL 0).obj a) := by
  obtain ⟨N₁, hN₁⟩ := exists_hasLevel σ g
  obtain ⟨N₂, hN₂⟩ := exists_hasLevel σ (T.loopPoint κ)
  obtain ⟨N, hN₁', hN₂'⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N := ⟨max N₁ N₂, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hM⟩ := σ.exists_isIntersectionCohomology hH T hκ
    (hasLevel_iff_isBounded.1 (hN₂ N hN₂'))
  have hgN : IsLoopClass σ N (loopTorsorClass k H (CommAlgCat.of k k) g) := ⟨g, hN₁ N hN₁', rfl⟩
  let I : DModule (ambientSmooth σ N).obj := ⟨M, isSatakeModule_le σ T N _
    (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hH T σ hκ hM)⟩
  obtain ⟨i⟩ := hJ.nonempty_iso (I := I) hM
  obtain ⟨w, ⟨m⟩, ⟨χ⟩⟩ := exists_window_hom hV hs hH 𝒜 F T hσ ha e (N := N) (hc ▸ hgN.map _)
  have key : VanishesAt J ((windowChains hV hs hH 𝒜 F T hL hσ N).obj w) := by
    refine (vanishesAt_obj_iff (windowChains hV hs hH 𝒜 F T hL hσ N) w).1
      (IsZero.of_iso ?_ ((Prestack.sheafPullback _).mapIso i))
    refine (vanishesAt_obj_iff (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme w).2
      ((vanishesAt_obj_iff _ _).2 (vanishesAt_iff_zeroOver.2 ?_))
    intro y ⟨f⟩
    refine zeroOver_of_isIntersectionCohomology hE (I := I) hM _ y
      ((ClosedSupport.pointRange_subset f).trans ?_)
    exact pointRange_openWindow_subset_compl hV hs hH T ha (hN₁ N hN₁') hc isClosed_closure hg
      (b := (restrictedInclusion (isChartedIn.map hH) (movingClass hV hs).level_of_hom).obj w.1) m
  exact key.of_hom ((LocalHecke.grassmannianChains hL 0).map χ)

include hE in
/-- **Crystals with the windows of a weight vanish at the points** over algebraically closed fields
whose loops have another position. -/
theorem vanishesAt_of_position (hκ : T.IsDominant κ)
    (hJ : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {a : (grassmannianGerbe k H X 0).obj} (ha : IsLabelIn V a.obj)
    (e : a.obj.point.chain.algebra ≅ CommAlgCat.of k K) {l : Λ →+ ℤ}
    (hl : T.grassmannianPoint l ∉ closure (T.arcOrbit κ)) {c d : ArcGroup k H K}
    (hc : (torsorGrassmannian (hopfGroup k H)).map e.hom (openClass hV hs ha) =
      loopTorsorClass k H (CommAlgCat.of k K) (ArcGroup.toLoopGroup k H K c *
        loopTranslation T l K * ArcGroup.toLoopGroup k H K d)) :
    VanishesAt J ((LocalHecke.grassmannianChains hL 0).obj a) := by
  obtain ⟨t, ht⟩ := exists_lastSection_of_isAlgClosed e
  obtain ⟨g, hg, hγ⟩ := exists_openClass_movedBy hV hs ha ht
  obtain ⟨γ, h⟩ := exists_arc_mul_constantLoop e (hg ▸ hc)
  exact vanishesAt_grassmannianChains hE hκ hJ
    (a := ⟨movedBy hV hs ha γ, LanglandsTheory.Grassmannian.hasBaseChanges_point hH _⟩) ha e hl
    ((hγ γ).trans h)

end MainEquivalence

end
