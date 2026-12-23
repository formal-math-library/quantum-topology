import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.LoopFamilies.NodeTransport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ChartedChain
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal

/-!
# Charts of chains of modifications at one point

Over an operation with one label every chain has a coordinate and frames of its bundles after
smooth maps of algebras that cover the spectrum.  So crystals on the chains are those on the chains
with a chart, and a choice of charts makes these families of loops.

## Main definitions and results

* `SatakeTheory.OneLabel.chainsOver ρ`: the prestack of chains over an operation.
* `SatakeTheory.OneLabel.chartedChains c`: those with a chart.
* `SatakeTheory.OneLabel.isEquivalence_chartedInclusion`: they have the same crystals.
* `SatakeTheory.OneLabel.toCharted c`: the choice of charts.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies LanglandsTheory.Hecke
  DerivedGeometry
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)

namespace SatakeTheory.OneLabel

section Chain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- A function generates the ideal of the points on the disc. -/
def HasCoordinate (C : ChainPoint.{u, w} X (hopfGroup k H)) : Prop :=
  ∃ a, graphsFunctionsIdeal (wholeDisc C) = Ideal.span {a}

/-- The bundle at a node has a section. -/
def HasFrame (C : ChainPoint.{u, w} X (hopfGroup k H)) (n : ChainNode C.operation) : Prop :=
  ∃ s : Disc C n ⟶ (C.torsor n).tot, s ≫ (C.torsor n).proj = 𝟙 _

theorem HasFrame.map {C D : ChainPoint.{u, w} X (hopfGroup k H)} (f : C ⟶ D)
    {n : ChainNode C.operation} {m : ChainNode D.operation}
    (h : n ≤ m.lift (ChainPoint.Hom.operation f)) (hn : HasFrame C n) : HasFrame D m :=
  ⟨imageSection f h hn.choose hn.choose_spec, imageSection_proj f⟩

/-- With one label the disc is that of one point. -/
theorem card_points_of_subsingleton (C : ChainPoint.{u, w} X (hopfGroup k H))
    [Subsingleton (Label C.operation)] : (wholeDisc C).points.card = 1 := by
  refine Finset.card_eq_one.2 ⟨C.points 0, Finset.ext fun q => ?_⟩
  refine (ChainNode.mem_pointsAt _).trans (Iff.trans ⟨?_, fun h => ⟨0, trivial, h.symm⟩⟩
    Finset.mem_singleton.symm)
  rintro ⟨i, -, rfl⟩
  rw [Subsingleton.elim i 0]

variable (k H X) in
/-- The prestack of chains over an operation. -/
abbrev chainsOver (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor ρ

end Chain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}}

theorem card_points [Subsingleton (Label ρ)] (b : (chainsOver k H X ρ).obj) :
    (wholeDisc b.1).points.card = 1 := by
  have : Subsingleton (Label b.1.operation) := by
    rw [show b.1.operation = ρ from b.2]
    infer_instance
  exact card_points_of_subsingleton b.1

theorem HasCoordinate.map [IsAlgClosed k] [Subsingleton (Label ρ)]
    {b b' : (chainsOver k H X ρ).obj} (f : b ⟶ b') (h : HasCoordinate b.1) :
    HasCoordinate b'.1 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(functionsFunctor.map (wholeDiscHom f.1)).hom a, ?_⟩
  rw [← map_graphsFunctionsIdeal (wholeDiscHom f.1) (card_points b) (card_points b'), ha,
    Ideal.map_span, Set.image_singleton]
  rfl

/-- **A coordinate exists locally.** -/
theorem holdsSmoothLocally_hasCoordinate [IsAlgClosed k] [Subsingleton (Label ρ)] :
    HoldsSmoothLocally (X := chainsOver k H X ρ) fun b => HasCoordinate b.1 := fun b p => by
  let q : PrimeSpectrum b.1.algebra := p
  have := q.isPrime
  obtain ⟨g, hg, a, ha⟩ := exists_coordinate (wholeDisc_punctured b.1) (card_points b) q.asIdeal
  let ι : b.1.algebra ⟶ CommAlgCat.of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k b.1.algebra _)
  have hq : q ∈ Set.range (PrimeSpectrum.comap ι.hom.toRingHom) := by
    rw [show ι.hom.toRingHom = algebraMap b.1.algebra (Localization.Away g) from rfl,
      PrimeSpectrum.localization_away_comap_range _ g]
    exact hg
  have hι : ι.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away g)
  obtain ⟨r, hr⟩ := hq
  obtain ⟨y, m, e, he, hm, hp⟩ := exists_smooth_map (X := chainsOver k H X ρ) b ι hι r
  refine ⟨y, m, ⟨_, ha _ (wholeDiscHom m.1) (wholeDisc_punctured _) (card_points y) ?_⟩, hm, ?_⟩
  · have hg' : IsUnit (ι.hom g) := IsLocalization.Away.algebraMap_isUnit g
    exact (congrArg (fun f => f.hom g) he) ▸ hg'.map (eqToHom e).hom
  · change q ∈ _
    rw [← hr]
    exact hp

/-- A cut of the operation at a chain over it. -/
abbrev cutAt (c : ChainNode ρ) (b : (chainsOver k H X ρ).obj) : ChainNode b.1.operation :=
  nodeAt (show ρ = b.1.operation from b.2.symm) c

theorem lift_cutAt (c : ChainNode ρ) {b b' : (chainsOver k H X ρ).obj} (f : b ⟶ b') :
    (aroundAll (cutAt c b') ∅).lift (ChainPoint.Hom.operation f.1) = aroundAll (cutAt c b) ∅ := by
  rw [← lift_nodeAt (show b.1.operation = b'.1.operation from b.2.trans b'.2.symm)
    (chainFibre_hom_operation f) (cutAt c b), nodeAt_nodeAt]

/-- **Frames exist locally.** -/
theorem holdsSmoothLocally_hasFrame [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (c : ChainNode ρ) : HoldsSmoothLocally (X := chainsOver k H X ρ)
      fun b => HasFrame b.1 (aroundAll (cutAt c b) ∅) := fun b p => by
  have hn : ∀ y : (chainsOver k H X ρ).obj,
      ((aroundAll (cutAt c y) ∅).disc y.1.points).punctured = ∅ := fun y =>
    wholeDisc_punctured y.1
  obtain ⟨W, ι, hι, hW, hsec⟩ := exists_section_after_smooth_cover
    ((aroundAll (cutAt c b) ∅).disc b.1.points) (hn b) (b.1.torsor (aroundAll (cutAt c b) ∅))
  obtain ⟨r, hr⟩ := hW p
  obtain ⟨y, m, e, he, hm, hp⟩ := exists_smooth_map (X := chainsOver k H X ρ) b ι hι r
  have h := (lift_cutAt c m).ge
  obtain ⟨s, hs⟩ := hsec _ (imageHom m.1 h) (hn y) (eqToHom e) (he.symm.trans
    (imageHom_map m.1 h).symm)
  refine ⟨y, m, ⟨(imageOver m.1 h).isPullback.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm),
    (imageOver m.1 h).isPullback.lift_snd _ _ _⟩, hm, ?_⟩
  change (show PrimeSpectrum b.1.algebra from p) ∈ _
  rw [← hr]
  exact hp

variable {I : Type v} (c : I → ChainNode ρ)

variable (k H X) in
/-- A coordinate and frames at the cuts exist. -/
def isCharted : ObjectProperty (chainsOver k H X ρ).obj := fun b =>
  HasCoordinate b.1 ∧ ∀ i, HasFrame b.1 (aroundAll (cutAt (c i) b) ∅)

variable [IsAlgClosed k] [Subsingleton (Label ρ)]

theorem isCharted_of_hom {b b' : (chainsOver k H X ρ).obj} (f : b ⟶ b') (h : isCharted k H X c b) :
    isCharted k H X c b' :=
  ⟨h.1.map f, fun i => (h.2 i).map f.1 (lift_cutAt (c i) f).ge⟩

variable (k H X) in
/-- The chains over an operation with one label that have a coordinate and frames at some cuts. -/
abbrev chartedChains : ClassicalPrestack k :=
  restrictPoints (chainsOver k H X ρ) (isCharted k H X c) (isCharted_of_hom c)

variable (k H X) in
/-- **Crystals on chains at one point are those on the chains with a chart.** -/
theorem isEquivalence_chartedInclusion [CharZero k] [Algebra.FiniteType k H] [Finite I] :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback
      (restrictPointsι (chainsOver k H X ρ) (isCharted k H X c) (isCharted_of_hom c))) :=
  isEquivalence_dmodPullback_restrictPointsι _ <|
    holdsSmoothLocally_hasCoordinate.inf (fun f h => h.map f) <|
      .forall (fun i => holdsSmoothLocally_hasFrame (c i))
        fun i _ _ f h => h.map f.1 (lift_cutAt (c i) f).ge

/-- A chosen chart of a chain. -/
def chosenChart [Nonempty I] (h : (colour ρ).isHecke = true) (b : (chartedChains k H X c).obj) :
    ChartedChain.{u, v, u + 1} X H I where
  chain := b.obj.1
  isHecke := isHecke_of_eq b.obj.2 h
  card_points := card_points b.obj
  cut i := cutAt (c i) b.obj
  coordinate := b.property.1.choose
  span_coordinate := b.property.1.choose_spec
  frame i := (b.property.2 i).choose
  frame_proj i := (b.property.2 i).choose_spec
  outer := sectionAt (le_topNode _ _ ∅) _ (b.property.2 (Classical.arbitrary I)).choose_spec
  outer_proj := sectionAt_proj _ _ _

/-- **The choice of charts.** -/
def toCharted [Nonempty I] (h : (colour ρ).isHecke = true) :
    (chartedChains k H X c).obj ⥤ ChartedChain.{u, v, u + 1} X H I where
  obj := chosenChart c h
  map f := ⟨f.hom.1, fun i => (lift_cutAt (c i) f.hom).ge,
    (lift_topNode _ (chainFibre_hom_operation f.hom) _ _).ge⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end SatakeTheory.OneLabel
