import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChainSpinors
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart

/-!
# Charts with spinors exist locally

Every chain of modifications at one point has a chart with spinors after smooth maps of algebras
that cover the spectrum.

## Main results

* `SatakeTheory.exists_isSpinorChart_locally`: near a prime of the parameters.
* `SatakeTheory.holdsSmoothLocally_isSpinorChart`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory.LoopFamilies (nodeAt nodeAt_nodeAt isHecke_of_eq)
open LanglandsStatement.FactorisationOperation (colour Label)
open SatakeTheory.OneLabel

namespace SatakeTheory

section Local

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- Points have images where a parameter is inverted. -/
theorem exists_map_isUnit (x : X.obj) (p : PrimeSpectrum (X.p.obj x)) {g : X.p.obj x}
    (hg : g ∉ p.asIdeal) : ∃ (y : X.obj) (m : x ⟶ y), IsUnit ((X.p.map m).hom g) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) := by
  let ι : X.p.obj x ⟶ CommAlgCat.of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj x) _)
  have hι : ι.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away g)
  have hp : p ∈ Set.range (PrimeSpectrum.comap ι.hom.toRingHom) := by
    rw [show ι.hom.toRingHom = algebraMap (X.p.obj x) (Localization.Away g) from rfl,
      PrimeSpectrum.localization_away_comap_range _ g]
    exact hg
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨y, m, e, he, hm, hp⟩ := exists_smooth_map x ι hι r
  have hg' : IsUnit (ι.hom g) := IsLocalization.Away.algebraMap_isUnit g
  exact ⟨y, m, he ▸ hg'.map (eqToHom e).hom, hm, hp⟩

end Local

instance finite_chainNode (ρ : FactorisationOperation.{w}) : Finite (ChainNode ρ) :=
  .of_injective (fun n => (n.support, n.punctured, n.inputs)) fun _ _ h =>
    ChainNode.ext (congrArg Prod.fst h) (congrArg (·.2.1) h) (congrArg (·.2.2) h)

/-- The bundle around all points at the node of a morphism restricts to that of the image. -/
theorem around_lift_le {ρ ρ' : FactorisationOperation.{w}} (o : ρ ⟶ ρ') (m : ChainNode ρ') :
    (m.lift o).around Set.univ ≤ (m.around Set.univ).lift o :=
  ⟨Set.subset_univ _, fun _ h => h.elim, fun _ h => absurd Iff.rfl h⟩

theorem subsingleton_label {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {ρ : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)] (b : (chainsOver k H X ρ).obj) :
    Subsingleton (Label b.1.operation) := by
  rw [show b.1.operation = ρ from b.2]
  infer_instance

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  (F : AdjointForm k H)
include hH

/-- Near a prime of the parameters a chart has spinors, over all chains at one point that come from
the given one and invert one parameter. -/
theorem exists_isSpinorChart_locally {A : ChainPoint.{u, w} X (hopfGroup k H)}
    [Subsingleton (Label A.operation)] (hA : (colour A.operation).isHecke = true) {i : 𝒜.Chart}
    (hi : 𝒜.mem i (wholeDisc A)) (hs : ∀ n : ChainNode A.operation, HasFrame A (n.around Set.univ))
    (p : Ideal A.algebra) [p.IsPrime] :
    ∃ g ∉ p, ∀ {B : ChainPoint.{u, w} X (hopfGroup k H)} (f : A ⟶ B)
      [Subsingleton (Label B.operation)], (colour B.operation).isHecke = true →
      IsUnit ((ChainPoint.Hom.map f).hom g) → IsSpinorChart 𝒜 F B i := by
  classical
  have := Fintype.ofFinite (ChainNode A.operation)
  choose g hg key using fun n n' : ChainNode A.operation =>
    exists_spinor_locally (hA := hA) F.basis F.invariant hH F.isSymm F.isUnit_det
      (card_points_of_subsingleton A) hi rfl (le_topNode hA n ∅) (le_topNode hA n' ∅) (hs n) (hs n')
      p
  refine ⟨∏ n, ∏ n', g n n', ?_, fun {B} f _ hB hu => ⟨inferInstance, hB,
    𝒜.mem_of_hom (wholeDiscHom f) hi, fun m => (hs _).map f (around_lift_le _ m), fun m m' => ?_⟩⟩
  · simp [Ideal.IsPrime.prod_mem_iff, hg]
  · exact key _ _ B f hB (card_points_of_subsingleton B) _ rfl m m' (le_topNode hB m ∅)
      (le_topNode hB m' ∅) (around_lift_le _ m) (around_lift_le _ m') (isUnit_of_dvd_unit (map_dvd _
        ((Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans
          (Finset.dvd_prod_of_mem (fun n => ∏ n', g n n') (Finset.mem_univ _)))) hu)

/-- **Charts with spinors exist locally.** -/
theorem holdsSmoothLocally_isSpinorChart {ρ : FactorisationOperation.{u + 1}}
    [Subsingleton (Label ρ)] (h : (colour ρ).isHecke = true) :
    HoldsSmoothLocally (X := chainsOver k H X ρ) fun b => ∃ i, IsSpinorChart 𝒜 F b.1 i := by
  have hmem : HoldsSmoothLocally (X := chainsOver k H X ρ) fun b => ∃ i, 𝒜.mem i (wholeDisc b.1) :=
    fun b p => by
      let q : PrimeSpectrum b.1.algebra := p
      have := q.isPrime
      obtain ⟨i, g, hg, hi⟩ :=
        𝒜.exists_mem (wholeDisc b.1) (wholeDisc_punctured b.1) (card_points b) q.asIdeal
      obtain ⟨y, m, hu, hm⟩ := exists_map_isUnit (X := chainsOver k H X ρ) b p hg
      exact ⟨y, m, ⟨i, hi _ (wholeDiscHom m.1) hu⟩, hm⟩
  intro b p
  obtain ⟨y, m, ⟨⟨i, hi⟩, hs⟩, hm, q, rfl⟩ :=
    hmem.inf (fun f h => h.imp fun i hi => 𝒜.mem_of_hom (wholeDiscHom f.1) hi)
      (.forall holdsSmoothLocally_hasFrame fun c _ _ f h => h.map f.1 (lift_cutAt c f).ge) b p
  let q' : PrimeSpectrum y.1.algebra := q
  have := q'.isPrime
  have := subsingleton_label y
  obtain ⟨g, hg, key⟩ := exists_isSpinorChart_locally hH F (isHecke_of_eq y.2 h) hi (fun n => by
    have := hs (nodeAt y.2 n)
    rwa [show cutAt (nodeAt y.2 n) y = n from nodeAt_nodeAt _ _ rfl n] at this) q'.asIdeal
  obtain ⟨z, m', hu, hm', r, rfl⟩ := exists_map_isUnit (X := chainsOver k H X ρ) y q hg
  have := subsingleton_label z
  refine ⟨z, m ≫ m', ⟨i, key m'.1 (isHecke_of_eq z.2 h) hu⟩, ?_, r, ?_⟩
  · rw [(chainsOver k H X ρ).p.map_comp]
    exact hm.comp hm'
  · rw [(chainsOver k H X ρ).p.map_comp]
    rfl

end SatakeTheory
