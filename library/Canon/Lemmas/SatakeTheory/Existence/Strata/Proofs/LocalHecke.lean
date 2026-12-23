import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BackLifts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ReachedMaps
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumDetect
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelledSpace
import Canon.Lemmas.SatakeTheory.Existence.Strata.LocusEquivalence

/-!
# The local Hecke spaces restrict to loci of labelled points

The chains with roots over an operation have the points of the curve around which they are.  For a
connected reductive group the chains over a part whose labels reach those of the whole are the
chains over the whole at points that agree and are disjoint as those of the part.

## Main definitions

* `SatakeTheory.localLabelledSpace`: the local Hecke spaces, as a labelled space.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp colour Label)

namespace SatakeTheory

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

variable (σ) in
/-- The labelled points of the chains over an operation. -/
def labelledPoints : PointLabels X (localFibre hL σ) (Label σ) :=
  ⟨labelPoint hL, labelPoint_map hL⟩

/-- The points of different clusters are disjoint. -/
theorem isDisjoint_labelledPoints {i j : Label σ} (h : ¬ (colour σ).cluster i j)
    (b : (localFibre hL σ).obj) : (labelledPoints hL σ).IsDisjoint i j b :=
  b.1.chain.disjoint _ _ fun h' => h ((eqToHom b.2).post.reflects _ _ _ i j h')

/-- The points of the end of a map over a map of operations. -/
theorem labelPoint_of_isMapOver {f : ρ ⟶ σ} {a : (localFibre hL ρ).obj} {b : (localFibre hL σ).obj}
    {m : a.1 ⟶ b.1} (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) (i : Label σ) :
    testHom m.chain.map ≫ labelPoint hL (labelMap f i) a = labelPoint hL i b := by
  obtain ⟨ha, hb, _, e⟩ := hm
  refine Eq.trans ?_ (m.chain.points_eq _).symm
  refine congrArg (testHom m.chain.map ≫ a.1.chain.points ·) ?_
  rw [← labelMap_comp, ← labelMap_comp]
  refine congrArg (labelMap · i) ?_
  rw [show m.chain.operation = _ from congrArg Prod.fst e]
  exact ((Category.assoc _ _ _).trans (congrArg (eqToHom ha ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id f))))).symm

/-- The chains moved along a map of operations have points that agree and are disjoint as those of
the whole. -/
theorem operationTransport_mem_locus (f : ρ ⟶ σ) (a : (localFibre hL ρ).obj) :
    (operationTransport (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) f).obj a ∈ (labelledPoints hL σ).locus
        (Setoid.ker (labelMap f)) ((colour ρ).cluster.comap (labelMap f)) := by
  let T := operationTransport (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) f
  have h := labelPoint_of_isMapOver hL (a := a) (b := T.obj a)
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f a)
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · exact (h i).symm.trans ((congrArg (testHom _ ≫ labelPoint hL · a) hij).trans (h j))
  · change LiesOffGraphs (fun _ : PUnit.{1} => (labelPoint hL i (T.obj a)).left) (𝟙 _)
      (labelPoint hL j (T.obj a)).left
    rw [← h i, ← h j]
    exact LiesOffGraphs.restrict (isDisjoint_labelledPoints hL hij a) (testHom _).left

end LocalHecke

open LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Chains over a part whose labels reach those of the whole**, as the locus over the whole. -/
theorem exists_localTransport {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : ReachesSteps f) :
    ∃ (h : operationPrestack _ _ (leftFibrations_localPoints hL) ρ ⟶
        operationPrestack _ _ (leftFibrations_localPoints hL) σ)
      (w : operationPrestack _ _ (leftFibrations_localPoints hL) ρ ⟶
        (labelledPoints hL σ).part (Setoid.ker (labelMap f))
          ((colour ρ).cluster.comap (labelMap f))
          (operationFibreIso (exists_isHomLift_of_leftFibrations hL)
            (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
            (leftFibrations_localPoints hL) σ).inv),
      IsPointTransport (leftFibrations_localPoints hL) f h ∧ Prestack.IsPointwiseEquivalence w ∧
        w ≫ Prestack.subprestackMap _ _ = h := by
  let I := operationFibreIso (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL)
  obtain ⟨w, hw, hwh⟩ := exists_isPointwiseEquivalence_subprestack
    (hP := fun {_ _} φ => PointLabels.locus_of_hom φ)
    (labelledPoints hL σ).deRhamSet_locus_closed _ (operationTransport_mem_locus hL f)
    (fun R _ => DisjointAction.isEquivalence_restrictedTransport _ _ f _ R fun b hb => by
      obtain ⟨a, m, hm⟩ := exists_isMapOver_of_reachesSteps hH hf b.1 b.2 hb.1 hb.2
      exact ⟨a, m, hm, fun a' g hg => existsUnique_hom_of_reachesSteps hH hf hm hg⟩)
    (I ρ).symm (I σ).symm
  exact ⟨_, w, exists_operationPrestackMap_transport _ _ (isPullback_localChains k H X) _ f, hw,
    hwh⟩

/-- **The local Hecke spaces** have the points around which the chains are. -/
def localLabelledSpace : LabelledSpace X (leftFibrations_localPoints hL) where
  prestack := localFibre hL
  labels := labelledPoints hL
  map σ := (operationFibreIso _ _ (isPullback_localChains k H X) (leftFibrations_localPoints hL)
    σ).inv
  mem_locus _ b := ⟨fun _ _ h => congrArg (labelPoint hL · b) h,
    fun _ _ h => isDisjoint_labelledPoints hL h b⟩
  exists_transport := exists_localTransport hL hH

end SatakeTheory

end
