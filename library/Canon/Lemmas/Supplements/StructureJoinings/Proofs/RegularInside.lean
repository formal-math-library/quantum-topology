/-
Regular strip families inside one neighbourhood of the complex structure.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerTheory.Naturality.ContinuationTransverse
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.JoiningInputs
import Canon.Lemmas.Supplements.StructureJoinings.GenericInside

/-!
# Regular families inside one neighbourhood

Let `U` be a neighbourhood of the complex structure of a diagram as in the theorem on boundary
degenerations.  Two generic paths in `U` are joined by a regular family over the strip with values
in `U`.  Two generic paths in different neighbourhoods have a third one that lies in both.

## Main results

* `Supplements.StructureJoinings.exists_mem_genericPaths_inter`: the third path.
* `Supplements.StructureJoinings.exists_regular_joining_mem`: the regular joining in `U`.
* `Supplements.StructureJoinings.exists_isRegularStripFamily_mem`: the regular family in `U`.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Continuation (IsPathJoining IsRegularMember discs)

noncomputable section

namespace Supplements.StructureJoinings

section Any

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}
  {U U' : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}

/-- **A generic path in two neighbourhoods.** -/
theorem exists_mem_genericPaths_inter (hU : GenericPaths.IsNeighbourhoodFor D U)
    (hU' : GenericPaths.IsNeighbourhoodFor D U') :
    ∃ J ∈ GenericPaths D, ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U ∩ U' := by
  obtain ⟨W, hW, rfl⟩ := hU.1
  obtain ⟨W', hW', rfl⟩ := hU'.1
  obtain ⟨J, hJ, hJW, hJT⟩ := FloerTheory.GenericPaths.exists_isTransverse_mem D (hW.inter hW')
    ⟨hU.2.1.2, hU'.2.1.2⟩
  have hmem := (HoldsForGenericPath.nearlySymmetricPaths_eq_setOf D.exists_isNearlySymmetric).ge hJ
  exact ⟨J, ⟨hJ, ⟨_, hU, fun r hr => ⟨hmem.2 r hr, (hJW r hr).1⟩⟩, hJT⟩,
    fun r hr => ⟨⟨hmem.2 r hr, (hJW r hr).1⟩, hmem.2 r hr, (hJW r hr).2⟩⟩

/-- Two nearly symmetric paths in a neighbourhood are joined there. -/
theorem isJoinedIn_of_isNeighbourhoodFor (hU : GenericPaths.IsNeighbourhoodFor D U)
    {J J' : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hJU : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U)
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J')
    (hJU' : ∀ r ∈ Icc (0 : ℝ) 1, J' r ∈ U) : IsJoinedIn D.nearDiagonal D.metric U J J' := by
  obtain ⟨F₀, hdata, -⟩ := D.exists_isNearlySymmetric
  obtain ⟨W, hW, hUW⟩ := hU.1
  have hU2 : U = NearlySymmetricContractible.structures D.nearDiagonal D.metric ∩ W := by
    rw [hUW]
    exact congrArg (· ∩ W) (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hdata, h⟩⟩)
  have := hU.2.2.1
  have hc : IsPreconnected U := isPreconnected_iff_preconnectedSpace.2 inferInstance
  subst hU2
  exact isJoinedIn_of_isPreconnected hdata.2.2.2.1 hdata.2.2.2.2.2.2 hW hc ⟨hJ, hJU⟩ ⟨hJ', hJU'⟩

/-- **Regular families inside a neighbourhood**: two regular paths in `U` are joined by paths of
the data in `U` whose non-constant solutions are regular, and which form a regular family. -/
theorem exists_regular_joining_mem [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < D.genus + 1 - 1)
    (hU : GenericPaths.IsNeighbourhoodFor D U) {J J' : D.StructurePath}
    (hJ : J ∈ GenericPaths D) (hJU : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U)
    (hJ' : J' ∈ GenericPaths D) (hJU' : ∀ r ∈ Icc (0 : ℝ) 1, J' r ∈ U) :
    ∃ K, IsPathJoining K J J' 1 ∧ (∀ t, (data D hd).IsPath (K t)) ∧
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, K t s ∈ U) ∧
      (∀ (a b : (pointed D hd).Generator)
        (φ : WhitneyClass (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd)) a.1 b.1),
        ∀ u ∈ discs K (TR.lowerTorus (pointed D hd)) (TR.upperTorus (pointed D hd)) a.1 b.1 φ,
          (∃ z z', u z ≠ u z') → IsRegularMember 3 K (TR.lowerTorus (pointed D hd))
            (TR.upperTorus (pointed D hd)) a.1 b.1 u) ∧
      IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) fun s t => K t s := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have h' := FloerTheory.GenericPaths.isRegular_of_mem hd hJ'
  have hjn := isJoinedIn_of_isNeighbourhoodFor hU hJ.1 hJU hJ'.1 hJU'
  obtain ⟨W, hW, rfl⟩ := hU.1
  obtain ⟨K, hjoin, hK, hKW, hreg⟩ := exists_genericFamily_mem (data D hd) hp hp' hW
    (hjn.mono inter_subset_right)
  refine ⟨K, hjoin, hK, fun t s hs => ⟨⟨(data D hd).isData,
    isNearlySymmetricPathFor_const (hK t) hs⟩, hKW t s hs⟩, hreg,
      FloerTheory.ContinuationEdge.isTransverseStripFamily (data D hd) hp hp' hjoin hK
        (D.isStraightJoining hd hjoin hK) hreg, fun x hx y hy φ hφ => ?_⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hfin := Degeneration.finite_familyPoints rfl (data D hd) hp hp' h.1 h.2 h'.1 h'.2 hjoin hK
    hreg hw ⟨x, hx⟩ ⟨y, hy⟩ (Degeneration.exponent (pointed D hd).lower (pointed D hd).upper w
      (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) φ)
  exact Set.finite_coe_iff.1 (@Finite.of_injective _ _ hfin (fun u => ⟨⟨⟨φ, hφ⟩, u⟩, rfl⟩)
    fun u v huv => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val huv)).2)

/-- **Regular strip families inside a neighbourhood** join any two generic paths in it. -/
theorem exists_isRegularStripFamily_mem (hU : GenericPaths.IsNeighbourhoodFor D U)
    {J J' : D.StructurePath} (hJ : J ∈ GenericPaths D) (hJU : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U)
    (hJ' : J' ∈ GenericPaths D) (hJU' : ∀ r ∈ Icc (0 : ℝ) 1, J' r ∈ U) :
    ∃ T K, IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U
      J J' T K ∧ IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) :=
      ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
    obtain rfl : J = J' := funext fun r => funext fun x => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _
    obtain ⟨J₀, hdata, -⟩ := D.exists_isNearlySymmetric
    exact ⟨1, fun r _ => J r, ⟨FloerTheory.ContinuationEdge.isAlmostComplexFamily_of_eq_zero hd _,
      fun r hr _ => ⟨⟨⟨hdata, isNearlySymmetricPathFor_const hJ.1 hr⟩, hJU r hr⟩, fun _ => rfl,
        fun _ => rfl⟩⟩, FloerTheory.ContinuationEdge.isRegularStripFamily_of_eq_zero hd _ _ _⟩
  · obtain ⟨K, hjoin, hK, hKU, -, hR⟩ := exists_regular_joining_mem hd hU hJ hJU hJ' hJU'
    exact ⟨1, _, ⟨hjoin.isAlmostComplexFamily, fun s hs t => ⟨⟨⟨(data D hd).isData,
      isNearlySymmetricPathFor_const (hK t) hs⟩, hKU t s hs⟩,
        fun ht => congrFun (hjoin.eq_bot t ht.le) s,
        fun ht => congrFun (hjoin.eq_top t ht.le) s⟩⟩, hR⟩

end Any

end Supplements.StructureJoinings
