import Canon.Topology.Algebra.HuberRing
import Canon.Topology.Algebra.HuberRing.Sanity
import Canon.Topology.Algebra.HuberRing.StronglyNoetherian
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.MvPowerSeries.Equiv

open Filter Topology

namespace NT.Witnesses.Topology.Algebra.HuberRing

/-- `ℤ_[2]` with its `2`-adic topology is an adic ring (ideal of definition `(2)`). -/
theorem adicZ2 : IsAdicRing ℤ_[2] :=
  HuberRingSanity.isAdicRing_padicInt

/-- `ℚ_[2]` is a Huber ring: `ℤ_[2]` is a ring of definition with ideal of definition `(2)`. -/
theorem huberQ2 : IsHuberRing ℚ_[2] :=
  HuberRingSanity.isHuberRing_padic

/-- `ℚ_[2]` is a Tate ring: `2` is a topologically nilpotent unit. -/
theorem tateQ2 : IsTateRing ℚ_[2] :=
  HuberRingSanity.isTateRing_padic

/-- `ℚ_[2]` is an analytic Huber ring: the topologically nilpotent unit `2` generates `(1)`. -/
theorem analyticQ2 : IsAnalyticHuberRing ℚ_[2] :=
  @HuberRingSanity.isAnalyticHuberRing_of_isTateRing ℚ_[2] _ _ tateQ2

/-- `ℚ_[2]` is a uniform Huber ring: `ℚ_[2]° = ℤ_[2]` is bounded. -/
theorem uniformQ2 : IsUniformHuberRing ℚ_[2] :=
  HuberRingSanity.isUniformHuberRing_padic

/-- `ℤ_[p]` is integrally closed in `ℚ_[p]` (it is a discrete valuation ring with fraction field
`ℚ_[p]`). -/
theorem isIntegrallyClosedIn_padicInt_subring (p : ℕ) [Fact p.Prime] :
    IsIntegrallyClosedIn (PadicInt.subring p) ℚ_[p] :=
  (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := ℤ_[p]) ℚ_[p]).mp inferInstance

/-- `ℤ_[2]` is a ring of integral elements of `ℚ_[2]`: open, integrally closed, and equal to
`ℚ_[2]°`. -/
theorem isRingOfIntegralElements_padicInt_two :
    (PadicInt.subring 2).IsRingOfIntegralElements := by
  refine ⟨?_, isIntegrallyClosedIn_padicInt_subring 2, ?_⟩
  · have hset : (PadicInt.subring 2 : Set ℚ_[2]) = Metric.closedBall 0 1 := by
      ext x; simp [PadicInt.mem_subring_iff]
    rw [hset]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [HuberRingSanity.powerBounded_padic]

/-- The Huber pair `(ℚ_[2], ℤ_[2])`. -/
def pairQ2 : HuberPair ℚ_[2] where
  isHuberRing := huberQ2
  plus := PadicInt.subring 2
  isRingOfIntegralElements := isRingOfIntegralElements_padicInt_two

/-- The field `ℚ`, to be given the indiscrete topology. -/
def IndiscreteRat : Type := ℚ

instance : CommRing IndiscreteRat := inferInstanceAs (CommRing ℚ)

instance : Nontrivial IndiscreteRat := inferInstanceAs (Nontrivial ℚ)

instance : TopologicalSpace IndiscreteRat := ⊤

instance : IsNoetherianRing IndiscreteRat := inferInstanceAs (IsNoetherianRing ℚ)

theorem nhds_indiscreteRat (x : IndiscreteRat) : 𝓝 x = ⊤ := nhds_top

instance : IsTopologicalRing IndiscreteRat where
  continuous_add := continuous_top
  continuous_mul := continuous_top
  continuous_neg := continuous_top

/-- Every sequence in `IndiscreteRat` tends to every point. -/
theorem tendsto_indiscreteRat {ι : Type*} (l : Filter ι) (f : ι → IndiscreteRat)
    (x : IndiscreteRat) : Tendsto f l (𝓝 x) := by
  rw [nhds_indiscreteRat]; exact le_top

/-- `IndiscreteRat` is a Huber ring: `⊤` is a ring of definition, with ideal of definition
`(1)`. -/
theorem huberIndiscreteRat : IsHuberRing IndiscreteRat := by
  refine ⟨⟨⊤, isOpen_univ, ⊤, ⟨{1}, by simp⟩, ?_⟩⟩
  · rw [isAdic_iff]
    refine ⟨fun n => by rw [Ideal.top_pow]; exact isOpen_univ, fun s hs => ⟨0, ?_⟩⟩
    have h𝓝 : 𝓝 (0 : (⊤ : Subring IndiscreteRat)) = ⊤ := by
      rw [nhds_induced, nhds_indiscreteRat, Filter.comap_top]
    rw [h𝓝, Filter.mem_top] at hs
    simp [hs]

/-- `IndiscreteRat` is a Tate ring: `1` is a topologically nilpotent unit. -/
theorem tateIndiscreteRat : IsTateRing IndiscreteRat where
  toIsHuberRing := huberIndiscreteRat
  exists_isPseudoUniformizer := ⟨1, isUnit_one, tendsto_indiscreteRat _ _ _⟩

/-- `IndiscreteRat` is a strongly noetherian Tate ring: `IndiscreteRat⟨T₁, …, Tₙ⟩` is the whole
power series ring `ℚ⟦T₁, …, Tₙ⟧`, which is noetherian. -/
theorem sn : IsStronglyNoetherianTateRing IndiscreteRat where
  toIsTateRing := tateIndiscreteRat
  exists_isNoetherianRing_restricted n := by
    refine ⟨⊤, ?_, ?_⟩
    · ext f
      simp only [Subring.coe_top, Set.mem_univ, Set.mem_ofPred_eq, true_iff]
      exact tendsto_indiscreteRat _ _ _
    · have := MvPowerSeries.isNoetherianRing (σ := Fin n) IndiscreteRat
      exact isNoetherianRing_of_ringEquiv _ Subring.topEquiv.symm

end NT.Witnesses.Topology.Algebra.HuberRing
