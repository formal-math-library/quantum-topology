import Canon.Topology.Stratified.ThomMather
import Canon.Topology.Stratified.ThomMather.Sanity

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace NT.Witnesses.Topology.Stratified.ThomMather

/-- The real line as a model space. -/
abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

/-- A point of `ℝ¹` lies in stratum `true` iff it is the origin. -/
def lineStrat (x : E1) : Bool := decide (x = 0)

/-- Stratum `true` is the origin. -/
theorem lineStrat_true : lineStrat ⁻¹' {true} = {0} := by
  ext x; simp [lineStrat]

/-- Stratum `false` is the punctured line. -/
theorem lineStrat_false : lineStrat ⁻¹' {false} = {0}ᶜ := by
  ext x; simp [lineStrat]

/-- The origin has dimension `0`, the punctured line dimension `1`. -/
def lineDim : Bool → ℕ
  | true => 0
  | false => 1

/-- The origin stratum is a point. -/
instance uniqueOrigin : Unique (lineStrat ⁻¹' {true}) :=
  ⟨⟨⟨0, by simp [lineStrat]⟩⟩, fun x => Subtype.ext (of_decide_eq_true x.2 : (x : E1) = 0)⟩

/-- The origin stratum is homeomorphic to `ℝ⁰`. -/
def originHomeo : (lineStrat ⁻¹' {true}) ≃ₜ EuclideanSpace ℝ (Fin 0) :=
  Homeomorph.homeomorphOfUnique _ _

/-- The punctured line as an open subset of `ℝ¹`. -/
def puncturedOpens : Opens E1 :=
  ⟨lineStrat ⁻¹' {false}, by rw [lineStrat_false]; exact isOpen_compl_singleton⟩

/-- The charts of the two strata. -/
@[instance_reducible]
def lineCharts : ∀ b, ChartedSpace (EuclideanSpace ℝ (Fin (lineDim b))) (lineStrat ⁻¹' {b})
  | true => originHomeo.isOpenEmbedding.singletonChartedSpace
  | false => inferInstanceAs (ChartedSpace E1 puncturedOpens)

/-- Both strata are smooth manifolds. -/
theorem lineIsManifold :
    ∀ b, letI := lineCharts b; IsManifold (𝓡 (lineDim b)) ∞ (lineStrat ⁻¹' {b})
  | true => @IsManifold.mk' _ _ _ _ _ _ _ _ _ _ _ (lineCharts true)
      (originHomeo.isOpenEmbedding.singleton_hasGroupoid (contDiffGroupoid ∞ (𝓡 0)))
  | false => inferInstanceAs (IsManifold (𝓡 1) ∞ puncturedOpens)

/-- The real line `ℝ¹` stratified by the origin: strata `{0}` (dimension `0`) and `ℝ¹ ∖ {0}`
(dimension `1`); the closure of the open stratum is all of `ℝ¹`, the union of both strata.
Catalogue: nt-def-manifold-decomposition-and-the-axiom-of-the-frontier. -/
def lineDecomp : ManifoldDecomposition (EuclideanSpace ℝ (Fin 1)) Bool where
  strat := lineStrat
  surjective_strat
    | true => ⟨0, by simp [lineStrat]⟩
    | false => ⟨EuclideanSpace.single 0 1, by simp [lineStrat]⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed
    | true => by rw [lineStrat_true]; exact isClosed_singleton.isLocallyClosed
    | false => puncturedOpens.isOpen.isLocallyClosed
  frontier_axiom
    | true => ⟨{true}, by rw [lineStrat_true, closure_singleton]⟩
    | false => ⟨univ, by rw [lineStrat_false, preimage_univ, (dense_compl_singleton _).closure_eq]⟩
  dim := lineDim
  chartedSpace := lineCharts
  isManifold := lineIsManifold

/-- The decomposition has strata of two different dimensions. -/
theorem lineDecomp_dim : lineDecomp.dim true = 0 ∧ lineDecomp.dim false = 1 := ⟨rfl, rfl⟩

end NT.Witnesses.Topology.Stratified.ThomMather
