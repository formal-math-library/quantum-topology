/-
The natural numbers stratified by themselves.
-/
import Canon.Lemmas.Topology.Conical.AtlasOfBasics
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Examples

/-!
# The natural numbers stratified by themselves

The discrete space of the natural numbers, each number a stratum of its own, in their order, has
chains of strata of every length.  It is a conically smooth stratified space of infinite rank.

## Main results

* `Topology.exists_conicallySmoothStructure_orderedNaturals`.
-/

open Set

noncomputable section

namespace Topology

/-- The natural numbers stratified by themselves. -/
abbrev orderedNaturals : StratifiedSpace.{0} where
  carrier := ℕ
  poset := ℕ
  strat := ⟨WithUpper.toUpper, continuous_of_discreteTopology⟩
  continuous_toUpperSet := continuous_of_discreteTopology

theorem isCZeroStratified_orderedNaturals : IsCZeroStratified orderedNaturals := by
  refine .of_openCover (ι := ℕ) (fun _ => StratifiedSpace.oneStratum PUnit.{1})
    (fun k => ⟨⟨fun _ => k, continuous_const⟩,
      ⟨fun _ => WithUpper.toUpper k, continuous_const⟩, fun _ => rfl⟩)
    (fun k => ⟨⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩)
    (fun _ => isCZeroStratified_oneStratum_point) (fun k => ?_)
    (fun _ _ => rfl) fun x => ⟨x, PUnit.unit, rfl⟩
  · exact fun {a b} => iff_of_true le_rfl (le_of_eq (Subsingleton.elim _ _))
  · exact .of_continuous_injective_isOpenMap continuous_const
      (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => isOpen_discrete _

/-- The natural numbers stratified by themselves have a conically smooth atlas. -/
theorem exists_isConicallySmoothAtlas_orderedNaturals :
    ∃ A, IsConicallySmoothAtlas orderedNaturals A := by
  refine ⟨{φ | CompactSpace φ.link.carrier ∧
      (∃ c : LTSeries orderedNaturals.poset, c.length = φ.str.1) ∧
      IsStratifiedOpenEmbedding
        (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link)
        orderedNaturals.strat φ.map}, isCZeroStratified_orderedNaturals,
    ⟨fun φ hφ => hφ, ?_, fun φ hφ ψ hψ g hg => ?_⟩, fun B hB _ φ hφ => hB.1 φ hφ⟩
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun k u hk _ => ?_
    · rintro _ ⟨φ, -, rfl⟩
      exact isOpen_discrete _
    · refine ⟨_, ⟨⟨0, StratifiedSpace.empty, ConicalLevel.toStructure 1 Conical.emptyLink₁,
        fun _ => k⟩, ⟨inferInstanceAs (CompactSpace PEmpty), ⟨RelSeries.singleton _ 0, rfl⟩,
          Conical.isStratifiedOpenEmbedding_of_emptyLink ?_ (WithUpper.toUpper k) fun _ => rfl⟩,
        rfl⟩, ⟨(0, OpenCone.apex), rfl⟩, by rintro _ ⟨_, rfl⟩; exact hk⟩
      exact .of_continuous_injective_isOpenMap continuous_const
        (fun x y _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
          (Subsingleton.elim (α := OpenCone PEmpty) _ _)) fun _ _ => isOpen_discrete _
  · obtain ⟨_, _⟩ := subsingleton_basic_of_discreteTopology hφ.2.2.1.continuous hφ.2.2.1.injective
    obtain ⟨_, _⟩ := subsingleton_basic_of_discreteTopology hψ.2.2.1.continuous hψ.2.2.1.injective
    exact ⟨.of_comp g hψ.2.2.1 (hg ▸ hφ.2.2.1), smoothOn_subsingleton _ _ _ _,
      fun _ _ => smoothOn_subsingleton _ _ _ _⟩

/-- The natural numbers stratified by themselves are a conically smooth stratified space, of
infinite rank. -/
theorem exists_conicallySmoothStructure_orderedNaturals :
    ∃ a : ConicallySmoothStructure orderedNaturals, a.1 = ⊤ := by
  obtain ⟨A, hA⟩ := exists_isConicallySmoothAtlas_orderedNaturals
  obtain ⟨a, -, -⟩ := existsUnique_charts_eq_iff.2 (isConicallySmoothAtlas_iff.1 hA)
  refine ⟨a, a.2.hasRank.unique fun n => iff_of_true ⟨LTSeries.range n, rfl⟩ (ENat.natCast_lt_top n)⟩

end Topology
