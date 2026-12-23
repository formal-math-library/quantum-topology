/-
Basics are second countable.
-/
import Canon.Lemmas.Topology.Conical.OneStratumExamples
import Canon.Lemmas.Topology.Conical.OpenSubspace
import Canon.Lemmas.Topology.Conical.TwoPoints
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Basics are second countable

A `C⁰` stratified space is locally second countable, so a compact one is second countable, and so
is the open cone on it and every basic. The standard examples of singular manifolds are second
countable.

## Main results

* `Topology.OpenCone.secondCountableTopology`: the cone of a compact second countable space.
* `Topology.IsCZeroStratified.exists_open_secondCountable`: local second countability.
* `Topology.ConicallySmoothStratifiedSpace.IsBasic.secondCountableTopology`.
-/

open Set TopologicalSpace Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- The open cone on a compact second countable space is second countable. -/
theorem OpenCone.secondCountableTopology {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] : SecondCountableTopology (OpenCone X) := by
  let ball : ℕ → Set (OpenCone X) := fun n => radius ⁻¹' Iio ((n + 1 : ℝ≥0)⁻¹)
  let sector : Set (ℝ≥0 × X) → Set (OpenCone X) := fun B =>
    (fun p : ℝ≥0 × X => mk p.1 p.2) '' (B ∩ {p | 0 < p.1})
  have hsector : ∀ B, IsOpen B → IsOpen (sector B) := fun B hB => by
    refine OpenCone.isOpen_iff.2 ?_
    convert hB.inter (isOpen_lt continuous_const (continuous_fst (X := ℝ≥0) (Y := X))) using 1
    ext ⟨t, x⟩
    refine ⟨?_, fun h => ⟨(t, x), h, rfl⟩⟩
    rintro ⟨⟨s, y⟩, h, e⟩
    rcases mk_eq_mk_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd (show (0 : ℝ≥0) < 0 from h.2) (lt_irrefl _)
  refine (isTopologicalBasis_of_isOpen_of_nhds (s := range ball ∪
    sector '' (countableBasis (ℝ≥0 × X))) ?_ fun c u hcu hu => ?_).secondCountableTopology
    ((countable_range _).union ((countable_countableBasis _).image _))
  · rintro _ (⟨n, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact isOpen_Iio.preimage continuous_radius
    · exact hsector B ((isBasis_countableBasis _).isOpen hB)
  have hu' := OpenCone.isOpen_iff.1 hu
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
  · obtain ⟨V, W, hV, -, h0, hX, hVW⟩ := generalized_tube_lemma (s := {(0 : ℝ≥0)})
      isCompact_singleton (t := (univ : Set X)) isCompact_univ hu' (by
        rintro ⟨a, y⟩ ⟨rfl, -⟩
        show mk 0 y ∈ u
        rwa [mk_zero])
    obtain ⟨ε, hε, hεV⟩ := exists_Ico_subset_of_mem_nhds
      (hV.mem_nhds (h0 rfl)) ⟨1, zero_lt_one⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨_, Or.inl ⟨n, rfl⟩, by simp [ball], fun d hd => ?_⟩
    rcases eq_apex_or_eq_mk d with rfl | ⟨s, y, -, rfl⟩
    · exact hcu
    · refine hVW (mk_mem_prod (hεV ⟨zero_le, ?_⟩) (hX (mem_univ y)))
      exact (show s < (n + 1 : ℝ≥0)⁻¹ from hd).trans (by simpa using hn)
  · obtain ⟨B, hB, hxB, hBu⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open
      (show (t, x) ∈ {p : ℝ≥0 × X | mk p.1 p.2 ∈ u} from hcu) hu'
    refine ⟨_, Or.inr ⟨B, hB, rfl⟩, ⟨(t, x), ⟨hxB, ht⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact hBu hp

/-- Open sets with a second countable topology at every point of a space. -/
theorem secondCountableTopology_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SecondCountableTopology U) :
    SecondCountableTopology X := by
  choose U hU hxU hs using h
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  have : ∀ i : F, SecondCountableTopology (U i.1) := fun i => hs i.1
  exact secondCountableTopology_of_countable_cover (fun i : F => hU i.1)
    (eq_univ_of_univ_subset fun x hx => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hF hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)

/-- Every point of a `C⁰` stratified space has a second countable open neighbourhood. -/
theorem _root_.IsCZeroStratified.exists_open_secondCountable {X : StratifiedSpace.{0}}
    (h : IsCZeroStratified X) (x : X.carrier) :
    ∃ U : Set X.carrier, IsOpen U ∧ x ∈ U ∧ SecondCountableTopology U := by
  induction h with
  | empty => exact x.elim
  | @openCone X _ _ _ ih =>
    have : SecondCountableTopology X.carrier := secondCountableTopology_of_compact ih
    have : SecondCountableTopology (OpenCone X.carrier) := OpenCone.secondCountableTopology
    exact ⟨univ, isOpen_univ, trivial,
      IsEmbedding.subtypeVal.secondCountableTopology (β := OpenCone X.carrier)⟩
  | @prod X Y _ _ _ ihX ihY =>
    obtain ⟨U, hU, hxU, _⟩ := ihX x.1
    obtain ⟨V, hV, hxV, _⟩ := ihY x.2
    exact ⟨U ×ˢ V, hU.prod hV, ⟨hxU, hxV⟩,
      (Homeomorph.Set.prod U V).isEmbedding.secondCountableTopology⟩
  | @of_isOpenEmbedding U X f e _ hf _ ih =>
    obtain ⟨V, hV, hxV, _⟩ := ih (f.toContinuousMap x)
    exact ⟨f.toContinuousMap ⁻¹' V, hV.preimage hf.continuous, hxV,
      (hf.isEmbedding.restrict (mapsTo_preimage _ _)).secondCountableTopology⟩
  | @of_openCover X ι U f e _ hf _ hcov ih =>
    obtain ⟨i, y, rfl⟩ := hcov x
    obtain ⟨V, hV, hyV, _⟩ := ih i y
    exact ⟨(f i).toContinuousMap '' V, (hf i).isOpenMap _ hV, mem_image_of_mem _ hyV,
      ((hf i).isEmbedding.homeomorphImage V).symm.isEmbedding.secondCountableTopology⟩

/-- A basic is second countable. -/
theorem ConicallySmoothStratifiedSpace.IsBasic.secondCountableTopology
    {X : ConicallySmoothStratifiedSpace} (h : X.IsBasic) :
    SecondCountableTopology X.carrier := by
  obtain ⟨φ, hφ, hr⟩ := h
  have := X.str.compactSpace_link hφ
  have : SecondCountableTopology φ.link.carrier :=
    secondCountableTopology_of_compact φ.str.2.isCZeroStratified.exists_open_secondCountable
  have : SecondCountableTopology (OpenCone φ.link.carrier) := OpenCone.secondCountableTopology
  exact ((X.str.isOpenEmbedding_map hφ).isEmbedding.toHomeomorphOfSurjective
    (range_eq_univ.1 hr)).symm.isEmbedding.secondCountableTopology

namespace Conical

instance secondCountableTopology_euclidean (n : ℕ) :
    SecondCountableTopology (euclidean n).carrier :=
  inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin n)))

instance secondCountableTopology_space_euclidean (n : ℕ) :
    SecondCountableTopology (SnglrInfty.space (euclidean n)).carrier :=
  secondCountableTopology_euclidean n

instance secondCountableTopology_emptySpace :
    SecondCountableTopology (SnglrInfty.space emptySpace).carrier :=
  inferInstanceAs (SecondCountableTopology PEmpty)

instance secondCountableTopology_finiteSet (K : Type) [TopologicalSpace K] [DiscreteTopology K]
    [Finite K] : SecondCountableTopology (SnglrInfty.space (finiteSet K)).carrier :=
  inferInstanceAs (SecondCountableTopology K)

instance secondCountableTopology_coneFiniteSet (K : Type) [TopologicalSpace K] [DiscreteTopology K]
    [Finite K] : SecondCountableTopology (SnglrInfty.space (coneFiniteSet K)).carrier :=
  OpenCone.secondCountableTopology (X := K)

instance secondCountableTopology_naturals :
    SecondCountableTopology (SnglrInfty.space naturals).carrier :=
  inferInstanceAs (SecondCountableTopology ℕ)

instance secondCountableTopology_circle :
    SecondCountableTopology (SnglrInfty.space circle).carrier :=
  inferInstanceAs (SecondCountableTopology Circle)

end Conical

instance secondCountableTopology_openSubspace (X : SnglrInfty) {U : Set X.space.carrier}
    (hU : IsOpen U) [ParacompactSpace U] [SecondCountableTopology X.space.carrier] :
    SecondCountableTopology (SnglrInfty.space (X.space.openSubspace hU)).carrier :=
  inferInstanceAs (SecondCountableTopology U)

end Topology
