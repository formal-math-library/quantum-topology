import Canon.Topology.Stratified.Filtered
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Stratifications by one dimension

Empty and discrete spaces and the line are stratified spaces by their dimension, and a short
interval in a one-dimensional stratum of the line is a basic neighbourhood.
-/

open TopologicalSpace NNReal

namespace Topology

universe u

/-- The empty space is stratified for every bound. -/
theorem isFilteredStratification_isEmpty {L : Type u} [TopologicalSpace L] [IsEmpty L]
    (m : ℕ) (sL : L → ℕ) : IsFilteredStratification m L sL := by
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, fun x => isEmptyElim x, fun p => ?_, fun p => ?_,
    fun x => isEmptyElim x⟩
  · rw [Set.eq_empty_of_isEmpty {x | sL x ≤ p}]
    exact isClosed_empty
  · exact ⟨ChartedSpace.empty _ _⟩

/-- A discrete space is paracompact: the points refine every cover. -/
theorem paracompactSpace_of_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X] :
    ParacompactSpace X where
  locallyFinite_refinement α s _ hs := by
    refine ⟨X, fun x => {x}, fun _ => isOpen_discrete _, Set.iUnion_of_singleton X,
      fun x => ⟨{x}, (isOpen_discrete _).mem_nhds rfl, ?_⟩, fun x => ?_⟩
    · exact (Set.finite_singleton x).subset fun b ⟨z, hz, hz'⟩ =>
        (show z = b from hz).symm.trans hz'
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hs ▸ Set.mem_univ x)
      exact ⟨a, Set.singleton_subset_iff.2 ha⟩

/-- A discrete space is stratified by `0`. -/
theorem isFilteredStratification_discrete {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] : IsFilteredStratification 1 X fun _ => 0 := by
  rw [IsFilteredStratification]
  refine ⟨inferInstance, paracompactSpace_of_discrete, fun _ => Nat.one_pos, fun p => isClosed_discrete _,
    fun p => ?_, fun x V hV => ⟨⟨{x}, isOpen_discrete _⟩, ?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨ChartedSpace.ofDiscreteTopology⟩
    · have : IsEmpty {x : X // 0 = p} := ⟨fun x => hp.ne x.2⟩
      exact ⟨ChartedSpace.empty _ _⟩
  · exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hV)
  · have : Unique ((⟨{x}, isOpen_discrete _⟩ : Opens X)) :=
      inferInstanceAs (Unique ({x} : Set X))
    refine ⟨rfl, PEmpty.{u + 1}, inferInstance, inferInstance, PEmpty.elim, ?_⟩
    dsimp only
    have : Unique (EuclideanSpace ℝ (Fin 0) × OpenCone PEmpty.{u + 1}) :=
      ⟨⟨(0, OpenCone.apex)⟩, fun _ => Subsingleton.elim _ _⟩
    refine ⟨Homeomorph.homeomorphOfUnique _ _, ⟨Nat.one_pos, isFilteredStratification_isEmpty _ _⟩,
      fun y => ?_, Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (Homeomorph.homeomorphOfUnique _
      (EuclideanSpace ℝ (Fin 0) × OpenCone PEmpty.{u + 1}) y).2 OpenCone.apex]
    rfl

/-- The line, with coordinate in the Euclidean line. -/
noncomputable def lineToEuclidean : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

/-- An open interval about `x`, with the homeomorphism to the line that takes `x` to `0`. -/
noncomputable def ballHomeomorph (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (⟨Metric.ball x r, Metric.isOpen_ball⟩ : Opens ℝ) ≃ₜ ℝ :=
  ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source x r)).symm.trans
    ((OpenPartialHomeomorph.univBall x r).toHomeomorphSourceTarget.trans
      (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target x hr)))).symm.trans
    (Homeomorph.Set.univ ℝ)

/-- The centre of the interval goes to `0`. -/
theorem ballHomeomorph_center (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ballHomeomorph x hr ⟨x, Metric.mem_ball_self hr⟩ = 0 :=
  OpenPartialHomeomorph.univBall_symm_apply_center x r

/-- A short interval about a point of a one-dimensional stratum is a basic neighbourhood. -/
theorem isBasicNbhd_interval {P : ℕ → ∀ (L : Type) [TopologicalSpace L], (L → ℕ) → Prop}
    {s : ℝ → ℕ} {x r : ℝ} (hr : 0 < r) (hP : P 1 PEmpty.{1} PEmpty.elim) (hsx : s x = 1)
    (hs : ∀ y ∈ Metric.ball x r, s y = 1) :
    IsBasicNbhd P s ⟨Metric.ball x r, Metric.isOpen_ball⟩ x := by
  refine ⟨Metric.mem_ball_self hr, PEmpty.{1}, inferInstance, inferInstance, PEmpty.elim, ?_⟩
  rw [hsx]
  refine ⟨((ballHomeomorph x hr).trans lineToEuclidean).trans
      (Homeomorph.prodUnique _ (OpenCone PEmpty.{1})).symm, hP, fun y => ?_, ?_⟩
  · exact hs y y.2
  · refine Prod.ext ?_ rfl
    change lineToEuclidean (ballHomeomorph x hr ⟨x, Metric.mem_ball_self hr⟩) = 0
    rw [ballHomeomorph_center]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.map_zero

/-- The line is stratified by its dimension `1`. -/
theorem isFilteredStratification_line : IsFilteredStratification 2 ℝ fun _ => 1 := by
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, fun _ => one_lt_two, fun p => ?_, fun p => ?_,
    fun x V hV => ?_⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · simp [Nat.one_le_iff_ne_zero, hp.ne']
  · rcases eq_or_ne p 1 with rfl | hp
    · let ι : {x : ℝ // (1 : ℕ) = 1} → EuclideanSpace ℝ (Fin 1) := fun x => lineToEuclidean x.1
      have hι : IsOpenEmbedding ι := lineToEuclidean.isOpenEmbedding.comp
        (IsOpen.isOpenEmbedding_subtypeVal (s := {x : ℝ | (1 : ℕ) = 1}) (by simp))
      have : Nonempty {x : ℝ // (1 : ℕ) = 1} := ⟨⟨0, rfl⟩⟩
      exact ⟨hι.singletonChartedSpace⟩
    · have : IsEmpty {x : ℝ // 1 = p} := ⟨fun x => hp x.2.symm⟩
      exact ⟨ChartedSpace.empty _ _⟩
  · obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, hrV,
      isBasicNbhd_interval hr ⟨one_lt_two, isFilteredStratification_isEmpty _ _⟩ rfl
        fun _ _ => rfl⟩

end Topology
