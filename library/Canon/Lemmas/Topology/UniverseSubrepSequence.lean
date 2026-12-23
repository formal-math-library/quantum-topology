/-
An exhausting sequence of nonzero subrepresentations of a universe.
-/
import Canon.Topology.GUniverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Exhausting a `G`-universe by subrepresentations

A `G`-universe `U` has countably infinite dimension, is the union of its finite-dimensional
`G`-invariant subspaces and contains a nonzero fixed vector.  Hence there is an expanding sequence
of nonzero finite-dimensional `G`-invariant subspaces of `U` such that every finite-dimensional
subspace of `U` lies in one of its terms.  Colimits over the nonzero finite-dimensional
subrepresentations of `U` are computed along such a sequence.
-/

namespace Topology.GUniverse

variable {G : Type*} [Group G] [TopologicalSpace G] {U : Type*} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The sum of two `G`-invariant subspaces is `G`-invariant. -/
theorem act_mem_sup (𝒰 : GUniverse G U) {V W : Submodule ℝ U}
    (hV : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) (hW : ∀ g, ∀ v ∈ W, 𝒰.act g v ∈ W) (g : G) :
    ∀ v ∈ V ⊔ W, 𝒰.act g v ∈ V ⊔ W := fun v hv ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hV g a ha) (hW g b hb)

/-- A finite sum of `G`-invariant subspaces is `G`-invariant. -/
theorem act_mem_finset_sup (𝒰 : GUniverse G U) {ι : Type*} (V : ι → Submodule ℝ U)
    (hV : ∀ i g, ∀ v ∈ V i, 𝒰.act g v ∈ V i) (s : Finset ι) :
    ∀ g, ∀ v ∈ s.sup V, 𝒰.act g v ∈ s.sup V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g v hv
    rw [Finset.sup_empty, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact 𝒰.act_mem_sup (hV i) ih

/-- A universe has an expanding sequence of nonzero finite-dimensional `G`-invariant subspaces
such that every finite-dimensional subspace lies in one of its terms. -/
theorem exists_monotone_subrep_seq (𝒰 : GUniverse G U) :
    ∃ A : ℕ → Submodule ℝ U, Monotone A ∧
      (∀ n, A n ≠ ⊥ ∧ FiniteDimensional ℝ (A n) ∧ ∀ g, ∀ v ∈ A n, 𝒰.act g v ∈ A n) ∧
      ∀ W : Submodule ℝ U, FiniteDimensional ℝ W → ∃ n, W ≤ A n := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ U
  have hι : Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ U) = Cardinal.aleph0 := by
    simpa only [Cardinal.lift_id, 𝒰.rank_eq] using b.mk_eq_rank
  have : Countable (Module.Basis.ofVectorSpaceIndex ℝ U) := Cardinal.mk_le_aleph0_iff.1 hι.le
  have : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ U) :=
    Cardinal.mk_ne_zero_iff.1 (hι ▸ Cardinal.aleph0_ne_zero)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Module.Basis.ofVectorSpaceIndex ℝ U)
  obtain ⟨T, hT, hfix⟩ := 𝒰.exists_trivial
  obtain ⟨u₀, hu₀T, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  choose V hVfd hVinv hVmem using fun n ↦ 𝒰.exists_mem (b (f n))
  have hline : ∀ g, ∀ v ∈ ℝ ∙ u₀, 𝒰.act g v ∈ ℝ ∙ u₀ := fun g v hv ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hfix g u₀ hu₀T]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmono : Monotone fun n ↦ (ℝ ∙ u₀) ⊔ (Finset.range n).sup V := fun m n h ↦
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono h)) _
  have hmem : ∀ x : U, ∃ n, x ∈ (ℝ ∙ u₀) ⊔ (Finset.range n).sup V := fun x ↦ by
    have hspan : Submodule.span ℝ (Set.range (b ∘ f)) ≤
        ⨆ n, (ℝ ∙ u₀) ⊔ (Finset.range n).sup V :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun n ↦ Submodule.mem_iSup_of_mem (n + 1)
        (Submodule.mem_sup_right ((Finset.le_sup (f := V) (Finset.self_mem_range_succ n))
          (hVmem n))))
    rw [hf.range_comp, b.span_eq] at hspan
    exact (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 (hspan Submodule.mem_top)
  refine ⟨_, hmono, fun n ↦ ⟨fun h ↦ hu₀ ?_, ?_, 𝒰.act_mem_sup hline
    (𝒰.act_mem_finset_sup V hVinv _)⟩, fun W hW ↦ ?_⟩
  · exact (Submodule.mem_bot ℝ).1 (h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · have := hVfd
    infer_instance
  · obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional W).2 hW
    choose N hN using hmem
    refine ⟨S.sup N, ?_⟩
    rw [← hS]
    exact Submodule.span_le.2 fun x hx ↦ hmono (Finset.le_sup hx) (hN x)

end Topology.GUniverse
