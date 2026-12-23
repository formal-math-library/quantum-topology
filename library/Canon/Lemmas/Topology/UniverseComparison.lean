import Canon.Topology.GUniverse
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant

/-!
# Coordinate-free universes are universes

A coordinate-free `G`-universe `CoordinateFree.GUniverse G U` asks for one equivariant isometric
copy of every finite-dimensional invariant subspace in the orthogonal complement of any given
finite-dimensional subspace. Choosing such copies one after the other gives infinitely many
pairwise orthogonal copies, so the action of a coordinate-free universe is that of a universe
`Topology.GUniverse G U`.
-/

open scoped RealInnerProductSpace

namespace Topology.GUniverse

variable {G : Type*} [Group G] [TopologicalSpace G]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- In a coordinate-free universe a finite-dimensional invariant subspace has infinitely many
pairwise orthogonal invariant copies. -/
theorem exists_copies_of_coordinateFree (𝒰 : CoordinateFree.GUniverse G U) (V : Submodule ℝ U)
    [FiniteDimensional ℝ V] (hV : ∀ g, ∀ v ∈ V, 𝒰.act g v ∈ V) :
    ∃ W : ℕ → Submodule ℝ U, (∀ n g, ∀ w ∈ W n, 𝒰.act g w ∈ W n) ∧
      Pairwise (fun m n => W m ⟂ W n) ∧
      ∀ n, ∃ e : V ≃ₗ[ℝ] W n, ∀ g (v : V) (hv : 𝒰.act g v ∈ V),
        (e ⟨𝒰.act g v, hv⟩ : U) = 𝒰.act g (e v) := by
  have key : ∀ S : {S : Submodule ℝ U // FiniteDimensional ℝ S}, ∃ f : V →ₗᵢ[ℝ] U,
      (∀ g (v v' : V), (v' : U) = 𝒰.act g v → f v' = 𝒰.act g (f v)) ∧ ∀ v, f v ∈ S.1ᗮ :=
    fun S => 𝒰.exists_copy V S.1 inferInstance S.2 hV
  choose f hf hfS using key
  let next : {S : Submodule ℝ U // FiniteDimensional ℝ S} →
      {S : Submodule ℝ U // FiniteDimensional ℝ S} := fun S =>
    ⟨S.1 ⊔ LinearMap.range (f S).toLinearMap, by
      have := S.2
      infer_instance⟩
  let S : ℕ → {S : Submodule ℝ U // FiniteDimensional ℝ S} := fun n =>
    Nat.rec ⟨⊥, inferInstance⟩ (fun _ T => next T) n
  have hS : Monotone fun n => (S n).1 := monotone_nat_of_le_succ fun n => le_sup_left
  have hlt : ∀ m n, m < n → LinearMap.range (f (S m)).toLinearMap ⟂
      LinearMap.range (f (S n)).toLinearMap := fun m n hmn => by
    have h1 : LinearMap.range (f (S m)).toLinearMap ≤ (S n).1 :=
      (le_sup_right : _ ≤ (S (m + 1)).1).trans (hS hmn)
    have h2 : LinearMap.range (f (S n)).toLinearMap ≤ (S n).1ᗮ := by
      rintro _ ⟨v, rfl⟩
      exact hfS (S n) v
    exact (Submodule.isOrtho_orthogonal_right (S n).1).mono h1 h2
  refine ⟨fun n => LinearMap.range (f (S n)).toLinearMap, fun n g w hw => ?_, fun m n hmn => ?_,
    fun n => ⟨LinearEquiv.ofInjective (f (S n)).toLinearMap (f (S n)).injective,
      fun g v hv => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := hw
    exact ⟨⟨𝒰.act g v, hV g v v.2⟩, hf (S n) g v ⟨𝒰.act g v, hV g v v.2⟩ rfl⟩
  · rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt m n h
    · exact (hlt n m h).symm
  · exact hf (S n) g v ⟨𝒰.act g v, hv⟩ rfl

/-- The universe with the action of a coordinate-free universe. -/
noncomputable def ofCoordinateFree (𝒰 : CoordinateFree.GUniverse G U) : GUniverse G U where
  act := 𝒰.act
  continuous_act := 𝒰.continuous_act
  rank_eq := 𝒰.isUniverse.rank_eq_aleph0
  exists_mem u := by
    obtain ⟨V, hV, hinv, hle⟩ := 𝒰.exists_invariant_le (ℝ ∙ u) inferInstance
    exact ⟨V, hV, hinv, hle (Submodule.mem_span_singleton_self u)⟩
  topology := _
  topology_eq := rfl
  exists_trivial := by
    obtain ⟨u, hu0, hu⟩ := 𝒰.exists_fixed
    refine ⟨ℝ ∙ u, fun h => hu0 ((Submodule.span_singleton_eq_bot).1 h), fun g v hv => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hu]
  exists_copies V _ hfd hV := by
    have := hfd
    exact exists_copies_of_coordinateFree 𝒰 V hV

end Topology.GUniverse
