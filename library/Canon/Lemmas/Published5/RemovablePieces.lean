/-
Pieces of three-manifolds that may be thrown away in a surgery.
-/
import Canon.Lemmas.Published5.CappedClopen
import Canon.Lemmas.Published5.CutBall
import Canon.Published5.RicciSurgery.Removable

/-!
# Pieces that may be thrown away

* `Published5.isRemovable_of_bijective`: a union of components may be thrown away if they are
  standard pieces.
* `Published5.isRemovable_compl_top`: everything may be kept.
* `Published5.isRemovable_of_isCapped`: a ball may be thrown away.
-/

open scoped Manifold ContDiff
open Metric Set TopologicalSpace

universe u

namespace Published5

open RicciSurgery

/-- A union of components of a three-manifold may be thrown away if it is diffeomorphic to a
three-manifold `D` whose components are standard pieces. -/
theorem isRemovable_of_bijective {M D : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace D]
    [T2Space D] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) D] [IsManifold (𝓡 3) ∞ D] {U : Opens M}
    (hU : IsClosed (U : Set M)) {ψ : U → D} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (hψ' : Function.Bijective ψ)
    (h : ∀ C : Opens D, IsClosed (C : Set D) → IsConnected (C : Set D) → IsStandardPiece C) :
    IsRemovable U :=
  ⟨D, _, _, _, _, ψ, ⟨0, 2, fun i => i.elim0, fun i => i.elim0,
    isCapped_of_isClopen one_lt_two _ hU hψ hψ' _⟩, h⟩

/-- In a surgery everything may be kept. -/
theorem isRemovable_compl_top {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] :
    IsRemovable (Opens.interior ((⊤ : Opens M) : Set M)ᶜ) := by
  have h : IsEmpty (Opens.interior ((⊤ : Opens M) : Set M)ᶜ) := isEmpty_coe_sort.2 (by simp)
  exact isRemovable_of_bijective (by simp) (ψ := id) (fun p => isEmptyElim p) Function.bijective_id
    fun _ _ h => isEmptyElim h.nonempty.some

/-- A ball may be thrown away. -/
theorem isRemovable_of_isCapped {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K : Opens M} {ρ : ℝ}
    {ι : Type*} [Unique ι] {e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (h : IsCapped ρ (fun _ : ι => e) (Subtype.val : K → M) fun _ => c) :
    IsRemovable (Opens.interior (K : Set M)ᶜ) := by
  have hK : (K : Set M)ᶜ = c.symm '' closedBall 0 1 := by
    rw [c.symm_image_eq_source_inter_preimage
      ((closedBall_subset_ball h.one_lt).trans (h.cap_target default).ge)]
    exact (congrArg compl Subtype.range_coe.symm).trans (h.compl_range.trans (iUnion_const _))
  obtain ⟨ψ, e', c', hψ⟩ := exists_isCapped_ball (Fin 1) h.one_lt (h.cap_mem default)
    (h.cap_target default).ge (U := Opens.interior (K : Set M)ᶜ) (congrArg interior hK)
  exact ⟨_, _, _, _, _, ψ, ⟨1, ρ, _, _, hψ⟩,
    fun C hC hC' => .inl (isSphericalSpaceForm_of_isClosed hC hC'.nonempty)⟩

end Published5
