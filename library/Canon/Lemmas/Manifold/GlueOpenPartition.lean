/-
Gluing diffeomorphisms between the members of two open partitions.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Gluing diffeomorphisms along open partitions

Let `M` and `N` be manifolds, each partitioned into open subsets `V i`, respectively `W i`,
indexed by the same set: every point lies in exactly one member.  A family of diffeomorphisms
`e i : V i ≃ W i` is then the restriction of one diffeomorphism `M ≃ N`, and if every `e i`
preserves the restricted orientations, so does the glued diffeomorphism.  This is how a
diffeomorphism of a manifold with several components is assembled from diffeomorphisms of the
components.

## Main results

* `Manifold.exists_diffeomorph_of_open_partition`: the glued diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Gluing diffeomorphisms along open partitions.**  Let the manifolds `M` and `N` be
partitioned into open subsets `V i` and `W i`: every point lies in exactly one of them.  Then
diffeomorphisms `e i` from `V i` onto `W i` are the restrictions of one diffeomorphism from `M`
onto `N`; if each `e i` preserves the restrictions of orientations `oM` and `oN`, the glued
diffeomorphism carries `oM` to `oN`. -/
theorem exists_diffeomorph_of_open_partition {ι : Type*} (oM : Orientation I M)
    (oN : Orientation I N) (V : ι → Opens M) (W : ι → Opens N)
    (hV : ∀ x : M, ∃! i, x ∈ V i) (hW : ∀ y : N, ∃! i, y ∈ W i)
    (e : ∀ i, V i ≃ₘ^∞⟮I, I⟯ W i)
    (he : ∀ i, (oM.restrictOpens (V i)).Preserves (oN.restrictOpens (W i)) (e i)) :
    ∃ Φ : M ≃ₘ^∞⟮I, I⟯ N, oM.Preserves oN Φ ∧ ∀ (i : ι) (x : V i), Φ x = e i x := by
  classical
  choose idx hidx huniq using hV
  let Φ : M → N := fun x => (e (idx x) ⟨x, hidx x⟩ : N)
  -- the glued map on each member
  have hΦ' : ∀ (i : ι) (y : M) (hy : y ∈ V i), Φ y = e i ⟨y, hy⟩ := by
    intro i y hy
    obtain rfl : i = idx y := huniq y i hy
    rfl
  have hΦ : ∀ (i : ι) (x : V i), Φ x = e i x := fun i x => hΦ' i x x.2
  have hcomp : ∀ i, Φ ∘ (Subtype.val : V i → M) = (Subtype.val : W i → N) ∘ e i :=
    fun i => funext fun x => hΦ i x
  -- the two inclusions and the members' diffeomorphisms
  have hvalV : ∀ i, IsLocalDiffeomorph I I ∞ (Subtype.val : V i → M) :=
    fun i => isLocalDiffeomorph_subtype_val (V i)
  have hvalW : ∀ i, IsLocalDiffeomorph I I ∞ (Subtype.val : W i → N) :=
    fun i => isLocalDiffeomorph_subtype_val (W i)
  have hloc : IsLocalDiffeomorph I I ∞ Φ := by
    intro x
    have h1 : IsLocalDiffeomorphAt I I ∞ (Φ ∘ (Subtype.val : V (idx x) → M)) ⟨x, hidx x⟩ := by
      rw [hcomp]
      exact IsLocalDiffeomorphAt.comp I N ((e (idx x)).isLocalDiffeomorph _) (hvalW (idx x) _)
    exact isLocalDiffeomorphAt_of_comp_right (hvalV (idx x) ⟨x, hidx x⟩) h1
  have hinj : Function.Injective Φ := by
    intro x x' hxx'
    obtain ⟨i', hi', huW⟩ := hW (Φ x)
    have h1 : idx x = i' := huW _ (e (idx x) ⟨x, hidx x⟩).2
    have h2 : idx x' = i' := huW _ (by rw [hxx']; exact (e (idx x') ⟨x', hidx x'⟩).2)
    have hx : x ∈ V i' := h1 ▸ hidx x
    have hx' : x' ∈ V i' := h2 ▸ hidx x'
    have h3 : (e i' ⟨x, hx⟩ : N) = e i' ⟨x', hx'⟩ := by
      rw [← hΦ i' ⟨x, hx⟩, ← hΦ i' ⟨x', hx'⟩]
      exact hxx'
    exact congrArg Subtype.val ((e i').injective (Subtype.ext h3))
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨i, hi, -⟩ := hW y
    refine ⟨((e i).symm ⟨y, hi⟩ : M), ?_⟩
    rw [hΦ i ((e i).symm ⟨y, hi⟩), Diffeomorph.apply_symm_apply]
  refine ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, ?_, hΦ⟩
  intro x
  change oM.PreservesAt oN Φ x
  have hj : (oM.restrictOpens (V (idx x))).PreservesAt oM (Subtype.val : V (idx x) → M)
      ⟨x, hidx x⟩ := oM.restrictOpens_preserves (V (idx x)) _
  have hψj : (oM.restrictOpens (V (idx x))).PreservesAt oN
      (Φ ∘ (Subtype.val : V (idx x) → M)) ⟨x, hidx x⟩ := by
    rw [hcomp]
    exact Orientation.PreservesAt.comp (oN.restrictOpens_preserves (W (idx x)) _)
      (he (idx x) ⟨x, hidx x⟩)
      ((hvalW (idx x) _).mdifferentiableAt (by simp))
      (((e (idx x)).isLocalDiffeomorph _).mdifferentiableAt (by simp))
  exact Orientation.PreservesAt.of_comp_right hj hψj ((hloc x).mdifferentiableAt (by simp))
    ((hvalV (idx x) _).mdifferentiableAt (by simp))

end Manifold
