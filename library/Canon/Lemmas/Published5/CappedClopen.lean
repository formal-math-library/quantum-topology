/-
Surgery without necks.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Published5.RicciSurgery.Capped

/-!
# Surgery without necks

* `Published5.isCapped_of_isClopen`: if no neck is cut, then some components of a three-manifold are
  kept and the others are thrown away.
* `Published5.bijective_of_isCapped`: if a union of components is kept, then nothing is glued to it.
* `Published5.nonempty_diffeomorph_of_isCapped`: if everything is kept, then the three-manifold stays
  the same.
-/

open scoped Manifold ContDiff
open Set

namespace Published5

variable {M N ι : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Components of a three-manifold may be thrown away without cutting a neck. -/
theorem isCapped_of_isClopen [IsEmpty ι] {ρ : ℝ} (hρ : 1 < ρ)
    (e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {K : TopologicalSpace.Opens M}
    (hK : IsClosed (K : Set M)) {φ : K → N} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hφ' : Function.Bijective φ) (c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) :
    RicciSurgery.IsCapped ρ e φ c where
  one_lt := hρ
  neck_mem := isEmptyElim
  neck_target := isEmptyElim
  neck_disjoint := isEmptyElim
  neck_inter := isEmptyElim
  frontier_eq := by
    rw [iUnion_of_empty, (show IsClopen (K : Set M) from ⟨hK, K.isOpen⟩).frontier_eq]
  isLocalDiffeomorph := hφ
  injective := hφ'.injective
  cap_mem := isEmptyElim
  cap_target := isEmptyElim
  cap_eq := isEmptyElim
  compl_range := by rw [iUnion_of_empty, hφ'.surjective.range_eq, compl_univ]

/-- If the part that is kept is closed, then nothing is glued to it. -/
theorem bijective_of_isCapped {ρ : ℝ} {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {K : TopologicalSpace.Opens M} (hK : IsClosed (K : Set M)) {φ : K → N}
    {c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (h : RicciSurgery.IsCapped ρ e φ c) :
    Function.Bijective φ := by
  have : IsEmpty ι := ⟨fun i => by
    obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
    have hv' : v ∈ (e i).target := by
      rw [h.neck_target, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hv, not_le]
      exact ⟨h.one_lt, inv_lt_one_of_one_lt₀ h.one_lt⟩
    have hf : (e i).symm v ∈ frontier (K : Set M) := by
      rw [h.frontier_eq]
      refine mem_iUnion.2 ⟨i, (e i).map_target hv', ?_⟩
      rw [mem_preimage, (e i).right_inv hv', mem_sphere_zero_iff_norm, hv]
    rwa [(show IsClopen (K : Set M) from ⟨hK, K.isOpen⟩).frontier_eq] at hf⟩
  exact ⟨h.injective, range_eq_univ.1 (compl_empty_iff.1 (by rw [h.compl_range, iUnion_of_empty]))⟩

/-- If everything is kept, then the three-manifold stays the same. -/
theorem nonempty_diffeomorph_of_isCapped {ρ : ℝ}
    {e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {φ : (⊤ : TopologicalSpace.Opens M) → N}
    {c : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (h : RicciSurgery.IsCapped ρ e φ c) :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :=
  have hφ := bijective_of_isCapped isClosed_univ h
  ⟨IsLocalDiffeomorph.diffeomorphOfBijective (f := fun x => φ ⟨x, trivial⟩)
    (fun x => IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_codRestrict_opens
      (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph ⊤ (fun _ => trivial) x)
        (h.isLocalDiffeomorph _))
    ⟨fun _ _ h => congrArg Subtype.val (hφ.1 h), fun p => let ⟨x, hx⟩ := hφ.2 p; ⟨x, hx⟩⟩⟩

end Published5
