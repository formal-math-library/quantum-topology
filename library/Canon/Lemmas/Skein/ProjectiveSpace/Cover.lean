/-
A manifold doubly covered by the three-sphere with antipodal fibres is projective space.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Manifold3.LensSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Manifolds doubly covered by the three-sphere

Let `π` be a local diffeomorphism of the unit sphere of `ℝ⁴` to a connected Hausdorff manifold
`M` whose fibres are the pairs of antipodal points.  Then `π` is onto, because its image is open
and compact, and it factors through the projection of the sphere onto projective space by a
bijection `Ψ`.  Near each point `Ψ` is `π` after a local inverse of the projection, and its
inverse is the projection after a local inverse of `π`: so `Ψ` is a diffeomorphism
(`Skein.RP3.exists_diffeomorph_of_cover`).
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The projection of the unit sphere of `ℝ⁴` onto projective space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_projectiveCover :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Manifold3.projectiveCover := by
  intro x
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Manifold3.unitSphereDiffeomorph.symm x :=
    Manifold3.unitSphereDiffeomorph.symm.isLocalDiffeomorph x
  obtain ⟨Φ, hΦ, heq⟩ := Manifold3.SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup
    (Manifold3.unitSphereDiffeomorph.symm x)
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (Manifold3.SphereQuotient.mk Quaternion.signSubgroup)
      (Manifold3.unitSphereDiffeomorph.symm x) :=
    ⟨{ toPartialEquiv := Φ.toPartialEquiv
       open_source := Φ.open_source
       open_target := Φ.open_target
       contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le le_top
       contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le le_top }, hΦ, heq⟩
  exact h1.comp (𝓡 3) _ h2

/-- **Projective space from a double cover.**  A connected Hausdorff manifold which the unit
sphere of `ℝ⁴` covers by a local diffeomorphism whose fibres are the pairs of antipodal points is
diffeomorphic to projective space, compatibly with the two projections of the sphere. -/
theorem exists_diffeomorph_of_cover {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] [ConnectedSpace M]
    (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (hπ : IsLocalDiffeomorph (𝓡 3) I ∞ π)
    (hfib : ∀ x y, π x = π y ↔ x = y ∨ x = -y) :
    ∃ Ψ : Space ≃ₘ^∞⟮𝓡 3, I⟯ M, ∀ x, Ψ (Manifold3.projectiveCover x) = π x := by
  have hp := isLocalDiffeomorph_projectiveCover
  -- the covering is onto: its image is open, compact and not empty
  have hsurj : Surjective π := by
    have hclopen : IsClopen (range π) :=
      ⟨(isCompact_range hπ.contMDiff.continuous).isClosed, hπ.isOpen_range⟩
    have hne : (range π).Nonempty := ⟨π ⟨EuclideanSpace.single 0 1, by simp⟩, mem_range_self _⟩
    exact range_eq_univ.1 (hclopen.eq_univ hne)
  -- the induced map of projective space
  set σ : Space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    surjInv Manifold3.projectiveCover_surjective with hσ
  have hσp : ∀ q, Manifold3.projectiveCover (σ q) = q :=
    surjInv_eq Manifold3.projectiveCover_surjective
  have hΨ : ∀ x, π (σ (Manifold3.projectiveCover x)) = π x := by
    intro x
    rcases Manifold3.projectiveCover_eq_iff.1 (hσp (Manifold3.projectiveCover x)) with h | h
    · exact (hfib _ _).2 (Or.inl h.symm)
    · exact (hfib _ _).2 (Or.inr (neg_eq_iff_eq_neg.2 h).symm)
  have hinj : Injective fun q => π (σ q) := by
    intro q q' h
    have h' : π (σ q) = π (σ q') := h
    rw [← hσp q, ← hσp q']
    rcases (hfib _ _).1 h' with h1 | h1
    · rw [h1]
    · rw [h1, Manifold3.projectiveCover_neg]
  have hsurj' : Surjective fun q => π (σ q) := by
    intro m
    obtain ⟨x, rfl⟩ := hsurj m
    exact ⟨Manifold3.projectiveCover x, hΨ x⟩
  set e : Space ≃ M := Equiv.ofBijective (fun q => π (σ q)) ⟨hinj, hsurj'⟩ with he
  have hex : ∀ x, e (Manifold3.projectiveCover x) = π x := hΨ
  have hsymm : ∀ x, e.symm (π x) = Manifold3.projectiveCover x := fun x => by
    rw [Equiv.symm_apply_eq, hex]
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, hex⟩
  · -- near `[x]` the map is `π` after a local inverse of the projection
    intro q
    obtain ⟨x, rfl⟩ := Manifold3.projectiveCover_surjective q
    have hinv : (hp x).localInverse (Manifold3.projectiveCover x) = x :=
      (hp x).localInverse_left_inv (hp x).localInverse_mem_target
    have h1 : ContMDiffAt (𝓡 3) I ∞ (π ∘ (hp x).localInverse) (Manifold3.projectiveCover x) :=
      ContMDiffAt.comp _ (by rw [hinv]; exact hπ.contMDiff x) (hp x).localInverse_contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hp x).localInverse_eventuallyEq_right] with y hy
    have hy' : Manifold3.projectiveCover ((hp x).localInverse y) = y := hy
    change e y = π ((hp x).localInverse y)
    rw [← hex, hy']
  · -- near `π x` the inverse is the projection after a local inverse of `π`
    intro m
    obtain ⟨x, rfl⟩ := hsurj m
    have hinv : (hπ x).localInverse (π x) = x :=
      (hπ x).localInverse_left_inv (hπ x).localInverse_mem_target
    have h1 : ContMDiffAt I (𝓡 3) ∞ (Manifold3.projectiveCover ∘ (hπ x).localInverse) (π x) :=
      ContMDiffAt.comp _ (by rw [hinv]; exact hp.contMDiff x) (hπ x).localInverse_contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hπ x).localInverse_eventuallyEq_right] with y hy
    have hy' : π ((hπ x).localInverse y) = y := hy
    change e.symm y = Manifold3.projectiveCover ((hπ x).localInverse y)
    rw [← hsymm, hy']

end Skein.RP3
