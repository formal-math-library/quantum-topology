import Canon.Lemmas.Port.Manifold.Glue

/-!
# Reparametrising the seam of a gluing

Precomposing both collars with a diffeomorphism of the seam manifold does not change the glued
space.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology Filter

noncomputable section

namespace Port.Manifold.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H Y₀] [IsManifold J ∞ Y₀]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {G₀ : CollarGluing J Y₀ W₁ W₂} {G : CollarGluing J Y W₁ W₂} {e : Y₀ ≃ₘ^∞⟮J, J⟯ Y}

/-- `G₀` is `G` with both collars precomposed with `e`. -/
def IsReparam (G₀ : CollarGluing J Y₀ W₁ W₂) (G : CollarGluing J Y W₁ W₂)
    (e : Y₀ ≃ₘ^∞⟮J, J⟯ Y) : Prop :=
  (∀ p, G₀.collar₁ p = G.collar₁ (e p.1, p.2)) ∧ ∀ p, G₀.collar₂ p = G.collar₂ (e p.1, p.2)

namespace IsReparam

variable (h : IsReparam G₀ G e)
include h

theorem collar₁_eq : ∀ p, G₀.collar₁ p = G.collar₁ (e p.1, p.2) :=
  h.1

theorem collar₂_eq : ∀ p, G₀.collar₂ p = G.collar₂ (e p.1, p.2) :=
  h.2

/-- The identification of the two glued spaces. -/
def toFun : G₀.Space → G.Space :=
  G₀.desc G.inl G.inr fun y ↦ by rw [h.collar₁_eq, h.collar₂_eq, G.inl_collar_zero]

/-- The inverse identification. -/
def invFun : G.Space → G₀.Space :=
  G.desc G₀.inl G₀.inr fun y ↦ by
    have := G₀.inl_collar_zero (e.symm y)
    rwa [h.collar₁_eq, h.collar₂_eq, e.apply_symm_apply] at this

theorem toFun_seam (q : Y₀ × ℝ) : h.toFun (G₀.seam q) = G.seam (e q.1, q.2) := by
  rcases le_total q.2 0 with hq | hq
  · simp [toFun, G₀.seam_of_nonpos hq, G.seam_of_nonpos (p := (e q.1, q.2)) hq, h.collar₁_eq]
  · simp [toFun, G₀.seam_of_nonneg hq, G.seam_of_nonneg (p := (e q.1, q.2)) hq, h.collar₂_eq]

theorem bijective_toFun : Bijective h.toFun :=
  ⟨LeftInverse.injective (g := h.invFun) fun p ↦ by
      rcases G₀.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl,
    RightInverse.surjective (g := h.invFun) fun p ↦ by
      rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl⟩

theorem isLocalDiffeomorph_toFun :
    IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ h.toFun := fun p ↦ by
  rcases G₀.exists_piece p with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨q, rfl⟩
  · refine (G₀.isLocalDiffeomorphAt_inl w.2).of_comp_localInverse ?_
    exact G.isLocalDiffeomorphAt_inl fun ⟨y, hy⟩ ↦
      w.2 ⟨e.symm y, by simpa [h.collar₁_eq] using hy⟩
  · refine (G₀.isLocalDiffeomorphAt_inr w.2).of_comp_localInverse ?_
    exact G.isLocalDiffeomorphAt_inr fun ⟨y, hy⟩ ↦
      w.2 ⟨e.symm y, by simpa [h.collar₂_eq] using hy⟩
  · refine (G₀.isLocalDiffeomorph_seam q).of_comp_localInverse ?_
    exact (((e.isLocalDiffeomorph q.1).prodMap'
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q.2)).comp _ _
        (G.isLocalDiffeomorph_seam _)).congr_of_eventuallyEq (Eventually.of_forall h.toFun_seam)

/-- Gluing with reparametrised collars gives a diffeomorphic space. -/
def diffeomorph : G₀.Space ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G.Space :=
  h.isLocalDiffeomorph_toFun.diffeomorphOfBijective h.bijective_toFun

end IsReparam

end Port.Manifold.CollarGluing
