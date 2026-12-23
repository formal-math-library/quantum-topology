import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Gluing

/-!
# Formulas for the absorption of a cylinder

A cylinder gluing may be carried along a diffeomorphism of the glued space, and the absorbing map
of a cylinder glued at its top or at its bottom is given by two formulas on the collar.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold

section Map

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {Y W Z Z' : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace W] [ChartedSpace H' W] [TopologicalSpace Z] [ChartedSpace H' Z]
  [TopologicalSpace Z'] [ChartedSpace H' Z']
  {c : Y × EuclideanHalfSpace 1 → W} {j : W → Z} {σ : Y × ℝ → Z}
  {k : Y × Icc (0 : ℝ) 1 → Z}

/-- A cylinder gluing carried along a diffeomorphism of the glued space. -/
theorem IsCylinderGluing.map (h : IsCylinderGluing I J c j σ k)
    (e : Z ≃ₘ^∞⟮J, J⟯ Z') : IsCylinderGluing I J c (e ∘ j) (e ∘ σ) (e ∘ k) where
  collar_injective := h.collar_injective
  isLocalDiffeomorph_collar := h.isLocalDiffeomorph_collar
  isLocalDiffeomorphAt_left x hx :=
    IsLocalDiffeomorphAt.comp J Z' (h.isLocalDiffeomorphAt_left x hx) (e.isLocalDiffeomorph _)
  isLocalDiffeomorphAt_cylinder p hp :=
    IsLocalDiffeomorphAt.comp J Z' (h.isLocalDiffeomorphAt_cylinder p hp) (e.isLocalDiffeomorph _)
  isLocalDiffeomorph_seam := e.isLocalDiffeomorph.comp h.isLocalDiffeomorph_seam
  seam_neg y r hr := congrArg e (h.seam_neg y r hr)
  seam_pos y r hr := congrArg e (h.seam_pos y r hr)
  cover z := by
    rcases h.cover (e.symm z) with ⟨x, hx, hz⟩ | ⟨y, hz⟩ | ⟨p, hp, hz⟩
    exacts [.inl ⟨x, hx, e.eq_symm_apply.1 hz⟩, .inr (.inl ⟨y, e.eq_symm_apply.1 hz⟩),
      .inr (.inr ⟨p, hp, e.eq_symm_apply.1 hz⟩)]
  left_injOn := e.injective.comp_injOn h.left_injOn
  cylinder_injOn := e.injective.comp_injOn h.cylinder_injOn
  seam_injective := e.injective.comp h.seam_injective
  left_ne_seam x y hx he := h.left_ne_seam x y hx (e.injective he)
  left_ne_cylinder x p hx hp he := h.left_ne_cylinder x p hx hp (e.injective he)
  seam_ne_cylinder y p hp he := h.seam_ne_cylinder y p hp (e.injective he)

omit [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace Z'] in
/-- Absorbing commutes with maps of the glued space. -/
theorem absorbMap_comp (hc : Injective c) (f : Z → Z') (x : W) :
    absorbMap c (f ∘ j) (f ∘ σ) (f ∘ k) x = f (absorbMap c j σ k x) := by
  simp only [absorbMap]
  by_cases hx : ∃ p, c p = x
  · obtain ⟨p, rfl⟩ := hx
    rw [hc.extend_apply, hc.extend_apply, absorbCollar, absorbCollar]
    split_ifs <;> rfl
  · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ hx]
    rfl

end Map

namespace CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold J ∞ Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W]
  (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W) (hG : G.collar₁ = cylinderCollarTop Y)
include hG

/-- Below height one the absorbing map of a cylinder glued at its top lands in the cylinder. -/
theorem absorbMap_collar₂_of_lt_one {y : Y} {r : EuclideanHalfSpace 1}
    (hr : halfLineCoord r < 1) :
    absorbMap G.collar₂ G.inr (fun q => G.seam (q.1, -q.2))
        (fun p => G.inl (p.1, intervalFlip p.2)) (G.collar₂ (y, r)) =
      G.inl (y, intervalMk r) := by
  rw [(G.isCylinderGluing_inr hG).absorbMap_collar,
    (G.isCylinderGluing_inr hG).absorbCollar_of_lt_one (p := (y, r)) hr, intervalFlip_intervalFlip]

/-- From height one on the absorbing map of a cylinder glued at its top slides down the collar. -/
theorem absorbMap_collar₂_of_one_le {y : Y} {r : EuclideanHalfSpace 1}
    (hr : 1 ≤ halfLineCoord r) :
    absorbMap G.collar₂ G.inr (fun q => G.seam (q.1, -q.2))
        (fun p => G.inl (p.1, intervalFlip p.2)) (G.collar₂ (y, r)) =
      G.inr (G.collar₂ (y, halfLineMk (stretchDiffeomorph.symm (halfLineCoord r)))) := by
  rw [(G.isCylinderGluing_inr hG).absorbMap_collar]
  rcases hr.eq_or_lt with h | h
  · rw [absorbCollar_of_eq_one (p := (y, r)) h.symm, ← h,
      stretchDiffeomorph_symm_of_le one_le_two,
      G.seam_of_nonneg (p := (y, -(0 : ℝ))) (by simp)]
    simp
  · rw [(G.isCylinderGluing_inr hG).absorbCollar_of_one_lt (p := (y, r)) h]

omit hG in
/-- Below height one the absorbing map of a cylinder glued at its bottom lands in the cylinder. -/
theorem absorbMap_collar₁_of_lt_one (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) {y : Y} {r : EuclideanHalfSpace 1}
    (hr : halfLineCoord r < 1) :
    absorbMap G.collar₁ G.inl G.seam G.inr (G.collar₁ (y, r)) =
      G.inr (y, intervalFlip (intervalMk r)) := by
  rw [(G.isCylinderGluing_inl hG).absorbMap_collar,
    (G.isCylinderGluing_inl hG).absorbCollar_of_lt_one (p := (y, r)) hr]

omit hG in
/-- From height one on the absorbing map of a cylinder glued at its bottom slides down the
collar. -/
theorem absorbMap_collar₁_of_one_le (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) {y : Y} {r : EuclideanHalfSpace 1}
    (hr : 1 ≤ halfLineCoord r) :
    absorbMap G.collar₁ G.inl G.seam G.inr (G.collar₁ (y, r)) =
      G.inl (G.collar₁ (y, halfLineMk (stretchDiffeomorph.symm (halfLineCoord r)))) := by
  rw [(G.isCylinderGluing_inl hG).absorbMap_collar]
  rcases hr.eq_or_lt with h | h
  · rw [absorbCollar_of_eq_one (p := (y, r)) h.symm, ← h,
      stretchDiffeomorph_symm_of_le one_le_two, G.seam_of_nonpos (p := (y, (0 : ℝ))) le_rfl]
    simp
  · rw [(G.isCylinderGluing_inl hG).absorbCollar_of_one_lt (p := (y, r)) h]

end CollarGluing

end Canon.Manifold
