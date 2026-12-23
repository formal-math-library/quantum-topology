import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.Glue

/-!
# Gluing a cylinder onto a manifold with boundary

A cylinder `Y × [0, 1]` glued onto a collar at either of its ends can be absorbed: the glued space
is diffeomorphic to the manifold it was glued onto. The diffeomorphism is the inclusion away from
the collar, in particular near every other piece of the boundary, and carries the free collar of
the cylinder to the given collar.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]

omit [TopologicalSpace Y] in
theorem cylinderCollarBot_zero_ne_iff {p : Y × Icc (0 : ℝ) 1} :
    (∀ y, cylinderCollarBot Y (y, 0) ≠ p) ↔ 0 < (p.2 : ℝ) := by
  refine ⟨fun h => p.2.2.1.lt_of_ne fun h₀ => h p.1 ?_, fun h y hy => ?_⟩
  · rw [cylinderCollarBot_zero]
    exact Prod.ext rfl (Subtype.ext h₀)
  · rw [← hy, cylinderCollarBot_zero] at h
    exact lt_irrefl _ h

omit [TopologicalSpace Y] in
theorem cylinderCollarTop_zero_ne_iff {p : Y × Icc (0 : ℝ) 1} :
    (∀ y, cylinderCollarTop Y (y, 0) ≠ p) ↔ (p.2 : ℝ) < 1 := by
  refine ⟨fun h => p.2.2.2.lt_of_ne fun h₁ => h p.1 ?_, fun h y hy => ?_⟩
  · rw [cylinderCollarTop_zero]
    exact Prod.ext rfl (Subtype.ext h₁.symm)
  · rw [← hy, cylinderCollarTop_zero] at h
    exact lt_irrefl _ h

/-- The absorbing map is `j` on a uniform piece of any collar whose zero section avoids the
collar used for gluing. -/
theorem IsCylinderGluing.exists_absorbMap_eq_left {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) Z]
    {c : Y × EuclideanHalfSpace 1 → W} {j : W → Z} {σ : Y × ℝ → Z}
    {k : Y × Icc (0 : ℝ) 1 → Z} (h : IsCylinderGluing J (J.prod (𝓡∂ 1)) c j σ k)
    [CompactSpace Y] [T2Space W] {Y' : Type*} [TopologicalSpace Y'] [CompactSpace Y']
    {c' : Y' × EuclideanHalfSpace 1 → W} (hc' : Continuous c')
    (h₀ : ∀ y, c' (y, 0) ∉ range c) :
    ∃ ε > 0, ∀ y s, halfLineCoord s < ε → absorbMap c j σ k (c' (y, s)) = j (c' (y, s)) := by
  have hcpt : IsCompact {p : Y × EuclideanHalfSpace 1 | halfLineCoord p.2 ≤ 5} := by
    refine ((isCompact_univ (X := Y)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).image
      continuous_halfLineMk)).of_isClosed_subset
      (isClosed_le (continuous_halfLineCoord.comp continuous_snd) continuous_const) ?_
    exact fun p hp => ⟨mem_univ _, _, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩
  have hclosed := (hcpt.image h.isLocalDiffeomorph_collar.isLocalHomeomorph.continuous).isClosed
  obtain ⟨ε, hε, hsub⟩ := exists_collar_subset hc' hclosed.isOpen_compl
    fun y hy => h₀ y (image_subset_range _ _ hy)
  exact ⟨ε, hε, fun y s hs => h.absorbMap_eq_left (hsub y s hs)⟩

namespace CollarGluing

variable [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W]

/-- A cylinder glued at its bottom. -/
theorem isCylinderGluing_inl (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) :
    IsCylinderGluing J (J.prod (𝓡∂ 1)) G.collar₁ G.inl G.seam G.inr := by
  have haway₁ : ∀ {w : W}, (∀ y, G.collar₁ (y, 0) ≠ w) → w ∈ G.away₁ :=
    fun hw ⟨y, hy⟩ => hw y hy
  have haway₂ : ∀ {p : Y × Icc (0 : ℝ) 1}, 0 < (p.2 : ℝ) → p ∈ G.away₂ :=
    fun {p} hp ⟨y, hy⟩ => cylinderCollarBot_zero_ne_iff.2 hp y (hG ▸ hy)
  refine
    { collar_injective := G.injective₁
      isLocalDiffeomorph_collar := G.isLocalDiffeomorph₁
      isLocalDiffeomorphAt_left := fun w hw => G.isLocalDiffeomorphAt_inl (haway₁ hw)
      isLocalDiffeomorphAt_cylinder := fun p hp => G.isLocalDiffeomorphAt_inr (haway₂ hp)
      isLocalDiffeomorph_seam := G.isLocalDiffeomorph_seam
      seam_neg := fun y r hr => ?_
      seam_pos := fun y r hr => ?_
      cover := fun z => ?_
      left_injOn := G.inl_injective.injOn
      cylinder_injOn := G.inr_injective.injOn
      seam_injective := fun y y' h => congrArg Prod.fst (G.seam_injective h)
      left_ne_seam := fun w y hw h => ?_
      left_ne_cylinder := fun w p hw _ => G.inl_ne_inr (haway₁ hw)
      seam_ne_cylinder := fun y p hp h => ?_ }
  · rw [G.seam_of_nonpos (by simpa using hr.le)]
    simp
  · rw [G.seam_of_nonneg (by simpa using hr.le), hG]
    rfl
  · rcases G.exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨p, rfl⟩
    · by_cases hw : ∀ y, G.collar₁ (y, 0) ≠ w
      · exact .inl ⟨w, hw, rfl⟩
      · push Not at hw
        obtain ⟨y, rfl⟩ := hw
        exact .inr (.inl ⟨y, by simp [G.inl_collar₁]⟩)
    · by_cases hp : 0 < (p.2 : ℝ)
      · exact .inr (.inr ⟨p, hp, rfl⟩)
      · have hp' : p = cylinderCollarBot Y (p.1, 0) := by
          rw [cylinderCollarBot_zero]
          exact Prod.ext rfl (Subtype.ext (le_antisymm (not_lt.1 hp) p.2.2.1))
        refine .inr (.inl ⟨p.1, ?_⟩)
        conv_rhs => rw [hp', ← hG, G.inr_collar₂]
        simp
  · obtain ⟨-, he⟩ := G.seam_eq_inl h.symm
    exact hw y (by simpa [halfLineMk_of_nonpos] using he)
  · obtain ⟨-, he⟩ := G.seam_eq_inr h
    exact cylinderCollarBot_zero_ne_iff.2 hp y (by simpa [hG, halfLineMk_of_nonpos] using he)

/-- A cylinder glued at its top: the seam and the cylinder are turned over. -/
theorem isCylinderGluing_inr (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W)
    (hG : G.collar₁ = cylinderCollarTop Y) :
    IsCylinderGluing J (J.prod (𝓡∂ 1)) G.collar₂ G.inr (fun q => G.seam (q.1, -q.2))
      (fun p => G.inl (p.1, intervalFlip p.2)) := by
  have haway₂ : ∀ {w : W}, (∀ y, G.collar₂ (y, 0) ≠ w) → w ∈ G.away₂ :=
    fun hw ⟨y, hy⟩ => hw y hy
  have hflip : ∀ {p : Y × Icc (0 : ℝ) 1}, 0 < (p.2 : ℝ) →
      ∀ y, cylinderCollarTop Y (y, 0) ≠ (p.1, intervalFlip p.2) := fun {p} hp =>
    cylinderCollarTop_zero_ne_iff.2 (by simpa using hp)
  have hid : IsLocalDiffeomorph J J ∞ (id : Y → Y) :=
    (Diffeomorph.refl J Y ∞).isLocalDiffeomorph
  refine
    { collar_injective := G.injective₂
      isLocalDiffeomorph_collar := G.isLocalDiffeomorph₂
      isLocalDiffeomorphAt_left := fun w hw => G.isLocalDiffeomorphAt_inr (haway₂ hw)
      isLocalDiffeomorphAt_cylinder := fun p hp => ?_
      isLocalDiffeomorph_seam := ?_
      seam_neg := fun y r hr => ?_
      seam_pos := fun y r hr => ?_
      cover := fun z => ?_
      left_injOn := G.inr_injective.injOn
      cylinder_injOn := (G.inl_injective.comp
        (injective_id.prodMap intervalFlip.injective)).injOn
      seam_injective := fun y y' h => congrArg Prod.fst (G.seam_injective h)
      left_ne_seam := fun w y hw h => ?_
      left_ne_cylinder := fun w p hw _ => G.inr_ne_inl (haway₂ hw)
      seam_ne_cylinder := fun y p hp h => ?_ }
  · exact IsLocalDiffeomorphAt.comp (J.prod (𝓡∂ 1)) G.Space
      ((hid p.1).prodMap (intervalFlip.isLocalDiffeomorph p.2))
      (G.isLocalDiffeomorphAt_inl fun ⟨y, hy⟩ => hflip hp y (hG ▸ hy))
  · exact G.isLocalDiffeomorph_seam.comp
      (hid.prodMap (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph)
  · simp only [neg_neg]
    rw [G.seam_of_nonneg (by simpa using hr.le)]
  · rw [G.seam_of_nonpos (by simpa using hr.le), hG]
    simp [cylinderCollarTop_apply]
  · rcases G.exists_inl_or_inr z with ⟨p, rfl⟩ | ⟨w, rfl⟩
    · by_cases hp : (p.2 : ℝ) < 1
      · exact .inr (.inr ⟨(p.1, intervalFlip p.2), by simpa using hp, by simp⟩)
      · have hp' : p = cylinderCollarTop Y (p.1, 0) := by
          rw [cylinderCollarTop_zero]
          exact Prod.ext rfl (Subtype.ext (le_antisymm p.2.2.2 (not_lt.1 hp)))
        refine .inr (.inl ⟨p.1, ?_⟩)
        conv_rhs => rw [hp', ← hG, G.inl_collar₁]
        simp
    · by_cases hw : ∀ y, G.collar₂ (y, 0) ≠ w
      · exact .inl ⟨w, hw, rfl⟩
      · push Not at hw
        obtain ⟨y, rfl⟩ := hw
        exact .inr (.inl ⟨y, by simp [G.inr_collar₂]⟩)
  · obtain ⟨-, he⟩ := G.seam_eq_inr h.symm
    exact hw y (by simpa [halfLineMk_of_nonpos] using he)
  · obtain ⟨-, he⟩ := G.seam_eq_inl h
    exact hflip hp y (by simpa [hG, halfLineMk_of_nonpos] using he)

/-- Absorbing a cylinder glued at its bottom carries the collar to the top of the cylinder. -/
theorem absorbMap_collar₁ (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) {y : Y} {s : EuclideanHalfSpace 1}
    (hs : halfLineCoord s ≤ 1 / 16) :
    absorbMap G.collar₁ G.inl G.seam G.inr (G.collar₁ (y, s)) =
      G.inr (cylinderCollarTop Y (y, s)) :=
  (G.isCylinderGluing_inl hG).absorbMap_collar_eq_top hs

/-- Absorbing a cylinder glued at its top carries the collar to the bottom of the cylinder. -/
theorem absorbMap_collar₂ (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W)
    (hG : G.collar₁ = cylinderCollarTop Y) {y : Y} {s : EuclideanHalfSpace 1}
    (hs : halfLineCoord s ≤ 1 / 16) :
    absorbMap G.collar₂ G.inr (fun q => G.seam (q.1, -q.2))
        (fun p => G.inl (p.1, intervalFlip p.2)) (G.collar₂ (y, s)) =
      G.inl (cylinderCollarBot Y (y, s)) := by
  rw [(G.isCylinderGluing_inr hG).absorbMap_collar_eq_top hs]
  simp [cylinderCollarTop_apply, cylinderCollarBot_apply]

end CollarGluing

end Canon.Manifold
