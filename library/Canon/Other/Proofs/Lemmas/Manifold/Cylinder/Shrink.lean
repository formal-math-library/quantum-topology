import Canon.Other.Proofs.Lemmas.Manifold.Collar.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation

/-!
# Absorbing a cylinder inside a short collar

A glued cylinder can be absorbed inside any short piece of the collar it is glued onto. Done this
way the absorption commutes with every map that carries the short pieces into each other.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology Filter

noncomputable section

namespace Canon.Manifold.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂] {δ : ℝ}

omit [IsManifold J ∞ Y] in
theorem isLocalDiffeomorph_comp_shrink {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] {c : Y × EuclideanHalfSpace 1 → W}
    (hc : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ c) (hδ : 0 < δ) :
    IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (c ∘ Prod.map id (shrinkCoord δ)) :=
  hc.comp ((Diffeomorph.refl J Y ∞).isLocalDiffeomorph.prodMap
    (isLocalDiffeomorph_shrinkCoord hδ))

/-- A gluing with the first collar shrunk. -/
def shrink₁ (G : CollarGluing J Y W₁ W₂) (hδ : 0 < δ) : CollarGluing J Y W₁ W₂ where
  collar₁ := G.collar₁ ∘ Prod.map id (shrinkCoord δ)
  collar₂ := G.collar₂
  injective₁ := G.injective₁.comp (injective_id.prodMap (shrinkCoord_injective hδ))
  injective₂ := G.injective₂
  isLocalDiffeomorph₁ := isLocalDiffeomorph_comp_shrink G.isLocalDiffeomorph₁ hδ
  isLocalDiffeomorph₂ := G.isLocalDiffeomorph₂
  isClosed₁ := by simpa [shrinkCoord_zero hδ] using G.isClosed₁
  isClosed₂ := G.isClosed₂

/-- A gluing with the second collar shrunk. -/
def shrink₂ (G : CollarGluing J Y W₁ W₂) (hδ : 0 < δ) : CollarGluing J Y W₁ W₂ where
  collar₁ := G.collar₁
  collar₂ := G.collar₂ ∘ Prod.map id (shrinkCoord δ)
  injective₁ := G.injective₁
  injective₂ := G.injective₂.comp (injective_id.prodMap (shrinkCoord_injective hδ))
  isLocalDiffeomorph₁ := G.isLocalDiffeomorph₁
  isLocalDiffeomorph₂ := isLocalDiffeomorph_comp_shrink G.isLocalDiffeomorph₂ hδ
  isClosed₁ := G.isClosed₁
  isClosed₂ := by simpa [shrinkCoord_zero hδ] using G.isClosed₂

theorem eventually_shrinkCoord_eq (hδ : 0 < δ) (y : Y) :
    ∀ᶠ p : Y × EuclideanHalfSpace 1 in 𝓝 (y, 0), Prod.map id (shrinkCoord δ) p = p := by
  have hc := (continuous_halfLineCoord.comp (continuous_snd (X := Y))).tendsto' (y, 0) 0
    (by simp)
  filter_upwards [hc.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 8 by linarith))] with p hp
  exact Prod.ext rfl (shrinkCoord_of_le hδ (le_of_lt hp))

/-- Shrinking the first collar gives a diffeomorphic space. -/
def shrink₁Diffeomorph (G : CollarGluing J Y W₁ W₂) (hδ : 0 < δ) :
    (G.shrink₁ hδ).Space ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G.Space :=
  congr (G := G.shrink₁ hδ) (G' := G) (φ := Diffeomorph.refl _ W₁ ∞) (ψ := Diffeomorph.refl _ W₂ ∞)
    (fun y ↦ (eventually_shrinkCoord_eq hδ y).mono fun _ hp ↦ congrArg G.collar₁ hp)
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl

/-- Shrinking the second collar gives a diffeomorphic space. -/
def shrink₂Diffeomorph (G : CollarGluing J Y W₁ W₂) (hδ : 0 < δ) :
    (G.shrink₂ hδ).Space ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G.Space :=
  congr (G := G.shrink₂ hδ) (G' := G) (φ := Diffeomorph.refl _ W₁ ∞) (ψ := Diffeomorph.refl _ W₂ ∞)
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
    fun y ↦ (eventually_shrinkCoord_eq hδ y).mono fun _ hp ↦ congrArg G.collar₂ hp

section Absorb

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W] [CompactSpace Y] [T2Space W]

/-- A cylinder glued at its bottom, absorbed within height `δ` of the collar. -/
def absorbInl (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1)) (hG : G.collar₂ = cylinderCollarBot Y)
    (hδ : 0 < δ) : W ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G.Space :=
  ((G.shrink₁ hδ).isCylinderGluing_inl hG).absorbDiffeomorph.trans (G.shrink₁Diffeomorph hδ)

/-- A cylinder glued at its top, absorbed within height `δ` of the collar. -/
def absorbInr (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W) (hG : G.collar₁ = cylinderCollarTop Y)
    (hδ : 0 < δ) : W ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G.Space :=
  ((G.shrink₂ hδ).isCylinderGluing_inr hG).absorbDiffeomorph.trans (G.shrink₂Diffeomorph hδ)

theorem eventually_absorbInl_collar (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) (hδ : 0 < δ) (y : Y) :
    ∀ᶠ p in 𝓝 (y, 0), G.absorbInl hG hδ (G.collar₁ p) = G.inr (cylinderCollarTop Y p) := by
  have hc := (continuous_halfLineCoord.comp (continuous_snd (X := Y))).tendsto' (y, 0) 0
    (by simp)
  filter_upwards [eventually_shrinkCoord_eq hδ y,
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with p hp hp'
  have h : absorbMap (G.shrink₁ hδ).collar₁ (G.shrink₁ hδ).inl (G.shrink₁ hδ).seam
      (G.shrink₁ hδ).inr ((G.shrink₁ hδ).collar₁ (p.1, p.2)) =
        (G.shrink₁ hδ).inr (cylinderCollarTop Y (p.1, p.2)) :=
    (G.shrink₁ hδ).absorbMap_collar₁ hG (le_of_lt hp')
  change G.shrink₁Diffeomorph hδ (absorbMap (G.shrink₁ hδ).collar₁ _ _ _ (G.collar₁ p)) = _
  rw [show G.collar₁ p = (G.shrink₁ hδ).collar₁ (p.1, p.2) from (congrArg G.collar₁ hp).symm, h]
  rfl

theorem eventually_absorbInr_collar (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W)
    (hG : G.collar₁ = cylinderCollarTop Y) (hδ : 0 < δ) (y : Y) :
    ∀ᶠ p in 𝓝 (y, 0), G.absorbInr hG hδ (G.collar₂ p) = G.inl (cylinderCollarBot Y p) := by
  have hc := (continuous_halfLineCoord.comp (continuous_snd (X := Y))).tendsto' (y, 0) 0
    (by simp)
  filter_upwards [eventually_shrinkCoord_eq hδ y,
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with p hp hp'
  have h := (G.shrink₂ hδ).absorbMap_collar₂ hG (y := p.1) (s := p.2) (le_of_lt hp')
  change G.shrink₂Diffeomorph hδ (absorbMap (G.shrink₂ hδ).collar₂ _ _ _ (G.collar₂ p)) = _
  rw [show G.collar₂ p = (G.shrink₂ hδ).collar₂ (p.1, p.2) from (congrArg G.collar₂ hp).symm, h]
  rfl

theorem eventually_absorbInl_left (G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1))
    (hG : G.collar₂ = cylinderCollarBot Y) (hδ : 0 < δ) {Y' : Type*} [TopologicalSpace Y']
    [CompactSpace Y'] {c : Y' × EuclideanHalfSpace 1 → W} (hc : Continuous c)
    (h₀ : ∀ y, c (y, 0) ∉ range G.collar₁) (y : Y') :
    ∀ᶠ p in 𝓝 (y, 0), G.absorbInl hG hδ (c p) = G.inl (c p) := by
  obtain ⟨ε, hε, h⟩ := ((G.shrink₁ hδ).isCylinderGluing_inl hG).exists_absorbMap_eq_left hc
    fun y hy ↦ h₀ y (range_comp_subset_range _ _ hy)
  filter_upwards [((continuous_halfLineCoord.comp (continuous_snd (X := Y'))).tendsto' (y, 0) 0
    (by simp)).eventually (gt_mem_nhds hε)] with p hp
  exact congrArg (G.shrink₁Diffeomorph hδ) (h p.1 p.2 hp)

theorem eventually_absorbInr_left (G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W)
    (hG : G.collar₁ = cylinderCollarTop Y) (hδ : 0 < δ) {Y' : Type*} [TopologicalSpace Y']
    [CompactSpace Y'] {c : Y' × EuclideanHalfSpace 1 → W} (hc : Continuous c)
    (h₀ : ∀ y, c (y, 0) ∉ range G.collar₂) (y : Y') :
    ∀ᶠ p in 𝓝 (y, 0), G.absorbInr hG hδ (c p) = G.inr (c p) := by
  obtain ⟨ε, hε, h⟩ := ((G.shrink₂ hδ).isCylinderGluing_inr hG).exists_absorbMap_eq_left hc
    fun y hy ↦ h₀ y (range_comp_subset_range _ _ hy)
  filter_upwards [((continuous_halfLineCoord.comp (continuous_snd (X := Y'))).tendsto' (y, 0) 0
    (by simp)).eventually (gt_mem_nhds hε)] with p hp
  exact congrArg (G.shrink₂Diffeomorph hδ) (h p.1 p.2 hp)

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y']
  [IsManifold J' ∞ Y'] [CompactSpace Y']
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace (ModelProd H' (EuclideanHalfSpace 1)) W']
  [IsManifold (J'.prod (𝓡∂ 1)) ∞ W'] [T2Space W']

/-- Absorbing at the bottom commutes with maps respecting the short pieces of the collars. -/
theorem absorbInl_map {G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1)}
    (hG : G.collar₂ = cylinderCollarBot Y) {G' : CollarGluing J' Y' W' (Y' × Icc (0 : ℝ) 1)}
    (hG' : G'.collar₂ = cylinderCollarBot Y') (hδ : 0 < δ) {f : W → W'} {e : Y → Y'}
    {Ω : G.Space → G'.Space} (hl : ∀ w, Ω (G.inl w) = G'.inl (f w))
    (hr : ∀ p, Ω (G.inr p) = G'.inr (e p.1, p.2))
    (hc : ∀ y t, halfLineCoord t < δ → f (G.collar₁ (y, t)) = G'.collar₁ (e y, t))
    (hrange : ∀ w y t, halfLineCoord t < δ → G'.collar₁ (y, t) = f w →
      ∃ y₀, G.collar₁ (y₀, t) = w) (w : W) :
    G'.absorbInl hG' hδ (f w) = Ω (G.absorbInl hG hδ w) := by
  change G'.shrink₁Diffeomorph hδ (absorbMap (G'.shrink₁ hδ).collar₁ _ _ _ (f w)) =
    Ω (G.shrink₁Diffeomorph hδ (absorbMap (G.shrink₁ hδ).collar₁ _ _ _ w))
  have hlt := halfLineCoord_shrinkCoord_lt hδ
  by_cases h : ∃ p, (G.shrink₁ hδ).collar₁ p = w
  · obtain ⟨⟨y, s⟩, rfl⟩ := h
    rw [show f ((G.shrink₁ hδ).collar₁ (y, s)) = (G'.shrink₁ hδ).collar₁ (e y, s) from
      hc y _ (hlt s), ((G.shrink₁ hδ).isCylinderGluing_inl hG).absorbMap_collar,
      ((G'.shrink₁ hδ).isCylinderGluing_inl hG').absorbMap_collar]
    unfold absorbCollar
    dsimp only
    split_ifs
    · rcases le_total (absorbCoord (halfLineCoord s)) 0 with hv | hv
      · rw [(G.shrink₁ hδ).seam_of_nonpos (p := (y, absorbCoord (halfLineCoord s))) hv,
          (G'.shrink₁ hδ).seam_of_nonpos (p := (e y, absorbCoord (halfLineCoord s))) hv]
        exact ((hl _).trans (congrArg G'.inl (hc y _ (hlt _)))).symm
      · rw [(G.shrink₁ hδ).seam_of_nonneg (p := (y, absorbCoord (halfLineCoord s))) hv,
          (G'.shrink₁ hδ).seam_of_nonneg (p := (e y, absorbCoord (halfLineCoord s))) hv]
        change G'.inr (G'.collar₂ _) = Ω (G.inr (G.collar₂ _))
        rw [hr, hG, hG']
        rfl
    · exact (hr (y, intervalFlip (intervalMk s))).symm
  · have h' : ¬∃ p, (G'.shrink₁ hδ).collar₁ p = f w := fun ⟨⟨y, s⟩, hp⟩ ↦ by
      obtain ⟨y₀, hy₀⟩ := hrange w y _ (hlt s) hp
      exact h ⟨(y₀, s), hy₀⟩
    rw [absorbMap, absorbMap, Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h]
    exact (hl w).symm

/-- Absorbing at the top commutes with maps respecting the short pieces of the collars. -/
theorem absorbInr_map {G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W}
    (hG : G.collar₁ = cylinderCollarTop Y) {G' : CollarGluing J' Y' (Y' × Icc (0 : ℝ) 1) W'}
    (hG' : G'.collar₁ = cylinderCollarTop Y') (hδ : 0 < δ) {f : W → W'} {e : Y → Y'}
    {Ω : G.Space → G'.Space} (hl : ∀ p, Ω (G.inl p) = G'.inl (e p.1, p.2))
    (hr : ∀ w, Ω (G.inr w) = G'.inr (f w))
    (hc : ∀ y t, halfLineCoord t < δ → f (G.collar₂ (y, t)) = G'.collar₂ (e y, t))
    (hrange : ∀ w y t, halfLineCoord t < δ → G'.collar₂ (y, t) = f w →
      ∃ y₀, G.collar₂ (y₀, t) = w) (w : W) :
    G'.absorbInr hG' hδ (f w) = Ω (G.absorbInr hG hδ w) := by
  change G'.shrink₂Diffeomorph hδ (absorbMap (G'.shrink₂ hδ).collar₂ _ _ _ (f w)) =
    Ω (G.shrink₂Diffeomorph hδ (absorbMap (G.shrink₂ hδ).collar₂ _ _ _ w))
  have hlt := halfLineCoord_shrinkCoord_lt hδ
  by_cases h : ∃ p, (G.shrink₂ hδ).collar₂ p = w
  · obtain ⟨⟨y, s⟩, rfl⟩ := h
    rw [show f ((G.shrink₂ hδ).collar₂ (y, s)) = (G'.shrink₂ hδ).collar₂ (e y, s) from
      hc y _ (hlt s), ((G.shrink₂ hδ).isCylinderGluing_inr hG).absorbMap_collar,
      ((G'.shrink₂ hδ).isCylinderGluing_inr hG').absorbMap_collar]
    unfold absorbCollar
    dsimp only
    split_ifs
    · rcases le_total (-absorbCoord (halfLineCoord s)) 0 with hv | hv
      · rw [(G.shrink₂ hδ).seam_of_nonpos (p := (y, -absorbCoord (halfLineCoord s))) hv,
          (G'.shrink₂ hδ).seam_of_nonpos (p := (e y, -absorbCoord (halfLineCoord s))) hv]
        change G'.inl (G'.collar₁ _) = Ω (G.inl (G.collar₁ _))
        rw [hl, hG, hG']
        rfl
      · rw [(G.shrink₂ hδ).seam_of_nonneg (p := (y, -absorbCoord (halfLineCoord s))) hv,
          (G'.shrink₂ hδ).seam_of_nonneg (p := (e y, -absorbCoord (halfLineCoord s))) hv]
        exact ((hr _).trans (congrArg G'.inr (hc y _ (hlt _)))).symm
    · exact (hl (y, intervalFlip (intervalFlip (intervalMk s)))).symm
  · have h' : ¬∃ p, (G'.shrink₂ hδ).collar₂ p = f w := fun ⟨⟨y, s⟩, hp⟩ ↦ by
      obtain ⟨y₀, hy₀⟩ := hrange w y _ (hlt s) hp
      exact h ⟨(y₀, s), hy₀⟩
    rw [absorbMap, absorbMap, Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h]
    exact (hr w).symm

end Map

end Absorb

section Orientation

variable [FiniteDimensional ℝ E]

theorem isOrientationPreserving_comp_shrink {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] [IsManifold (J.prod (𝓡∂ 1)) ∞ W]
    {oY : ManifoldOrientation J Y} {o : ManifoldOrientation (J.prod (𝓡∂ 1)) W}
    {c : Y × EuclideanHalfSpace 1 → W}
    (hc : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ c)
    (ho : IsOrientationPreserving (oY.prod (ManifoldOrientation.halfSpace 1)) o c) (hδ : 0 < δ) :
    IsOrientationPreserving (oY.prod (ManifoldOrientation.halfSpace 1)) o
      (c ∘ Prod.map id (shrinkCoord δ)) :=
  ho.comp ((isOrientationPreserving_id oY).prodMap (isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
    (hc.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W] [CompactSpace Y] [T2Space W]
  {oY : ManifoldOrientation J Y} {oW : ManifoldOrientation (J.prod (𝓡∂ 1)) W}
  {oI : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × Icc (0 : ℝ) 1)}

theorem isOrientationPreserving_absorbInl {G : CollarGluing J Y W (Y × Icc (0 : ℝ) 1)}
    (hG : G.collar₂ = cylinderCollarBot Y) (hδ : 0 < δ)
    {hc₁ : IsOrientationPreserving (-oY.prod (ManifoldOrientation.halfSpace 1)) oW G.collar₁}
    {hc₂ : IsOrientationReversing (-oY.prod (ManifoldOrientation.halfSpace 1)) oI G.collar₂} :
    IsOrientationPreserving oW (G.orientation hc₁ hc₂) (G.absorbInl hG hδ) := by
  have hc₁' : IsOrientationPreserving (-oY.prod (ManifoldOrientation.halfSpace 1)) oW
      (G.shrink₁ hδ).collar₁ := fun p ↦
    preservesOrientationAt_neg_left_iff.2 (isOrientationPreserving_comp_shrink
      G.isLocalDiffeomorph₁ (fun q ↦ preservesOrientationAt_neg_left_iff.1 (hc₁ q)) hδ p)
  exact (isOrientationPreserving_congr (φ := Diffeomorph.refl _ W ∞)
      (ψ := Diffeomorph.refl _ (Y × Icc (0 : ℝ) 1) ∞) (G := G.shrink₁ hδ) (G' := G)
      (fun y ↦ (eventually_shrinkCoord_eq hδ y).mono fun _ hp ↦ congrArg G.collar₁ hp)
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (hc₁ := hc₁') (hc₂ := hc₂) (hc₁' := hc₁)
      (hc₂' := hc₂) (isOrientationPreserving_id _) (isOrientationPreserving_id _)).comp
    ((G.shrink₁ hδ).isOrientationPreserving_absorbMap_inl hG (hc₁ := hc₁') (hc₂ := hc₂))
    ((G.shrink₁Diffeomorph hδ).mdifferentiable (by simp))
    (((G.shrink₁ hδ).isCylinderGluing_inl hG).absorbDiffeomorph.mdifferentiable (by simp))

theorem isOrientationPreserving_absorbInr {G : CollarGluing J Y (Y × Icc (0 : ℝ) 1) W}
    (hG : G.collar₁ = cylinderCollarTop Y) (hδ : 0 < δ)
    {hc₁ : IsOrientationPreserving (-oY.prod (ManifoldOrientation.halfSpace 1)) oI G.collar₁}
    {hc₂ : IsOrientationReversing (-oY.prod (ManifoldOrientation.halfSpace 1)) oW G.collar₂} :
    IsOrientationPreserving oW (G.orientation hc₁ hc₂) (G.absorbInr hG hδ) := by
  have hc₂' : IsOrientationReversing (-oY.prod (ManifoldOrientation.halfSpace 1)) oW
      (G.shrink₂ hδ).collar₂ :=
    isOrientationPreserving_neg_neg_iff.2 (isOrientationPreserving_comp_shrink
      G.isLocalDiffeomorph₂ (isOrientationPreserving_neg_neg_iff.1 hc₂) hδ)
  exact (isOrientationPreserving_congr (φ := Diffeomorph.refl _ (Y × Icc (0 : ℝ) 1) ∞)
      (ψ := Diffeomorph.refl _ W ∞) (G := G.shrink₂ hδ) (G' := G)
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (fun y ↦ (eventually_shrinkCoord_eq hδ y).mono fun _ hp ↦ congrArg G.collar₂ hp)
      (hc₁ := hc₁) (hc₂ := hc₂') (hc₁' := hc₁)
      (hc₂' := hc₂) (isOrientationPreserving_id _) (isOrientationPreserving_id _)).comp
    ((G.shrink₂ hδ).isOrientationPreserving_absorbMap_inr hG (hc₁ := hc₁) (hc₂ := hc₂'))
    ((G.shrink₂Diffeomorph hδ).mdifferentiable (by simp))
    (((G.shrink₂ hδ).isCylinderGluing_inr hG).absorbDiffeomorph.mdifferentiable (by simp))

end Orientation

end Canon.Manifold.CollarGluing
