import Canon.Other.Proofs.Lemmas.Manifold.Glue

/-!
# Functoriality of gluing along collars

Diffeomorphisms of the two manifolds which agree with the collars near their zero sections
induce a diffeomorphism of the glued spaces.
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
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {V₁ : Type*} [TopologicalSpace V₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₁]
  {V₂ : Type*} [TopologicalSpace V₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₂]
  {G : CollarGluing J Y W₁ W₂} {G' : CollarGluing J Y V₁ V₂}
  {φ : W₁ ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V₁} {ψ : W₂ ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V₂}

/-- Every point is away from the seam in one of the two manifolds or on its zero section. -/
theorem exists_away_or_zero (G : CollarGluing J Y W₁ W₂) (p : G.Space) :
    (∃ w ∈ G.away₁, G.inl w = p) ∨ (∃ w ∈ G.away₂, G.inr w = p) ∨ ∃ y, G.seam (y, 0) = p := by
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases h : w ∈ G.away₁
    · exact .inl ⟨w, h, rfl⟩
    · obtain ⟨y, rfl⟩ := not_not.1 h
      exact .inr (.inr ⟨y, by rw [G.inl_collar₁, halfLineCoord_zero, neg_zero]⟩)
  · by_cases h : w ∈ G.away₂
    · exact .inr (.inl ⟨w, h, rfl⟩)
    · obtain ⟨y, rfl⟩ := not_not.1 h
      exact .inr (.inr ⟨y, by rw [G.inr_collar₂, halfLineCoord_zero]⟩)

variable (h₁ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), φ (G.collar₁ p) = G'.collar₁ p)
  (h₂ : ∀ y, ∀ᶠ p in 𝓝 (y, 0), ψ (G.collar₂ p) = G'.collar₂ p)

/-- The map of glued spaces induced by maps agreeing with the collars. -/
def congrMap : G.Space → G'.Space :=
  G.desc (G'.inl ∘ φ) (G'.inr ∘ ψ) fun y ↦ by
    simp only [comp_apply, (h₁ y).self_of_nhds, (h₂ y).self_of_nhds, G'.inl_collar_zero]

theorem congrMap_seam_eventuallyEq (y : Y) :
    congrMap h₁ h₂ ∘ G.seam =ᶠ[𝓝 (y, 0)] G'.seam := by
  have c₁ : Tendsto (fun q : Y × ℝ ↦ (q.1, halfLineMk (-q.2))) (𝓝 (y, 0)) (𝓝 (y, 0)) :=
    ((continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd.neg)).tendsto' _ _
      (by simp [halfLineMk_of_nonpos]))
  have c₂ : Tendsto (fun q : Y × ℝ ↦ (q.1, halfLineMk q.2)) (𝓝 (y, 0)) (𝓝 (y, 0)) :=
    ((continuous_fst.prodMk (continuous_halfLineMk.comp continuous_snd)).tendsto' _ _
      (by simp [halfLineMk_of_nonpos]))
  filter_upwards [c₁.eventually (h₁ y), c₂.eventually (h₂ y)] with q hq₁ hq₂
  rcases le_total q.2 0 with h | h
  · simp only [comp_apply, G.seam_of_nonpos h, G'.seam_of_nonpos h, congrMap, desc_inl, hq₁]
  · simp only [comp_apply, G.seam_of_nonneg h, G'.seam_of_nonneg h, congrMap, desc_inr, hq₂]


theorem contMDiff_congrMap :
    ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (congrMap h₁ h₂) := by
  intro p
  rcases G.exists_away_or_zero p with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
  · refine (G.isLocalDiffeomorphAt_inl hw).contMDiffAt_comp_iff_o.1 ?_
    have hw' : φ w ∈ G'.away₁ := fun ⟨y, hy⟩ ↦ hw ⟨y, φ.injective ((h₁ y).self_of_nhds.trans hy)⟩
    exact (G'.isLocalDiffeomorphAt_inl hw').contMDiffAt.comp w φ.contMDiff.contMDiffAt
  · refine (G.isLocalDiffeomorphAt_inr hw).contMDiffAt_comp_iff_o.1 ?_
    have hw' : ψ w ∈ G'.away₂ := fun ⟨y, hy⟩ ↦ hw ⟨y, ψ.injective ((h₂ y).self_of_nhds.trans hy)⟩
    exact (G'.isLocalDiffeomorphAt_inr hw').contMDiffAt.comp w ψ.contMDiff.contMDiffAt
  · exact (G.isLocalDiffeomorph_seam (y, 0)).contMDiffAt_comp_iff_o.1
      (G'.isLocalDiffeomorph_seam.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (congrMap_seam_eventuallyEq h₁ h₂ y))

omit [ChartedSpace H Y] [IsManifold J ∞ Y] in
/-- Agreement with the collars passes to the inverse diffeomorphism. -/
theorem symm_collar {W V : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] [TopologicalSpace V]
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V]
    (χ : W ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ V) {c : Y × EuclideanHalfSpace 1 → W}
    {c' : Y × EuclideanHalfSpace 1 → V} (h : ∀ y, ∀ᶠ p in 𝓝 (y, 0), χ (c p) = c' p) (y : Y) :
    ∀ᶠ p in 𝓝 (y, 0), χ.symm (c' p) = c p :=
  (h y).mono fun _ hp ↦ by rw [← hp, χ.symm_apply_apply]

/-- The diffeomorphism of glued spaces induced by diffeomorphisms agreeing with the collars. -/
def congr : G.Space ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G'.Space where
  toFun := congrMap h₁ h₂
  invFun := congrMap (φ := φ.symm) (ψ := ψ.symm) (symm_collar φ h₁) (symm_collar ψ h₂)
  left_inv p := by
    rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp [congrMap]
  right_inv p := by
    rcases G'.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp [congrMap]
  contMDiff_toFun := contMDiff_congrMap h₁ h₂
  contMDiff_invFun := contMDiff_congrMap (symm_collar φ h₁) (symm_collar ψ h₂)

@[simp]
theorem congr_inl (w : W₁) : congr h₁ h₂ (G.inl w) = G'.inl (φ w) :=
  rfl

@[simp]
theorem congr_inr (w : W₂) : congr h₁ h₂ (G.inr w) = G'.inr (ψ w) :=
  rfl

end Canon.Manifold.CollarGluing
