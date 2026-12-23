import Canon.Lemmas.Port.Manifold.Glue
import Canon.Lemmas.Port.Manifold.SumCollar

/-!
# Gluing disjoint unions along collars

Gluing two disjoint unions along the disjoint union of two collars gives the disjoint union of the
two glued spaces.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology Filter

noncomputable section

namespace Port.Manifold.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y]
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H Y'] [IsManifold J ∞ Y']
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {V₁ : Type*} [TopologicalSpace V₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₁]
  {V₂ : Type*} [TopologicalSpace V₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) V₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ V₂]
  {G : CollarGluing J Y W₁ W₂} {G' : CollarGluing J Y' V₁ V₂}
  {S : CollarGluing J (Y ⊕ Y') (W₁ ⊕ V₁) (W₂ ⊕ V₂)}

/-- The collars of `S` are the disjoint unions of those of `G` and `G'`. -/
def SumData (G : CollarGluing J Y W₁ W₂) (G' : CollarGluing J Y' V₁ V₂)
    (S : CollarGluing J (Y ⊕ Y') (W₁ ⊕ V₁) (W₂ ⊕ V₂)) : Prop :=
  (∀ p, S.collar₁ p = sumProdMap G.collar₁ G'.collar₁ p) ∧
    ∀ p, S.collar₂ p = sumProdMap G.collar₂ G'.collar₂ p

namespace SumData

variable (h : SumData G G' S)
include h

theorem collar₁_eq : ∀ p, S.collar₁ p = sumProdMap G.collar₁ G'.collar₁ p :=
  h.1

theorem collar₂_eq : ∀ p, S.collar₂ p = sumProdMap G.collar₂ G'.collar₂ p :=
  h.2

/-- The map to the disjoint union of the glued spaces. -/
def toSum : S.Space → G.Space ⊕ G'.Space :=
  S.desc (Sum.map G.inl G'.inl) (Sum.map G.inr G'.inr) fun y ↦ by
    rw [h.collar₁_eq, h.collar₂_eq]
    cases y <;> simp [inl_collar_zero]

/-- The map from the disjoint union of the glued spaces. -/
def ofSum : G.Space ⊕ G'.Space → S.Space :=
  Sum.elim
    (G.desc (S.inl ∘ Sum.inl) (S.inr ∘ Sum.inl) fun y ↦ by
      have := S.inl_collar_zero (Sum.inl y)
      rwa [h.collar₁_eq, h.collar₂_eq] at this)
    (G'.desc (S.inl ∘ Sum.inr) (S.inr ∘ Sum.inr) fun y ↦ by
      have := S.inl_collar_zero (Sum.inr y)
      rwa [h.collar₁_eq, h.collar₂_eq] at this)

theorem toSum_seam_inl (q : Y × ℝ) : h.toSum (S.seam (Sum.inl q.1, q.2)) = Sum.inl (G.seam q) := by
  rcases le_total q.2 0 with hq | hq
  · rw [S.seam_of_nonpos (p := (Sum.inl q.1, q.2)) hq, G.seam_of_nonpos hq]
    simp [toSum, h.collar₁_eq]
  · rw [S.seam_of_nonneg (p := (Sum.inl q.1, q.2)) hq, G.seam_of_nonneg hq]
    simp [toSum, h.collar₂_eq]

theorem toSum_seam_inr (q : Y' × ℝ) :
    h.toSum (S.seam (Sum.inr q.1, q.2)) = Sum.inr (G'.seam q) := by
  rcases le_total q.2 0 with hq | hq
  · rw [S.seam_of_nonpos (p := (Sum.inr q.1, q.2)) hq, G'.seam_of_nonpos hq]
    simp [toSum, h.collar₁_eq]
  · rw [S.seam_of_nonneg (p := (Sum.inr q.1, q.2)) hq, G'.seam_of_nonneg hq]
    simp [toSum, h.collar₂_eq]

theorem ofSum_toSum (p : S.Space) : h.ofSum (h.toSum p) = p := by
  rcases S.exists_inl_or_inr p with ⟨w | w, rfl⟩ | ⟨w | w, rfl⟩ <;> rfl

theorem toSum_ofSum (p : G.Space ⊕ G'.Space) : h.toSum (h.ofSum p) = p := by
  rcases p with p | p
  · rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  · rcases G'.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl

theorem ofSum_seam_inl (q : Y × ℝ) :
    h.ofSum (Sum.inl (G.seam q)) = S.seam (Sum.inl q.1, q.2) := by
  rw [← h.toSum_seam_inl, h.ofSum_toSum]

theorem ofSum_seam_inr (q : Y' × ℝ) :
    h.ofSum (Sum.inr (G'.seam q)) = S.seam (Sum.inr q.1, q.2) := by
  rw [← h.toSum_seam_inr, h.ofSum_toSum]

theorem isLocalDiffeomorph_ofSum :
    IsLocalDiffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ h.ofSum := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  rintro (p | p)
  · refine (isLocalDiffeomorph_inl (M' := G'.Space) p).of_comp_localInverse ?_
    rcases G.exists_piece p with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · refine (G.isLocalDiffeomorphAt_inl w.2).of_comp_localInverse ?_
      have hw : Sum.inl (w : W₁) ∈ S.away₁ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₁_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact w.2 ⟨y, Sum.inl_injective hy⟩
        · exact Sum.inr_ne_inl hy
      exact (isLocalDiffeomorph_inl (w : W₁)).comp _ _ (S.isLocalDiffeomorphAt_inl hw)
    · refine (G.isLocalDiffeomorphAt_inr w.2).of_comp_localInverse ?_
      have hw : Sum.inl (w : W₂) ∈ S.away₂ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₂_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact w.2 ⟨y, Sum.inl_injective hy⟩
        · exact Sum.inr_ne_inl hy
      exact (isLocalDiffeomorph_inl (w : W₂)).comp _ _ (S.isLocalDiffeomorphAt_inr hw)
    · refine (G.isLocalDiffeomorph_seam q).of_comp_localInverse ?_
      exact (((isLocalDiffeomorph_inl (M' := Y') q.1).prodMap' (hid q.2)).comp _ _
        (S.isLocalDiffeomorph_seam _)).congr_of_eventuallyEq
          (Eventually.of_forall h.ofSum_seam_inl)
  · refine (isLocalDiffeomorph_inr (M' := G.Space) p).of_comp_localInverse ?_
    rcases G'.exists_piece p with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · refine (G'.isLocalDiffeomorphAt_inl w.2).of_comp_localInverse ?_
      have hw : Sum.inr (w : V₁) ∈ S.away₁ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₁_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact Sum.inl_ne_inr hy
        · exact w.2 ⟨y, Sum.inr_injective hy⟩
      exact (isLocalDiffeomorph_inr (w : V₁)).comp _ _ (S.isLocalDiffeomorphAt_inl hw)
    · refine (G'.isLocalDiffeomorphAt_inr w.2).of_comp_localInverse ?_
      have hw : Sum.inr (w : V₂) ∈ S.away₂ := by
        rintro ⟨y, hy⟩
        replace hy := (h.collar₂_eq (y, 0)).symm.trans hy
        rcases y with y | y
        · exact Sum.inl_ne_inr hy
        · exact w.2 ⟨y, Sum.inr_injective hy⟩
      exact (isLocalDiffeomorph_inr (w : V₂)).comp _ _ (S.isLocalDiffeomorphAt_inr hw)
    · refine (G'.isLocalDiffeomorph_seam q).of_comp_localInverse ?_
      exact (((isLocalDiffeomorph_inr (M' := Y) q.1).prodMap' (hid q.2)).comp _ _
        (S.isLocalDiffeomorph_seam _)).congr_of_eventuallyEq
          (Eventually.of_forall h.ofSum_seam_inr)

/-- The disjoint union of two glued spaces is the glued disjoint union. -/
def diffeomorph : (G.Space ⊕ G'.Space) ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ S.Space :=
  h.isLocalDiffeomorph_ofSum.diffeomorphOfBijective
    ⟨LeftInverse.injective h.toSum_ofSum, RightInverse.surjective h.ofSum_toSum⟩

end SumData

end Port.Manifold.CollarGluing
