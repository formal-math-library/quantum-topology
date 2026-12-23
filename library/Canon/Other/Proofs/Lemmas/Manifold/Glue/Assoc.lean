import Canon.Other.Proofs.Lemmas.Manifold.Glue

/-!
# Associativity of gluing along collars

Gluing `W₁`, `W₂`, `W₃` along two disjoint collars in `W₂` does not depend, up to diffeomorphism,
on the order of the two gluings.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology Filter

noncomputable section

namespace Canon.Manifold.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold J ∞ Y]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold J ∞ Z]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  {W₃ : Type*} [TopologicalSpace W₃] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₃]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₃]
  {G₁ : CollarGluing J Y W₁ W₂} {G₂ : CollarGluing J Z W₂ W₃}
  {G : CollarGluing J Z G₁.Space W₃} {G' : CollarGluing J Y W₁ G₂.Space}

/-- The data of the two iterated gluings of `W₁`, `W₂`, `W₃`. -/
def AssocData (G₁ : CollarGluing J Y W₁ W₂) (G₂ : CollarGluing J Z W₂ W₃)
    (G : CollarGluing J Z G₁.Space W₃) (G' : CollarGluing J Y W₁ G₂.Space) : Prop :=
  (∀ p, G.collar₁ p = G₁.inr (G₂.collar₁ p)) ∧ (∀ p, G.collar₂ p = G₂.collar₂ p) ∧
    (∀ p, G'.collar₁ p = G₁.collar₁ p) ∧ (∀ p, G'.collar₂ p = G₂.inl (G₁.collar₂ p)) ∧
      Disjoint (range G₁.collar₂) (range G₂.collar₁)

namespace AssocData

variable (h : AssocData G₁ G₂ G G')
include h

theorem left₁ : ∀ p, G.collar₁ p = G₁.inr (G₂.collar₁ p) :=
  h.1

theorem left₂ : ∀ p, G.collar₂ p = G₂.collar₂ p :=
  h.2.1

theorem right₁ : ∀ p, G'.collar₁ p = G₁.collar₁ p :=
  h.2.2.1

theorem right₂ : ∀ p, G'.collar₂ p = G₂.inl (G₁.collar₂ p) :=
  h.2.2.2.1

theorem disjoint : Disjoint (range G₁.collar₂) (range G₂.collar₁) :=
  h.2.2.2.2

/-- The map from gluing `W₁` to `W₂` first to gluing `W₂` to `W₃` first. -/
def toRight : G.Space → G'.Space :=
  G.desc
    (G₁.desc G'.inl (G'.inr ∘ G₂.inl) fun y ↦ by
      rw [← h.right₁, comp_apply, ← h.right₂, G'.inl_collar_zero])
    (G'.inr ∘ G₂.inr) fun z ↦ by
      rw [h.left₁, desc_inr, h.left₂, comp_apply, comp_apply, G₂.inl_collar_zero]

/-- The map from gluing `W₂` to `W₃` first to gluing `W₁` to `W₂` first. -/
def toLeft : G'.Space → G.Space :=
  G'.desc (G.inl ∘ G₁.inl)
    (G₂.desc (G.inl ∘ G₁.inr) G.inr fun z ↦ by
      rw [comp_apply, ← h.left₁, ← h.left₂, G.inl_collar_zero])
    fun y ↦ by
      rw [h.right₂, desc_inl, h.right₁, comp_apply, comp_apply, G₁.inl_collar_zero]

theorem toRight_seam₁ (q : Y × ℝ) : h.toRight (G.inl (G₁.seam q)) = G'.seam q := by
  rcases le_total q.2 0 with hq | hq
  · simp [toRight, G₁.seam_of_nonpos hq, G'.seam_of_nonpos hq, h.right₁]
  · simp [toRight, G₁.seam_of_nonneg hq, G'.seam_of_nonneg hq, h.right₂]

theorem toRight_seam (q : Z × ℝ) : h.toRight (G.seam q) = G'.inr (G₂.seam q) := by
  rcases le_total q.2 0 with hq | hq
  · simp [toRight, G.seam_of_nonpos hq, G₂.seam_of_nonpos hq, h.left₁]
  · simp [toRight, G.seam_of_nonneg hq, G₂.seam_of_nonneg hq, h.left₂]

theorem toLeft_seam₂ (q : Z × ℝ) : h.toLeft (G'.inr (G₂.seam q)) = G.seam q := by
  rcases le_total q.2 0 with hq | hq
  · simp [toLeft, G.seam_of_nonpos hq, G₂.seam_of_nonpos hq, h.left₁]
  · simp [toLeft, G.seam_of_nonneg hq, G₂.seam_of_nonneg hq, h.left₂]

theorem toLeft_seam (q : Y × ℝ) : h.toLeft (G'.seam q) = G.inl (G₁.seam q) := by
  rcases le_total q.2 0 with hq | hq
  · simp [toLeft, G₁.seam_of_nonpos hq, G'.seam_of_nonpos hq, h.right₁]
  · simp [toLeft, G₁.seam_of_nonneg hq, G'.seam_of_nonneg hq, h.right₂]


theorem contMDiff_toRight : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ h.toRight := by
  refine G.contMDiff_iff.2 ⟨fun q hq ↦ ?_, fun w hw ↦ ?_, fun q ↦ ?_⟩
  · rcases G₁.exists_piece q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
    · refine (G₁.isLocalDiffeomorphAt_inl w.2).contMDiffAt_comp_iff_o.1 ?_
      have hw : (w : W₁) ∈ G'.away₁ := fun ⟨y, hy⟩ ↦
        w.2 ⟨y, (h.right₁ (y, 0)).symm.trans hy⟩
      exact (G'.isLocalDiffeomorphAt_inl hw).contMDiffAt
    · refine (G₁.isLocalDiffeomorphAt_inr w.2).contMDiffAt_comp_iff_o.1 ?_
      have h₂ : (w : W₂) ∈ G₂.away₁ := fun ⟨z, hz⟩ ↦
        hq ⟨z, (h.left₁ (z, 0)).trans (congrArg G₁.inr hz)⟩
      have h' : G₂.inl (w : W₂) ∈ G'.away₂ := fun ⟨y, hy⟩ ↦
        w.2 ⟨y, G₂.inl_injective ((h.right₂ (y, 0)).symm.trans hy)⟩
      exact (G'.isLocalDiffeomorphAt_inr h').contMDiffAt.comp _
        (G₂.isLocalDiffeomorphAt_inl h₂).contMDiffAt
    · refine (G₁.isLocalDiffeomorph_seam r).contMDiffAt_comp_iff_o.1 ?_
      exact G'.isLocalDiffeomorph_seam.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall h.toRight_seam₁)
  · have h₂ : w ∈ G₂.away₂ := fun ⟨z, hz⟩ ↦ hw ⟨z, (h.left₂ (z, 0)).trans hz⟩
    have h' : G₂.inr w ∈ G'.away₂ := fun ⟨y, hy⟩ ↦
      G₂.inr_ne_inl h₂ (hy.symm.trans (h.right₂ (y, 0)))
    exact (G'.isLocalDiffeomorphAt_inr h').contMDiffAt.comp _
      (G₂.isLocalDiffeomorphAt_inr h₂).contMDiffAt
  · have h' : G₂.seam q ∈ G'.away₂ := fun ⟨y, hy⟩ ↦
      disjoint_left.1 h.disjoint ⟨(y, 0), rfl⟩
        ⟨_, (G₂.seam_eq_inl (hy.symm.trans (h.right₂ (y, 0)))).2⟩
    exact ((G'.isLocalDiffeomorphAt_inr h').contMDiffAt.comp _
      (G₂.isLocalDiffeomorph_seam q).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall h.toRight_seam)

theorem contMDiff_toLeft : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ h.toLeft := by
  refine G'.contMDiff_iff.2 ⟨fun w hw ↦ ?_, fun q hq ↦ ?_, fun q ↦ ?_⟩
  · have h₁ : w ∈ G₁.away₁ := fun ⟨y, hy⟩ ↦ hw ⟨y, (h.right₁ (y, 0)).trans hy⟩
    have h' : G₁.inl w ∈ G.away₁ := fun ⟨z, hz⟩ ↦
      G₁.inl_ne_inr h₁ (hz.symm.trans (h.left₁ (z, 0)))
    exact (G.isLocalDiffeomorphAt_inl h').contMDiffAt.comp _
      (G₁.isLocalDiffeomorphAt_inl h₁).contMDiffAt
  · rcases G₂.exists_piece q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
    · refine (G₂.isLocalDiffeomorphAt_inl w.2).contMDiffAt_comp_iff_o.1 ?_
      have h₁ : (w : W₂) ∈ G₁.away₂ := fun ⟨y, hy⟩ ↦
        hq ⟨y, (h.right₂ (y, 0)).trans (congrArg G₂.inl hy)⟩
      have h' : G₁.inr (w : W₂) ∈ G.away₁ := fun ⟨z, hz⟩ ↦
        w.2 ⟨z, G₁.inr_injective ((h.left₁ (z, 0)).symm.trans hz)⟩
      exact (G.isLocalDiffeomorphAt_inl h').contMDiffAt.comp _
        (G₁.isLocalDiffeomorphAt_inr h₁).contMDiffAt
    · refine (G₂.isLocalDiffeomorphAt_inr w.2).contMDiffAt_comp_iff_o.1 ?_
      have hw : (w : W₃) ∈ G.away₂ := fun ⟨z, hz⟩ ↦ w.2 ⟨z, (h.left₂ (z, 0)).symm.trans hz⟩
      exact (G.isLocalDiffeomorphAt_inr hw).contMDiffAt
    · refine (G₂.isLocalDiffeomorph_seam r).contMDiffAt_comp_iff_o.1 ?_
      exact G.isLocalDiffeomorph_seam.contMDiff.contMDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall h.toLeft_seam₂)
  · have h' : G₁.seam q ∈ G.away₁ := fun ⟨z, hz⟩ ↦
      disjoint_left.1 h.disjoint
        ⟨_, (G₁.seam_eq_inr (hz.symm.trans (h.left₁ (z, 0)))).2⟩ ⟨(z, 0), rfl⟩
    exact ((G.isLocalDiffeomorphAt_inl h').contMDiffAt.comp _
      (G₁.isLocalDiffeomorph_seam q).contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall h.toLeft_seam)

/-- Gluing along collars is associative up to diffeomorphism. -/
def diffeomorph : G.Space ≃ₘ^∞⟮J.prod (𝓡∂ 1), J.prod (𝓡∂ 1)⟯ G'.Space where
  toFun := h.toRight
  invFun := h.toLeft
  left_inv p := by
    rcases G.exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨w, rfl⟩
    · rcases G₁.exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp [toRight, toLeft]
    · simp [toRight, toLeft]
  right_inv p := by
    rcases G'.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨q, rfl⟩
    · simp [toRight, toLeft]
    · rcases G₂.exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp [toRight, toLeft]
  contMDiff_toFun := h.contMDiff_toRight
  contMDiff_invFun := h.contMDiff_toLeft

end AssocData

end Canon.Manifold.CollarGluing
