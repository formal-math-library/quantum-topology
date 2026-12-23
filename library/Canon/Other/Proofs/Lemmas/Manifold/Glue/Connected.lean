import Canon.Other.Proofs.Lemmas.Manifold.Glue

/-!
# The pieces of a connected glued space

If two manifolds glued along a connected piece of their boundaries give a connected space, each of
them is connected.
-/

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.Manifold.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold J ∞ Y] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁] [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂]
  (G : CollarGluing J Y W₁ W₂) [ConnectedSpace Y] [PreconnectedSpace G.Space]

include G in
/-- The first piece of a connected space glued along a connected piece is connected. -/
theorem connectedSpace_left : ConnectedSpace W₁ := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hne : Nonempty W₁ := ⟨G.collar₁ (y₀, 0)⟩
  refine connectedSpace_iff_clopen.2 ⟨hne, fun s hs => ?_⟩
  wlog h₀ : G.collar₁ (y₀, 0) ∈ s generalizing s
  · rcases this sᶜ hs.compl h₀ with h | h
    exacts [.inr (compl_empty_iff.1 h), .inl (compl_univ_iff.1 h)]
  refine .inr (compl_empty_iff.1 ?_)
  have hcont : Continuous fun y => G.collar₁ (y, 0) :=
    G.isLocalDiffeomorph₁.contMDiff.continuous.comp (by fun_prop)
  have hY : ∀ y, G.collar₁ (y, 0) ∈ s := fun y =>
    eq_univ_iff_forall.1 ((hs.preimage hcont).eq_univ ⟨y₀, h₀⟩) y
  have hr : G.inr ⁻¹' (G.inl '' sᶜ) = ∅ := eq_empty_iff_forall_notMem.2 fun b ⟨a, ha, hab⟩ => by
    obtain ⟨y, rfl, -⟩ := G.inl_eq_inr_iff.1 hab
    exact ha (hY y)
  have hl : G.inl ⁻¹' (G.inl '' sᶜ) = sᶜ := preimage_image_eq _ G.inl_injective
  have ht : IsClopen (G.inl '' sᶜ) := ⟨isOpen_compl_iff.1 (G.isOpen_iff.2
    ⟨by rw [preimage_compl, hl, compl_compl]; exact hs.isOpen,
      by rw [preimage_compl, hr, compl_empty]; exact isOpen_univ⟩),
    G.isOpen_iff.2 ⟨hl.symm ▸ hs.isClosed.isOpen_compl, hr.symm ▸ isOpen_empty⟩⟩
  rcases isClopen_iff.1 ht with h | h
  · exact image_eq_empty.1 h
  · obtain ⟨a, ha, h⟩ := h.ge (mem_univ (G.inl (G.collar₁ (y₀, 0))))
    exact absurd h₀ (G.inl_injective h ▸ ha)

include G in
/-- The second piece of a connected space glued along a connected piece is connected. -/
theorem connectedSpace_right : ConnectedSpace W₂ := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hne : Nonempty W₂ := ⟨G.collar₂ (y₀, 0)⟩
  refine connectedSpace_iff_clopen.2 ⟨hne, fun s hs => ?_⟩
  wlog h₀ : G.collar₂ (y₀, 0) ∈ s generalizing s
  · rcases this sᶜ hs.compl h₀ with h | h
    exacts [.inr (compl_empty_iff.1 h), .inl (compl_univ_iff.1 h)]
  refine .inr (compl_empty_iff.1 ?_)
  have hcont : Continuous fun y => G.collar₂ (y, 0) :=
    G.isLocalDiffeomorph₂.contMDiff.continuous.comp (by fun_prop)
  have hY : ∀ y, G.collar₂ (y, 0) ∈ s := fun y =>
    eq_univ_iff_forall.1 ((hs.preimage hcont).eq_univ ⟨y₀, h₀⟩) y
  have hl : G.inl ⁻¹' (G.inr '' sᶜ) = ∅ := eq_empty_iff_forall_notMem.2 fun a ⟨b, hb, hba⟩ => by
    obtain ⟨y, -, rfl⟩ := G.inl_eq_inr_iff.1 hba.symm
    exact hb (hY y)
  have hr : G.inr ⁻¹' (G.inr '' sᶜ) = sᶜ := preimage_image_eq _ G.inr_injective
  have ht : IsClopen (G.inr '' sᶜ) := ⟨isOpen_compl_iff.1 (G.isOpen_iff.2
    ⟨by rw [preimage_compl, hl, compl_empty]; exact isOpen_univ,
      by rw [preimage_compl, hr, compl_compl]; exact hs.isOpen⟩),
    G.isOpen_iff.2 ⟨hl.symm ▸ isOpen_empty, hr.symm ▸ hs.isClosed.isOpen_compl⟩⟩
  rcases isClopen_iff.1 ht with h | h
  · exact image_eq_empty.1 h
  · obtain ⟨a, ha, h⟩ := h.ge (mem_univ (G.inr (G.collar₂ (y₀, 0))))
    exact absurd h₀ (G.inr_injective h ▸ ha)

end Canon.Manifold.CollarGluing

end
