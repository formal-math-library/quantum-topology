/-
Cells of a space with tubes.
-/
import Canon.Lemmas.Supplements.TuraevViro.TubeSpaces

/-!
# Cells of a space with tubes

The simplices, prisms and tubes of a space with tubes over a triangulated space are different.
-/

open Set

namespace Supplements.Tubes

/-- Every simplex has an inner point. -/
theorem exists_inner_point {m : ℕ} {L : AbstractSimplicialComplex (Fin m)} {s : Finset (Fin m)}
    (hs : s ∈ L.faces) : ∃ z : L.stdRealization, ∀ i, 0 < (z : Fin m → ℝ) i ↔ i ∈ s := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.2 (L.isRelLowerSet_faces hs).1.card_pos
  refine ⟨⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0, mem_iUnion₂.2 ⟨s, hs,
    ⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩⟩, fun i => ?_⟩
  · by_cases hi : i ∈ s <;> simp [hi]
  · simp [hc.ne']
  · by_cases hi : i ∈ s <;> simp [hi, hc]

/-- The simplex of a layer is determined by it. -/
theorem eq_of_layer_eq {X N : Type} [TopologicalSpace X] [TopologicalSpace N] {c : N → X}
    {B : Set X} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)} {h : L.stdRealization ≃ₜ X}
    {s s' : Finset (Fin m)} (hs : s ∈ L.faces) (t : unitInterval) {J J' : Set unitInterval}
    (ht : t ∈ J)
    (hB : t = 0 ∨ ∀ z : L.stdRealization, (∀ i, 0 < (z : Fin m → ℝ) i ↔ i ∈ s) → h z ∈ B)
    (he : (layer (openSimplex h s) J : Set (WithTubes c B)) = layer (openSimplex h s') J') :
    s = s' := by
  obtain ⟨z, hz⟩ := exists_inner_point hs
  have h1 : (⟨(Quot.mk _ (.inl (h z)), t),
      hB.imp id fun h => ⟨_, Or.inl ⟨_, h z hz, rfl⟩, rfl⟩⟩ :
      WithTubes c B) ∈ layer (openSimplex h s') J' := he ▸ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, ht⟩
  obtain ⟨⟨_, ⟨z', hz', rfl⟩, h2⟩, -⟩ := h1
  obtain rfl := h.injective (mk_inl_eq_inl.1 h2)
  ext i
  rw [← hz, ← hz']

/-- A disc contains its centre. -/
theorem centre_mem_openDisc {X N : Type} [TopologicalSpace N] (y : N) :
    (Sum.inr (y, 0) : X ⊕ N × unitInterval) ∈ openDisc y :=
  mem_image_of_mem _ (mk_mem_prod mem_connectedComponent (mem_ofPred.2 zero_lt_one))

/-- A disc is no simplex. -/
theorem layer_openDisc_ne {X N : Type} [TopologicalSpace X] [TopologicalSpace N] {c : N → X}
    {B : Set X} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)} {h : L.stdRealization ≃ₜ X}
    {s : Finset (Fin m)} {y : N} {J J' : Set unitInterval} (hJ : J.Nonempty) :
    (layer (openDisc y) J : Set (WithTubes c B)) ≠ layer (openSimplex h s) J' := by
  intro he
  obtain ⟨t, ht⟩ := hJ
  have h1 : (⟨(Quot.mk _ (.inr (y, 0)), t), Or.inr ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩⟩ : WithTubes c B) ∈
      layer (openSimplex h s) J' :=
    he ▸ ⟨mem_image_of_mem _ (centre_mem_openDisc y), ht⟩
  obtain ⟨⟨_, ⟨z', hz', rfl⟩, h2⟩, -⟩ := h1
  exact zero_ne_one (mk_inl_eq_inr.1 h2).1

/-- Tubes over different circles are different. -/
theorem mk_eq_of_layer_eq {X N : Type} [TopologicalSpace X] [TopologicalSpace N] {c : N → X}
    (hc : Function.Injective c) {B : Set X} {y y' : N} {J J' : Set unitInterval} (hJ : J.Nonempty)
    (he : (layer (openDisc y) J : Set (WithTubes c B)) = layer (openDisc y') J') :
    ConnectedComponents.mk y = .mk y' := by
  obtain ⟨t, ht⟩ := hJ
  have h1 : (⟨(Quot.mk _ (.inr (y, 0)), t), Or.inr ⟨_, Or.inr ⟨_, rfl⟩, rfl⟩⟩ : WithTubes c B) ∈
      layer (openDisc y') J' :=
    he ▸ ⟨mem_image_of_mem _ (centre_mem_openDisc y), ht⟩
  obtain ⟨⟨_, ⟨⟨y₁, s₁⟩, ⟨hy, -⟩, rfl⟩, h2⟩, -⟩ := h1
  obtain ⟨-, rfl | ⟨-, h3⟩⟩ := (mk_inr_eq_inr hc).1 h2
  · exact ConnectedComponents.coe_eq_coe'.2 hy
  · exact h3.symm.trans (ConnectedComponents.coe_eq_coe'.2 hy)

end Supplements.Tubes
