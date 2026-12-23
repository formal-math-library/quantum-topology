import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight

/-!
# A diffeomorphism glued from those of two closed sides

Diffeomorphisms of a closed side and of the closed outside onto those of another side which keep
the collars near the frontier make up a diffeomorphism of the manifolds.

## Main results

* `IsSideCollar.exists_diffeomorph_of_sides`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.IsSideCollar

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X']
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  {C : F × ℝ → X} {U : Set X} {C' : F' × ℝ → X'} {U' : Set X'}

/-- The closed outside meets the side's closure in the zero level only. -/
theorem exists_eq_of_mem_closure_of_notMem (h : IsSideCollar C U) {x : X} (hx : x ∈ closure U)
    (hx' : x ∉ U) : ∃ p, C (p, 0) = x := by
  obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ : x ∈ C '' (univ ×ˢ {0}) := by
    rw [← h.frontier_eq, h.isOpen.frontier_eq]
    exact ⟨hx, hx'⟩
  exact ⟨p, hp⟩

/-- The zero level is in the closed side and not in the side. -/
theorem zero_mem_closure_diff (h : IsSideCollar C U) (p : F) :
    C (p, 0) ∈ closure U ∧ C (p, 0) ∉ U :=
  ⟨frontier_subset_closure (h.frontier_eq.symm ▸ ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩),
    fun hU => lt_irrefl (0 : ℝ) ((h.mem_iff p 0).1 hU)⟩

/-- Diffeomorphisms of the two closed sides which agree with the product of a map of the surfaces
and the identity on a band about the frontier make up a diffeomorphism. -/
theorem exists_diffeomorph_of_sides (h : IsSideCollar C U) (h' : IsSideCollar C' U')
    {α : F → F'} (hα : Bijective α) {Ψ₁ Ψ₂ : PartialDiffeomorph (𝓡 3) (𝓡 3) X X' ∞}
    (hs₁ : closure U ⊆ Ψ₁.source) (hi₁ : Ψ₁ '' closure U = closure U')
    (hs₂ : Uᶜ ⊆ Ψ₂.source) (hi₂ : Ψ₂ '' Uᶜ = U'ᶜ) {δ : ℝ} (hδ : 0 < δ)
    (hg₁ : ∀ p t, |t| < δ → C (p, t) ∈ Ψ₁.source ∧ Ψ₁ (C (p, t)) = C' (α p, t))
    (hg₂ : ∀ p t, |t| < δ → C (p, t) ∈ Ψ₂.source ∧ Ψ₂ (C (p, t)) = C' (α p, t)) :
    ∃ Φ : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X',
      EqOn Φ Ψ₁ (closure U) ∧ EqOn Φ Ψ₂ Uᶜ ∧ ∀ p t, |t| < δ → Φ (C (p, t)) = C' (α p, t) := by
  classical
  set f : X → X' := fun x => if x ∈ closure U then Ψ₁ x else Ψ₂ x
  have hf₁ : EqOn f Ψ₁ (closure U) := fun x hx => if_pos hx
  have hf₂ : EqOn f Ψ₂ Uᶜ := fun x hx => by
    by_cases hc : x ∈ closure U
    · obtain ⟨p, rfl⟩ := h.exists_eq_of_mem_closure_of_notMem hc hx
      exact (hf₁ hc).trans ((hg₁ p 0 (by simpa using hδ)).2.trans
        (hg₂ p 0 (by simpa using hδ)).2.symm)
    · exact if_neg hc
  have hcol : ∀ p t, |t| < δ → f (C (p, t)) = C' (α p, t) := fun p t ht => by
    by_cases hc : C (p, t) ∈ closure U
    · rw [hf₁ hc, (hg₁ p t ht).2]
    · rw [hf₂ fun hU => hc (subset_closure hU), (hg₂ p t ht).2]
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x => by
    by_cases hx : x ∈ U
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (Ψ₁.isLocalDiffeomorphAt _ _ _ (hx := hs₁ (subset_closure hx)))
        (eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => hf₁ (subset_closure hy))
    by_cases hc : x ∈ closure U
    · obtain ⟨p, rfl⟩ := h.exists_eq_of_mem_closure_of_notMem hc hx
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (Ψ₁.isLocalDiffeomorphAt _ _ _ (hx := hs₁ hc)) ?_
      have ho : IsOpen (C '' (univ ×ˢ Ioo (-δ) δ)) :=
        h.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
      filter_upwards [ho.mem_nhds ⟨(p, 0), ⟨mem_univ _, neg_lt_zero.2 hδ, hδ⟩, rfl⟩] with y hy
      obtain ⟨⟨q, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      exact (hcol q t (abs_lt.2 ht)).trans (hg₁ q t (abs_lt.2 ht)).2.symm
    · exact IsLocalDiffeomorphAt.congr_of_eventuallyEq
        (Ψ₂.isLocalDiffeomorphAt _ _ _ (hx := hs₂ hx))
        (eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hc) fun y hy =>
          hf₂ fun hU => hy (subset_closure hU))
  -- the two halves meet in the zero levels only
  have hcross : ∀ a ∈ closure U, ∀ b ∉ closure U, f a ≠ f b := fun a ha b hb hab => by
    have hb' : b ∈ Uᶜ := fun hU => hb (subset_closure hU)
    have ha' : f a ∈ closure U' := hf₁ ha ▸ hi₁ ▸ mem_image_of_mem _ ha
    have hfb : f b ∈ U'ᶜ := hf₂ hb' ▸ hi₂ ▸ mem_image_of_mem _ hb'
    obtain ⟨q, hq⟩ := h'.exists_eq_of_mem_closure_of_notMem ha' (hab ▸ hfb)
    obtain ⟨p, rfl⟩ := hα.surjective q
    obtain ⟨hps, hpe⟩ := hg₂ p 0 (by simpa using hδ)
    rw [hab, hf₂ hb', ← hpe] at hq
    exact hb (Ψ₂.injOn (hs₂ hb') hps hq.symm ▸ (h.zero_mem_closure_diff p).1)
  have hbij : Bijective f := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · by_cases ha : a ∈ closure U <;> by_cases hb : b ∈ closure U
      · rw [hf₁ ha, hf₁ hb] at hab
        exact Ψ₁.injOn (hs₁ ha) (hs₁ hb) hab
      · exact absurd hab (hcross a ha b hb)
      · exact absurd hab.symm (hcross b hb a ha)
      · rw [hf₂ fun hU => ha (subset_closure hU), hf₂ fun hU => hb (subset_closure hU)] at hab
        exact Ψ₂.injOn (hs₂ fun hU => ha (subset_closure hU))
          (hs₂ fun hU => hb (subset_closure hU)) hab
    · by_cases hy : y ∈ closure U'
      · obtain ⟨x, hx, rfl⟩ := hi₁.symm ▸ hy
        exact ⟨x, hf₁ hx⟩
      · obtain ⟨x, hx, rfl⟩ := hi₂.symm ▸ (show y ∈ U'ᶜ from fun hU => hy (subset_closure hU))
        exact ⟨x, hf₂ hx⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, hf₁, hf₂, hcol⟩

end Canon.IsSideCollar

end
