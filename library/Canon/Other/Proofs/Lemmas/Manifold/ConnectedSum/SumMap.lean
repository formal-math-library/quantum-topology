import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SummandSurgery

/-!
# Maps between connected sums

Maps of two summands that carry the discs of one connected sum to those of another on the closed
unit balls, and nothing else into those balls, combine to a map of the sums.

## Main results

* `Canon.IsOrientedConnectedSumBy.exists_sumMap`
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M₁ M₂ M N₁ N₂ N : Type*}
  [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [IsManifold (𝓡 3) ∞ M₂]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁] [IsManifold (𝓡 3) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₂] [IsManifold (𝓡 3) ∞ N₂]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o₁ : ManifoldOrientation (𝓡 3) M₁} {o₂ : ManifoldOrientation (𝓡 3) M₂}
  {o : ManifoldOrientation (𝓡 3) M} {p₁ : ManifoldOrientation (𝓡 3) N₁}
  {p₂ : ManifoldOrientation (𝓡 3) N₂} {p : ManifoldOrientation (𝓡 3) N}
  {i : EuclideanSpace ℝ (Fin 3) → M₁} {j : EuclideanSpace ℝ (Fin 3) → M₂}
  {θ₁ : puncturedAt (𝓡 3) (i 0) → M} {θ₂ : puncturedAt (𝓡 3) (j 0) → M}
  {i' : EuclideanSpace ℝ (Fin 3) → N₁} {j' : EuclideanSpace ℝ (Fin 3) → N₂}
  {φ₁ : puncturedAt (𝓡 3) (i' 0) → N} {φ₂ : puncturedAt (𝓡 3) (j' 0) → N}

namespace IsOrientedConnectedSumBy

/-- The second punctured summand of a connected sum is pushed into the sum by any map extending
the inclusion. -/
theorem isOpenPush₂ (h : IsOrientedConnectedSumBy o₁ o₂ o i j θ₁ θ₂) {F : M₂ → M}
    (hF : ∀ a : puncturedAt (𝓡 3) (j 0), F a = θ₂ a) : IsOpenPush o₂ o {j 0}ᶜ F := by
  have hF' : F ∘ Subtype.val = θ₂ := funext hF
  have hl : ∀ a : puncturedAt (𝓡 3) (j 0), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F a := fun a =>
    ((puncturedAt (𝓡 3) (j 0)).isLocalDiffeomorph_val a).of_comp_right
      (hF' ▸ h.isLocalDiffeomorph₂ a)
  refine ⟨(puncturedAt (𝓡 3) (j 0)).isOpen, fun a ha b hb e => ?_, fun a ha => hl ⟨a, ha⟩,
    fun a ha => ?_⟩
  · exact congrArg Subtype.val (h.injective₂ (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
      ((hF ⟨a, ha⟩).symm.trans (e.trans (hF ⟨b, hb⟩))))
  · exact PreservesOrientationAt.of_comp_right (g := F) (x := (⟨a, ha⟩ : puncturedAt (𝓡 3) (j 0)))
      (o₂.isOrientationPreserving_restrict _ _) (hF' ▸ h.orientation₂ _)
      ((hl ⟨a, ha⟩).mdifferentiableAt (by simp))
      (((puncturedAt (𝓡 3) (j 0)).isLocalDiffeomorph_val _).mdifferentiableAt (n := ∞) (by simp))

/-- Maps of the summands that carry closed balls of discs to closed balls of discs, and nothing
else into them, give one map of the sums. -/
theorem exists_sumMap (h : IsOrientedConnectedSumBy o₁ o₂ o i j θ₁ θ₂)
    (h' : IsOrientedConnectedSumBy p₁ p₂ p i' j' φ₁ φ₂) {U₁ : Set M₁} (hU₁ : IsOpen U₁)
    {f₁ : M₁ → N₁} (hf₁ : ∀ x ∈ U₁, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ x ∧
      PreservesOrientationAt o₁ p₁ f₁ x)
    (e₁ : EqOn (f₁ ∘ i) i' (closedBall 0 1))
    (b₁ : ∀ x ∈ U₁, f₁ x ∈ i' '' closedBall 0 1 → x ∈ i '' closedBall 0 1)
    {U₂ : Set M₂} (hU₂ : IsOpen U₂) {f₂ : M₂ → N₂}
    (hf₂ : ∀ x ∈ U₂, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₂ x ∧
      PreservesOrientationAt o₂ p₂ f₂ x)
    (e₂ : EqOn (f₂ ∘ j) j' (closedBall 0 1))
    (b₂ : ∀ x ∈ U₂, f₂ x ∈ j' '' closedBall 0 1 → x ∈ j '' closedBall 0 1) :
    ∃ F : M → N,
      (∀ a : puncturedAt (𝓡 3) (i 0), (a : M₁) ∈ U₁ →
        (∃ ha : f₁ a ∈ puncturedAt (𝓡 3) (i' 0), F (θ₁ a) = φ₁ ⟨f₁ a, ha⟩) ∧
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (θ₁ a) ∧ PreservesOrientationAt o p F (θ₁ a)) ∧
      ∀ b : puncturedAt (𝓡 3) (j 0), (b : M₂) ∈ U₂ →
        (∃ hb : f₂ b ∈ puncturedAt (𝓡 3) (j' 0), F (θ₂ b) = φ₂ ⟨f₂ b, hb⟩) ∧
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (θ₂ b) ∧ PreservesOrientationAt o p F (θ₂ b) := by
  classical
  have h0 : (0 : E) ∈ closedBall (0 : E) 1 := mem_closedBall_self zero_le_one
  have hne : Nonempty N := ⟨φ₁ ⟨i' (EuclideanSpace.single 0 1), fun e => by
    simpa using h'.disc₁.isOpenEmbedding.injective (mem_singleton_iff.1 e)⟩⟩
  have hp₁ : ∀ a : puncturedAt (𝓡 3) (i 0), (a : M₁) ∈ U₁ → f₁ a ≠ i' 0 := fun a ha e => by
    obtain ⟨v, hv, hva⟩ := b₁ a ha ⟨0, h0, e.symm⟩
    have e' : i' v = i' 0 := (e₁ hv).symm.trans ((congrArg f₁ hva).trans e)
    exact a.2 (mem_singleton_iff.2 (hva.symm.trans
      (congrArg i (h'.disc₁.isOpenEmbedding.injective e'))))
  have hp₂ : ∀ b : puncturedAt (𝓡 3) (j 0), (b : M₂) ∈ U₂ → f₂ b ≠ j' 0 := fun b hb e => by
    obtain ⟨v, hv, hvb⟩ := b₂ b hb ⟨0, h0, e.symm⟩
    have e' : j' v = j' 0 := (e₂ hv).symm.trans ((congrArg f₂ hvb).trans e)
    exact b.2 (mem_singleton_iff.2 (hvb.symm.trans
      (congrArg j (h'.disc₂.isOpenEmbedding.injective e'))))
  let G₁ : N₁ → N := fun c => if hc : c = i' 0 then Classical.arbitrary N else φ₁ ⟨c, hc⟩
  let G₂ : N₂ → N := fun c => if hc : c = j' 0 then Classical.arbitrary N else φ₂ ⟨c, hc⟩
  have hG₁ : ∀ c : puncturedAt (𝓡 3) (i' 0), G₁ c = φ₁ c := fun c => dif_neg c.2
  have hG₂ : ∀ c : puncturedAt (𝓡 3) (j' 0), G₂ c = φ₂ c := fun c => dif_neg c.2
  have q₁ := h'.isOpenPush₁ hG₁
  have q₂ := h'.isOpenPush₂ hG₂
  have hglue : ∀ a b, θ₁ a = θ₂ b → (a : M₁) ∈ U₁ → (b : M₂) ∈ U₂ →
      G₁ (f₁ a) = G₂ (f₂ b) := fun a b e ha hb => by
    obtain ⟨u, hu, t, ht, hau, hbu⟩ := (h.eq_iff a b).1 e
    rw [hG₁ ⟨f₁ a, hp₁ a ha⟩, hG₂ ⟨f₂ b, hp₂ b hb⟩]
    refine (h'.eq_iff _ _).2 ⟨u, hu, t, ht, ?_, ?_⟩
    · show f₁ a = _
      rw [hau]
      exact e₁ (by
        rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu ht.1.le]; exact ht.2.le)
    · show f₂ b = _
      rw [hbu]
      exact e₂ (by
        rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu (sub_nonneg.2 ht.2.le)]
        linarith [ht.1])
  have hex : ∀ x : M, ∃ y, (∀ a, θ₁ a = x → (a : M₁) ∈ U₁ → G₁ (f₁ a) = y) ∧
      ∀ b, θ₂ b = x → (b : M₂) ∈ U₂ → G₂ (f₂ b) = y := fun x => by
    by_cases hx : ∃ b, θ₂ b = x ∧ (b : M₂) ∈ U₂
    · obtain ⟨b, rfl, hb⟩ := hx
      exact ⟨G₂ (f₂ b), fun a e ha => hglue a b e ha hb, fun b' e _ => by rw [h.injective₂ e]⟩
    · by_cases hx' : ∃ a, θ₁ a = x
      · obtain ⟨a, rfl⟩ := hx'
        exact ⟨G₁ (f₁ a), fun a' e _ => by rw [h.injective₁ e],
          fun b e hb => absurd ⟨b, e, hb⟩ hx⟩
      · exact ⟨Classical.arbitrary N, fun a e => absurd ⟨a, e⟩ hx',
          fun b e hb => absurd ⟨b, e, hb⟩ hx⟩
  choose F hF₁ hF₂ using hex
  refine ⟨F, fun a ha => ⟨⟨hp₁ a ha, (hF₁ _ a rfl ha).symm.trans (hG₁ ⟨f₁ a, hp₁ a ha⟩)⟩, ?_⟩,
    fun b hb => ⟨⟨hp₂ b hb, (hF₂ _ b rfl hb).symm.trans (hG₂ ⟨f₂ b, hp₂ b hb⟩)⟩, ?_⟩⟩
  · have hv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (Subtype.val : puncturedAt (𝓡 3) (i 0) → M₁) a :=
      (puncturedAt (𝓡 3) (i 0)).isLocalDiffeomorph_val a
    have he : F ∘ θ₁ =ᶠ[𝓝 a] G₁ ∘ f₁ ∘ Subtype.val := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU₁.mem_nhds ha)] with z hz
      exact (hF₁ _ z rfl hz).symm
    have hg := q₁.isLocalDiffeomorphAt _ (hp₁ a ha)
    have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G₁ ∘ f₁ ∘ Subtype.val) a :=
      (hv.comp (K := 𝓡 3) (P := N₁) (hf₁ a ha).1).comp (K := 𝓡 3) (P := N) hg
    have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (θ₁ a) :=
      (h.isLocalDiffeomorph₁ a).of_comp_right (hc.congr_of_eventuallyEq he)
    refine ⟨hd, PreservesOrientationAt.of_comp_right (g := F) (h.orientation₁ a) ?_
      (hd.mdifferentiableAt (by simp)) ((h.isLocalDiffeomorph₁ a).mdifferentiableAt (by simp))⟩
    refine PreservesOrientationAt.congr ?_ he
    exact PreservesOrientationAt.comp (f := f₁ ∘ Subtype.val) (g := G₁)
      (q₁.preservesOrientationAt _ (hp₁ a ha))
      ((hf₁ a ha).2.comp (o₁.isOrientationPreserving_restrict _ a)
        ((hf₁ a ha).1.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp)))
      (hg.mdifferentiableAt (by simp))
      ((hv.comp (K := 𝓡 3) (P := N₁) (hf₁ a ha).1).mdifferentiableAt (by simp))
  · have hv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
        (Subtype.val : puncturedAt (𝓡 3) (j 0) → M₂) b :=
      (puncturedAt (𝓡 3) (j 0)).isLocalDiffeomorph_val b
    have he : F ∘ θ₂ =ᶠ[𝓝 b] G₂ ∘ f₂ ∘ Subtype.val := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU₂.mem_nhds hb)] with z hz
      exact (hF₂ _ z rfl hz).symm
    have hg := q₂.isLocalDiffeomorphAt _ (hp₂ b hb)
    have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (G₂ ∘ f₂ ∘ Subtype.val) b :=
      (hv.comp (K := 𝓡 3) (P := N₂) (hf₂ b hb).1).comp (K := 𝓡 3) (P := N) hg
    have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (θ₂ b) :=
      (h.isLocalDiffeomorph₂ b).of_comp_right (hc.congr_of_eventuallyEq he)
    refine ⟨hd, PreservesOrientationAt.of_comp_right (g := F) (h.orientation₂ b) ?_
      (hd.mdifferentiableAt (by simp)) ((h.isLocalDiffeomorph₂ b).mdifferentiableAt (by simp))⟩
    refine PreservesOrientationAt.congr ?_ he
    exact PreservesOrientationAt.comp (f := f₂ ∘ Subtype.val) (g := G₂)
      (q₂.preservesOrientationAt _ (hp₂ b hb))
      ((hf₂ b hb).2.comp (o₂.isOrientationPreserving_restrict _ b)
        ((hf₂ b hb).1.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp)))
      (hg.mdifferentiableAt (by simp))
      ((hv.comp (K := 𝓡 3) (P := N₂) (hf₂ b hb).1).mdifferentiableAt (by simp))

end IsOrientedConnectedSumBy

end Canon

end
