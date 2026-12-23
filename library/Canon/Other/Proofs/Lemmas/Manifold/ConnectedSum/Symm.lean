import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc

/-!
# Connected sums are symmetric

Reflecting both discs turns a connected sum of two oriented manifolds into one of the same
manifolds in the other order.

## Main results

* `Canon.IsOrientedConnectedSum.symm`
-/

noncomputable section

open Set Metric Topology Module Function
open scoped Manifold ContDiff

namespace Canon

open PuncturedSum

variable {m : ℕ} {M₁ M₂ M : Type*}
  [TopologicalSpace M₁] [ChartedSpace (V m) M₁] [IsManifold (𝓡 (m + 1)) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (V m) M₂] [IsManifold (𝓡 (m + 1)) ∞ M₂]
  [TopologicalSpace M] [ChartedSpace (V m) M] [IsManifold (𝓡 (m + 1)) ∞ M]
  {o₁ : ManifoldOrientation (𝓡 (m + 1)) M₁} {o₂ : ManifoldOrientation (𝓡 (m + 1)) M₂}
  {o : ManifoldOrientation (𝓡 (m + 1)) M}

/-- A reflected disc is a disc for the opposite orientation. -/
theorem IsOrientedDisc.comp_reflect {i : V m → M₁} (h : IsOrientedDisc (-o₁) i) :
    IsOrientedDisc o₁ (i ∘ reflect m) := by
  have hr := (reflect m).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  refine .of_isOrientationPreserving
    (h.isOpenEmbedding.comp (reflect m).toHomeomorph.isOpenEmbedding)
    (fun v => (hr v).comp (K := 𝓡 (m + 1)) (P := M₁) (h.isLocalDiffeomorph (reflect m v)))
    fun v => ?_
  exact PreservesOrientationAt.comp (o' := -standardOrientation (m + 1))
    (preservesOrientationAt_neg_left_iff.2 (h.preservesOrientationAt (reflect m v)))
    (isOrientationPreserving_reflect m v) ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    ((hr v).mdifferentiableAt (by simp))

/-- A connected sum is one of the summands in the other order. -/
theorem IsOrientedConnectedSum.symm (h : IsOrientedConnectedSum o₁ o₂ o) :
    IsOrientedConnectedSum o₂ o₁ o := by
  obtain ⟨c₁, c₂, i₁, i₂, ψ₁, ψ₂, h⟩ := h
  have h0 : reflect m (0 : V m) = 0 := map_zero _
  let r₁ : puncturedAt (𝓡 (m + 1)) ((i₁ ∘ reflect m) 0) →
      puncturedAt (𝓡 (m + 1)) (i₁ 0) := fun a =>
    ⟨a, fun e => a.2 ((mem_singleton_iff.1 e).trans (congrArg i₁ h0).symm)⟩
  let r₂ : puncturedAt (𝓡 (m + 1)) ((i₂ ∘ reflect m) 0) →
      puncturedAt (𝓡 (m + 1)) (i₂ 0) := fun a =>
    ⟨a, fun e => a.2 ((mem_singleton_iff.1 e).trans (congrArg i₂ h0).symm)⟩
  have hr₁ : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ r₁ :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val
  have hr₂ : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ r₂ :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val
  have hd₁ : IsOrientedDisc (-o₁) (i₁ ∘ reflect m) :=
    IsOrientedDisc.comp_reflect (by rw [neg_neg]; exact h.disc₁ : IsOrientedDisc (- -o₁) i₁)
  have hor₁ : IsOrientationPreserving (o₁.restrict _) (o₁.restrict _) r₁ := fun a =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o₁)
      (o₁.isOrientationPreserving_restrict _ (r₁ a)) (o₁.isOrientationPreserving_restrict _ a)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (hr₁.mdifferentiable (by simp) a)
  have hor₂ : IsOrientationPreserving (o₂.restrict _) (o₂.restrict _) r₂ := fun a =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o₂)
      (o₂.isOrientationPreserving_restrict _ (r₂ a)) (o₂.isOrientationPreserving_restrict _ a)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (hr₂.mdifferentiable (by simp) a)
  have hs₁ := h.isLocalDiffeomorph₁.contMDiff
  have hs₂ := h.isLocalDiffeomorph₂.contMDiff
  have hR₁ : Surjective r₁ := fun a =>
    ⟨⟨a, fun e => a.2 ((mem_singleton_iff.1 e).trans (congrArg i₁ h0))⟩, rfl⟩
  have hR₂ : Surjective r₂ := fun a =>
    ⟨⟨a, fun e => a.2 ((mem_singleton_iff.1 e).trans (congrArg i₂ h0))⟩, rfl⟩
  refine ⟨c₂, c₁, _, _, ψ₂ ∘ r₂, ψ₁ ∘ r₁, .of_contMDiff h.disc₂.comp_reflect hd₁
    (hs₂.comp hr₂) (hs₁.comp hr₁) (h.injective₂.comp fun a b e => Subtype.ext
      (show (r₂ a : M₂) = r₂ b from congrArg Subtype.val e))
    (h.injective₁.comp fun a b e => Subtype.ext
      (show (r₁ a : M₁) = r₁ b from congrArg Subtype.val e))
    (h.orientation₂.comp hor₂ (hs₂.mdifferentiable (by simp)) (hr₂.mdifferentiable (by simp)))
    (h.orientation₁.comp hor₁ (hs₁.mdifferentiable (by simp)) (hr₁.mdifferentiable (by simp)))
    ?_ fun b a => ?_⟩
  · rw [hR₁.range_comp, hR₂.range_comp, union_comm, h.cover]
  · rw [comp_apply, comp_apply, eq_comm, h.eq_iff]
    have hsph : ∀ {u : V m}, u ∈ sphere (0 : V m) 1 → reflect m u ∈ sphere (0 : V m) 1 :=
      fun hu => by simpa using hu
    refine ⟨fun ⟨u, hu, t, ht, ha, hb⟩ => ⟨(reflect m).symm u, by simpa using hu, 1 - t,
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩,
      fun ⟨u, hu, t, ht, hb, ha⟩ => ⟨reflect m u, hsph hu, 1 - t,
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩⟩
    · simpa [r₂] using hb
    · simpa [r₁] using ha
    · simpa [r₁] using ha
    · simpa [r₂] using hb

end Canon
