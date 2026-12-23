/-
The index of a path of terms is minus the flow between the operators of its ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TestVectors

/-!
# The index on the completion

Let `T₀` be symmetric on a space `S` and let the terms `B t` on its completion tend to extensions
of `T₀ - T` and `T₀ - T₁`, with `T` and `T₁` solvable and injective.  The equation
`v' - T₀ v + B(t) v = f` against the vectors of `S` then has as index minus the flow, through the
inverse of `T`, from `T` to `T₁`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_index_eq_neg_segmentFlow`: the index.
-/

open Set Module Filter Topology UniformSpace
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T T₀ T₁ : End ℝ S}

/-- **The index is minus the flow** from `T` to `T₁`. -/
theorem exists_index_eq_neg_segmentFlow (hT : SolvableOperator T) (hinj : Function.Injective T)
    (hT₁ : SolvableOperator T₁) (hinj₁ : Function.Injective T₁) (hs0 : T₀.IsSymmetric)
    {i : S →ₗ[ℝ] Completion S} (hi : ∀ u, i u = (u : Completion S))
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {Bm Bp : Completion S →L[ℝ] Completion S}
    (hBm : ∀ u : S, Bm (u : Completion S) = ((T₀ u - T u : S) : Completion S))
    (hBp : ∀ u : S, Bp (u : Completion S) = ((T₀ u - T₁ u : S) : Completion S))
    (hm : Tendsto B atBot (𝓝 Bm)) (hp : Tendsto B atTop (𝓝 Bp)) :
    ∃ D K : Completion S →L[ℝ] Completion S,
      IsCompactOperator D ∧ (D : End ℝ (Completion S)).IsSymmetric ∧ Function.Injective D ∧
      (∀ u : S, D (T u : Completion S) = (u : Completion S)) ∧
      (∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) ∧
      (∀ u : S, K (u : Completion S) = (T₁ u : Completion S) - (T u : Completion S)) ∧
      index i (-(i ∘ₗ T₀)) B =
        -SpectralFlow.segmentFlow D
          (fun L => ContinuousLinearMap.id ℝ (Completion S) + L ∘L D) 0 K := by
  obtain ⟨D, hDc, hDs, hDi, hDT⟩ := exists_completion_inverse hT hinj
  have hsurj : Function.Surjective (T) := fun f => by
    obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq 0 (f := f) fun z hz => by
      rw [hinj (hz.trans (by rw [zero_smul, map_zero]) :
        T z = T 0), inner_zero_right]
    exact ⟨u, by rwa [zero_smul, sub_zero] at hu⟩
  have hGs : ∀ x y, ⟪(-Bm) x, y⟫ = ⟪x, (-Bm) y⟫ := fun x y => by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u v =>
      simp only [neg_apply, inner_neg_left, inner_neg_right, hBm, Completion.inner_coe,
        inner_sub_left, inner_sub_right, hs0 u v, hT.isSymmetric u v]
  have hKc : ∀ u : S, (Bm - Bp) (u : Completion (S)) =
      (T₁ u : Completion (S)) -
        (T u : Completion (S)) := fun u => by
    rw [sub_apply, hBm, hBp, Completion.coe_sub, Completion.coe_sub, sub_sub_sub_cancel_left]
  have hKs : ∀ x y, ⟪(Bm - Bp) x, y⟫ = ⟪x, (Bm - Bp) y⟫ := fun x y => by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u v =>
      simp only [hKc, inner_sub_left, inner_sub_right, Completion.inner_coe,
        hT.isSymmetric u v, hT₁.isSymmetric u v]
  have h0 : Function.Injective
      (ContinuousLinearMap.id ℝ (Completion S) + (Bm - Bp) ∘L D) := by
    have hbot := eigenspace_toPMap_completion hDs hDi hDT hKs hT₁.toRegularOperator hKc 0
    rw [show SpectralFlow.eigenspace (T₁.toPMap ⊤) 0 = ⊥ from
      (Submodule.eq_bot_iff _).2 fun v hv => hinj₁ (by
        rw [SpectralFlow.mem_eigenspace_toPMap_iff.1 hv, zero_smul, map_zero]),
      Submodule.map_bot, SpectralFlow.CompactResolvent.eigenspace_toPMap_eq_bot_iff hDi] at hbot
    simpa using hbot
  refine ⟨D, Bm - Bp, hDc, hDs, hDi, hDT, hKs, hKc, ?_⟩
  set K : ℝ →ᵇ (Completion (S) →L[ℝ] Completion (S)) :=
    BoundedContinuousFunction.const ℝ Bm - B
  rw [index_inverse (T := T) (G := -Bm) hi hsurj hDT (fun u => by
    rw [neg_apply, hBm, Completion.coe_sub, neg_sub]) hGs,
    show (fun t => B t + -Bm) = ⇑(-K) from funext fun t => by simp [K, sub_eq_add_neg]]
  exact index_eq_neg_segmentFlow hDc hDs hDi K
    (by simpa [K, Pi.sub_def] using (tendsto_const_nhds (x := Bm)).sub hm)
    (tendsto_const_nhds.sub hp)
    (fun x y => by simp) hKs
    (by rw [ContinuousLinearMap.zero_comp, add_zero]; exact Function.injective_id) h0

end FarTopology.InstantonClosed.Cylinder
