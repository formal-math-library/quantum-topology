/-
Homotopies of solvable operators through terms of order zero.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionInverse
import Canon.Lemmas.SpectralFlow.StretchedFamily

/-!
# Homotopies through terms of order zero

Symmetric operators `A p` on the space `S` of smooth sections which move continuously, in the norm
of operators, differ by terms which extend to the completion of `S`.  So a family of solvable
operators has no spectral flow if it can be moved to a family bounded below while the operators at
its two ends stay bounded below; the operators on the way need not be regular.

## Main results

* `SpectralFlow.exists_continuous_extension`: the extension of the differences.
* `SpectralFlow.IsSpectralFlow.eq_zero_of_bounded_homotopy`: no flow.
-/

open Filter Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The differences of operators which move continuously extend to the completion. -/
theorem exists_continuous_extension {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {A : X → End ℝ S}
    (hc : ∀ p, ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ v, ‖A q v - A p v‖ ≤ ε * ‖v‖) (o : X) :
    ∃ K : X → Completion S →L[ℝ] Completion S, Continuous K ∧
      ∀ p (v : S), K p (v : Completion S) = (A p v : Completion S) - (A o v : Completion S) := by
  have hb : ∀ p, ∃ C : ℝ, ∀ v, ‖(A p - A o) v‖ ≤ C * ‖v‖ := fun p => by
    refine PreconnectedSpace.induction₂' (fun q p => ∃ C : ℝ, ∀ v, ‖(A p - A q) v‖ ≤ C * ‖v‖)
      (fun q => ?_) ⟨fun p q r ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C' + C, fun v => ?_⟩⟩ o p
    · filter_upwards [hc q 1 one_pos] with p hp
      exact ⟨⟨1, hp⟩, 1, fun v => by rw [LinearMap.sub_apply, norm_sub_rev]; exact hp v⟩
    · rw [← sub_add_sub_cancel (A r) (A q) (A p), LinearMap.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC' v) (hC v))
  have hK : ∀ p (v : S), ((A p - A o).mkContinuousOfExistsBound (hb p)).completion v =
      (A p v : Completion S) - (A o v : Completion S) := fun p v => by simp [Completion.coe_sub]
  refine ⟨fun p => ((A p - A o).mkContinuousOfExistsBound (hb p)).completion, ?_, hK⟩
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc p (ε / 2) (half_pos hε)] with q hq
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    rw [sub_apply, hK, hK, sub_sub_sub_cancel_right, ← Completion.coe_sub, Completion.norm_coe,
      Completion.norm_coe]
    exact hq v

variable {A : ℝ × ℝ → End ℝ S}

/-- **No flow.**  A family of solvable operators which can be moved to one bounded below, with ends
bounded below on the way, has no spectral flow. -/
theorem IsSpectralFlow.eq_zero_of_bounded_homotopy (hs : ∀ p, (A p).IsSymmetric)
    (hc : ∀ p, ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 p, ∀ v, ‖A q v - A p v‖ ≤ ε * ‖v‖)
    (h0 : ∀ t, SolvableOperator (A (0, t)))
    (hends : ∀ s, ∀ t ∈ ({0, 1} : Set ℝ), ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * ‖A (s, t) v‖)
    (h1 : ∀ t, ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * ‖A (1, t) v‖) {n : ℤ}
    (hn : IsSpectralFlow (fun t => (A (0, t)).toPMap ⊤) 0 1 n) : n = 0 := by
  obtain ⟨K, hKc, hK⟩ := exists_continuous_extension hc (0, 0)
  have hinj : Function.Injective (A (0, 0)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨C, hC⟩ := hends 0 0 (by simp)
    simpa [hv] using hC v
  obtain ⟨D, hDc, hDs, hDi, hDT⟩ := exists_completion_inverse (h0 0) hinj
  have hKs : ∀ p x y, ⟪K p x, y⟫ = ⟪x, K p y⟫ := fun p x y => by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u v =>
      simp only [hK, ← Completion.coe_sub, Completion.inner_coe, inner_sub_left, inner_sub_right,
        hs _ u v]
  set G : ℝ → ℝ → Completion S →L[ℝ] Completion S := fun s t =>
    ContinuousLinearMap.id ℝ (Completion S) + K (s, t) ∘L D with hG
  have hreg : ∀ s t, CompactResolvent D (G s t) := fun s t =>
    compactResolvent_add_comp hDc hDs hDi (hKs (s, t))
  have hsurj : ∀ f : S, ∃ u, A (0, 0) u = f := fun f => by
    obtain ⟨u, hu, -⟩ := (h0 0).exists_apply_sub_eq 0 (f := f) fun z hz => by
      rw [hinj (hz.trans (by rw [zero_smul, map_zero]) : A (0, 0) z = A (0, 0) 0), inner_zero_right]
    exact ⟨u, by rwa [zero_smul, sub_zero] at hu⟩
  have hker : ∀ s t, (∃ C : ℝ, ∀ v, ‖v‖ ≤ C * ‖A (s, t) v‖) →
      eigenspace (CompactResolvent.toPMap D (G s t)) 0 = ⊥ := fun s t ⟨C, hC⟩ => by
    have h : ∀ x, ‖D x‖ ≤ C * ‖G s t x‖ := fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih f =>
        obtain ⟨u, rfl⟩ := hsurj f
        simp only [hG, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          hDT, hK, add_sub_cancel, Completion.norm_coe]
        exact hC u
    rw [CompactResolvent.eigenspace_toPMap_eq_bot_iff hDi, zero_smul, sub_zero,
      injective_iff_map_eq_zero]
    intro x hx
    have h1 := h x
    rw [hx, norm_zero, mul_zero, norm_le_zero_iff] at h1
    exact hDi (h1.trans (map_zero D).symm)
  have hcount : ∀ s, ∀ t ∈ ({0, 1} : Set ℝ),
      eigenCount (CompactResolvent.toPMap D (G s t)) {0} = 0 := fun s t ht => by
    rw [eigenCount, spectralSubspace, iSup_singleton, hker s t (hends s t ht), finrank_bot]
  have hH : IsSpectralFlow (fun t => CompactResolvent.toPMap D (G 0 t)) 0 1 n :=
    hn.map_of_eigenspace_eq (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap
      (Completion.coe_injective _) fun t μ =>
        eigenspace_toPMap_completion hDs hDi hDT (hKs _) (h0 t).toRegularOperator (hK _) μ
  refine (CompactResolvent.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_one LinearMap.id
    Function.injective_id (D := fun s t => CompactResolvent.toPMap D (G s t)) (G := G)
    (fun s _ t _ μ => (Submodule.map_id _).symm) (fun s _ t _ => hreg s t) (by fun_prop)
    (fun s _ t ht => (hcount s t ht).trans (hcount 0 t ht).symm) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hH).eq_zero_of_forall_eigenspace_zero fun t _ => hker 1 t (h1 t)

end SpectralFlow
