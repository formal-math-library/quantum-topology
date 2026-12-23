/-
Limits of solutions of quadratic equations of Dirac type.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetProduct
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DiracOperator

/-!
# Limits of solutions of quadratic equations

On a closed three-manifold let `v ↦ D v + β(v, v)` be a quadratic map whose linear part is a system
of Dirac type.  If functions tend to `w` with their first derivatives in square mean, and their
values under this map tend to that of `w` in all orders, up to small multiples of the norms of the
functions in the next order, then the functions tend to `w` in all orders.

## Main result

* `FarTopology.InstantonClosed.tendsto_jetNorm_sub_of_quadratic`
-/

open scoped Manifold ContDiff Topology
open Filter Manifold Module Set

noncomputable section

namespace FarTopology.InstantonClosed

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {σ : Fin 3 → P →L[ℝ] P} {Z : Y → P →L[ℝ] P} {β : Y → P →L[ℝ] P →L[ℝ] P}

/-- **Limits of solutions of quadratic equations** of Dirac type are limits in all orders. -/
theorem tendsto_jetNorm_sub_of_quadratic
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hσ : IsCliffordSystem σ)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ Z)
    (hβ : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P →L[ℝ] P) ∞ β) {ι : Type*} {l : Filter ι}
    {v : ι → Y → P} (hv : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ (v n)) {w : Y → P}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ w)
    (h : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ n in l, jetNorm e k (fun y =>
      systemApply σ Z e (v n) y + β y (v n y) (v n y) -
        (systemApply σ Z e w y + β y (w y) (w y))) ≤ ε * (1 + jetNorm e (k + 1) (v n)))
    (h1 : Tendsto (fun n => jetNorm e 1 (v n - w)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => jetNorm e k (v n - w)) l (𝓝 0) := by
  suffices h2 : ∀ k, 1 ≤ k → Tendsto (fun n => jetNorm e k (v n - w)) l (𝓝 0) from
    squeeze_zero (fun n => jetNorm_nonneg _ _) (fun n => jetNorm_mono k.le_succ _)
      (h2 (k + 1) (by omega))
  clear k
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    obtain ⟨C, hC, hC'⟩ := jetNorm_succ_le_of_diracType he hσ.skew hσ.clifford hZ k
    obtain ⟨B, hB, hB'⟩ := exists_jetNorm_bilin_le_succ he finrank_euclideanSpace_fin
      (ContinuousLinearMap.id ℝ (P →L[ℝ] P)) hk
    obtain ⟨D, hD, hD'⟩ := exists_jetNorm_clm_le he k hβ
    have hβw := hβ.clm_apply hw
    obtain ⟨A, hA, hA'⟩ := exists_jetNorm_clm_le he k hβw
    obtain ⟨F, hF, hF'⟩ := exists_jetNorm_clm_le he k
      ((ContinuousLinearMap.apply ℝ P : P →L[ℝ] (P →L[ℝ] P) →L[ℝ] P).contMDiff.comp hw)
    set W := jetNorm e (k + 1) w
    have hW : 0 ≤ W := jetNorm_nonneg _ _
    have ha (c : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ n in l, c * jetNorm e k (v n - w) ≤ r :=
      Tendsto.eventually_le_const hr (by simpa using ih.const_mul c)
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (jetNorm_nonneg _ _),
      fun δ hδ => ?_⟩
    set m := min (1 / 4) (δ / 8)
    have hm : 0 < m := by positivity
    set ε := m / ((C + 1) * (1 + W))
    have hε : 0 < ε := by positivity
    have hεm : ε * ((C + 1) * (1 + W)) = m := div_mul_cancel₀ _ (by positivity)
    filter_upwards [h k ε hε, ha (C * B * D) (r := 1 / 4) (by norm_num),
      ha (C * (A + F * D + 1)) (r := δ / 8) (by positivity)] with n h2 h3 h4
    set u := v n - w
    have hu : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ u := (hv n).sub hw
    set N := jetNorm e (k + 1) u
    set a := jetNorm e k u
    have hN : 0 ≤ N := jetNorm_nonneg _ _
    have ha0 : 0 ≤ a := jetNorm_nonneg _ _
    have h5 : jetNorm e (k + 1) (v n) ≤ N + W := by
      simpa [u] using jetNorm_add_le he (k + 1) hu hw
    set E : Y → P := fun y => systemApply σ Z e (v n) y + β y (v n y) (v n y) -
      (systemApply σ Z e w y + β y (w y) (w y))
    have hE : ContMDiff (𝓡 3) 𝓘(ℝ, P) ∞ E :=
      ((contMDiff_systemApply he hZ (hv n)).add ((hβ.clm_apply (hv n)).clm_apply (hv n))).sub
        ((contMDiff_systemApply he hZ hw).add ((hβ.clm_apply hw).clm_apply hw))
    have hβu := hβ.clm_apply hu
    have h6 : systemApply σ Z e u = E - ((fun y => β y (u y) (u y)) +
        ((fun y => β y (w y) (u y)) + fun y => β y (u y) (w y))) := by
      funext y
      have h7 : v n = u + w := (sub_add_cancel _ _).symm
      simp only [systemApply, E, h7, frameDeriv_add' _ hu hw, Pi.sub_apply, Pi.add_apply, map_add,
        _root_.add_apply, Finset.sum_add_distrib]
      abel
    have h7 : jetNorm e k (fun y => β y (u y) (u y)) ≤ B * (D * a * N) :=
      (hB' _ hβu u hu).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hD' u hu) hN) hB)
    have h8 : jetNorm e k (systemApply σ Z e u) ≤
        ε * (1 + (N + W)) + (B * (D * a * N) + (A * a + F * (D * a))) := by
      have i1 := hβu.clm_apply hu
      have i2 := hβw.clm_apply hu
      have i3 := hβu.clm_apply hw
      rw [h6]
      exact (jetNorm_sub_le he k hE (i1.add (i2.add i3))).trans (add_le_add
        (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hε.le))
        ((jetNorm_add_le he k i1 (i2.add i3)).trans (add_le_add h7
          ((jetNorm_add_le he k i2 i3).trans (add_le_add (hA' u hu)
            ((hF' _ hβu).trans (mul_le_mul_of_nonneg_left (hD' u hu) hF)))))))
    have h9 : N ≤ C * (ε * (1 + (N + W)) + (B * (D * a * N) + (A * a + F * (D * a))) + a) :=
      (hC' u hu).trans (mul_le_mul_of_nonneg_left (add_le_add_left h8 a) hC)
    have h10 : C * ε * (1 + W) ≤ m := by
      rw [← hεm]
      nlinarith
    have h11 : C * ε ≤ 1 / 4 := by
      refine le_trans ?_ (h10.trans (min_le_left _ _))
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have h12 := h10.trans (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right h11 hN, mul_le_mul_of_nonneg_right h3 hN]

end FarTopology.InstantonClosed
