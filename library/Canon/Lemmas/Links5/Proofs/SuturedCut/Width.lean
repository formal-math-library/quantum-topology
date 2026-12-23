/-
Diffeomorphisms between the cuts of two widths that preserve the orientation.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Family
import Canon.KnotFloer.Proofs.Fibred.CutLevelFlows
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Cuts of two widths

The flow of a smooth field carries the cuts of two admissible widths along one sheet to each other.
So there is a diffeomorphism between them that preserves every orientation.

## Main results

* `Links5.SuturedCut.exists_diffeomorph_cut`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon Canon.Sutured FarFloer.FibredDetection

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}

/-- Where a function changes at constant speed, it is linear along the orbits. -/
theorem eventually_flow_eq_add_mul (hΦ : IsFlowOf Φ X) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {a : ℝ} {V : Set N} (hV : IsOpen V)
    (hX : ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X y) = a) {x : N} {r : ℝ} (hr : Φ r x ∈ V) :
    ∀ᶠ r' in 𝓝 r, f (Φ r' x) = f (Φ r x) + a * (r' - r) := by
  have hγ : Continuous fun p => Φ p x :=
    hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 ((hV.preimage hγ).mem_nhds hr)
  filter_upwards [Metric.ball_mem_nhds r he] with r' hr'
  have h := hΦ.apply_eq_add_mul hf (c := a) (x := Φ r x) (τ := r' - r) fun p hp => by
    rw [← hΦ.map_add]
    refine hX _ (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hr' ⊢
    rw [add_sub_cancel_right]
    exact (by simpa using abs_sub_left_of_mem_uIcc hp : |p| ≤ |r' - r|).trans_lt hr'
  rwa [← hΦ.map_add, sub_add_cancel] at h

variable [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- **Cuts of two widths.**  A diffeomorphism that preserves every orientation carries one cut to
the other, with the signs of the suture function on the edge. -/
theorem exists_diffeomorph_cut (hφ : P.IsSheet φ) {ε δ : ℝ} (hε : P.IsAdmissibleWidth φ ε)
    (hδ : δ ∈ Ioc 0 ε) :
    ∃ D : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ o : Manifold.Orientation (𝓡 3) N, o.Preserves o D) ∧
      ∀ x, (0 < P.cutHeight φ δ (D x) ↔ 0 < P.cutHeight φ ε x) ∧
        (P.cutHeight φ δ (D x) = 0 ↔ P.cutHeight φ ε x = 0) ∧
        (P.cutHeight φ ε x = 0 → (0 < P.cutSign φ (D x) ↔ 0 < P.cutSign φ x) ∧
          (P.cutSign φ (D x) = 0 ↔ P.cutSign φ x = 0)) := by
  set G : N → ℝ := fun x => Piece.cutGauge φ x * P.height x
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := contMDiff_cutGauge_mul_height hφ
  have hS := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  have hreg := fun x (hx : x ∈ {x | 0 ≤ P.height x ∧ G x ∈ Icc δ ε}) =>
    regular_of_cutGauge_mul_mem hφ hε ⟨hδ.1.trans_le hx.2.1, hx.2.2⟩
  obtain ⟨θ, hθ, Φ, X, V, hΦ, hV, hCV, hX⟩ := exists_pairFlow (isCompact_levelBand hφ δ ε) hG hS
    (fun x hx => (hreg x hx).1) (fun x hx => (hreg x hx).2) (δ - ε) 0
  let ψ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := fun x => by rw [← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
      right_inv := fun x => by rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero]
      contMDiff_toFun := hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨ψ 1, fun o => Manifold.Orientation.preserves_of_diffeomorph_family o ψ hΦ.contMDiff
    (Diffeomorph.ext hΦ.map_zero) 1, fun x => ?_⟩
  -- the height over the level that moves from `ε` to `δ`
  let w : ℝ → ℝ := fun t => G (Φ t x) - (ε + (δ - ε) * t)
  have hw : Continuous w := (hG.continuous.comp (hΦ.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const))).sub (by fun_prop)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 → 0 ≤ P.height (Φ t x) ∧ G (Φ t x) ∈ Icc δ ε := by
    intro t ht h
    have h1 : G (Φ t x) = ε + (δ - ε) * t := sub_eq_zero.1 h
    have h2 : G (Φ t x) ∈ Icc δ ε := by
      rw [h1]
      constructor <;> nlinarith [ht.1, ht.2, hδ.2]
    exact ⟨(height_pos_of_cutGauge_mul (hδ.1.trans_le h2.1)).le, h2⟩
  have hzero : ∀ q ∈ Icc (0 : ℝ) 1, w q = 0 → ∀ t ∈ Icc (0 : ℝ) 1, w t = 0 := fun q hq h t ht =>
    (eq_of_locally_eq hw hq (fun r hr hrq => by
      have h1 := eventually_flow_eq_add_mul hΦ hG hV (fun y hy => (hX y hy).1)
        (hCV (hmem r hr (hrq.trans h)))
      filter_upwards [nhdsWithin_le_nhds h1] with r' h2
      simp only [w, h2]
      ring) t ht).trans h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hw0 : w 0 = P.cutHeight φ ε x := by simp [w, G, hΦ.map_zero, Piece.cutHeight]
  have hw1 : w 1 = P.cutHeight φ δ (ψ 1 x) := by
    show G (Φ 1 x) - (ε + (δ - ε) * 1) = G (Φ 1 x) - δ
    ring
  rw [← hw0, ← hw1]
  refine ⟨pos_iff_of_zero_iff hw.continuousOn fun t ht => ⟨fun h => hzero t ht h 0 h0,
    fun h => hzero 0 h0 h t ht⟩, ⟨fun h => hzero 1 h1 h 0 h0, fun h => hzero 0 h0 h 1 h1⟩,
    fun h => ?_⟩
  rcases flow_eq_or_le hΦ hS hθ zero_le_one fun p hp h' =>
    (hX _ (hCV (hmem p hp (hzero 0 h0 h p hp)))).2 h' with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [show P.cutSign φ (ψ 1 x) = P.cutSign φ x from h2 1 h1]
    exact ⟨.rfl, .rfl⟩
  · have h3 : θ ≤ P.cutSign φ (ψ 1 x) := h3
    exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩
  · have h3 : P.cutSign φ (ψ 1 x) ≤ -θ := h3
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩

end Links5.SuturedCut

end
