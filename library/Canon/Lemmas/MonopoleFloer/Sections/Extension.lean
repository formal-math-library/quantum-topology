/-
Sections of the line bundle of a basepoint on the completions.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.Sections.Order

/-!
# Sections on the completions

A section of the line bundle of a basepoint is differentiable in some Sobolev norm.  So it extends
from the smooth triples near a given one to their completion.

## Main results

* `MonopoleFloer.exists_forall_tendsto`: limits of functions that are differentiable on a dense set.
* `MonopoleFloer.IsSectionFamily.exists_extension`: sections in an order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Extension

variable {F X H V : Type*} [NormedAddCommGroup F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Functions that are differentiable on a dense set, uniformly in a parameter, have limits. -/
theorem exists_forall_tendsto {i : X → H} (hi : DenseRange i) {x₀ : H} {L : H →L[ℝ] V}
    {f : F → X → V} (hf : ∀ η > 0, ∃ r > 0, ∀ κ v v', ‖κ‖ < r → ‖i v - x₀‖ < r → ‖i v' - x₀‖ < r →
      ‖f κ v - f κ v' - L (i v - i v')‖ ≤ η * ‖i v - i v'‖) :
    (∃ r > 0, ∀ κ x, ‖κ‖ < r → ‖x - x₀‖ < r →
      Tendsto (f κ) (comap i (𝓝 x)) (𝓝 (limUnder (comap i (𝓝 x)) (f κ)))) ∧
    (∃ r > 0, ∀ κ v, ‖κ‖ < r → ‖i v - x₀‖ < r → limUnder (comap i (𝓝 (i v))) (f κ) = f κ v) ∧
    ∀ η > 0, ∃ r > 0, ∀ κ x x', ‖κ‖ < r → ‖x - x₀‖ < r → ‖x' - x₀‖ < r →
      ‖limUnder (comap i (𝓝 x)) (f κ) - limUnder (comap i (𝓝 x')) (f κ) - L (x - x')‖ ≤
        η * ‖x - x'‖ := by
  have hne (x : H) : (comap i (𝓝 x)).NeBot := comap_neBot_iff.2 fun t ht =>
    let ⟨a, ha⟩ := hi.mem_nhds ht
    ⟨a, ha⟩
  have hit (x : H) : Tendsto i (comap i (𝓝 x)) (𝓝 x) := tendsto_comap
  obtain ⟨r, hr, h1⟩ := hf 1 one_pos
  have h2 {κ v v'} (hκ : ‖κ‖ < r) (hv : ‖i v - x₀‖ < r) (hv' : ‖i v' - x₀‖ < r) :
      ‖f κ v - f κ v'‖ ≤ (1 + ‖L‖) * ‖i v - i v'‖ := by
    have h3 := norm_add_le (f κ v - f κ v' - L (i v - i v')) (L (i v - i v'))
    rw [sub_add_cancel] at h3
    linarith [h1 κ v v' hκ hv hv', L.le_opNorm (i v - i v')]
  have hnear {x : H} {r : ℝ} (hx : ‖x - x₀‖ < r) : ∀ᶠ v in comap i (𝓝 x), ‖i v - x₀‖ < r :=
    (((hit x).sub_const x₀).norm).eventually_lt_const hx
  have h3 {κ x} (hκ : ‖κ‖ < r) (hx : ‖x - x₀‖ < r) :
      Tendsto (f κ) (comap i (𝓝 x)) (𝓝 (limUnder (comap i (𝓝 x)) (f κ))) := by
    refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff.2 ⟨hne x, ?_⟩))
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    have h4 : Tendsto (fun p : X × X => (1 + ‖L‖) * ‖i p.1 - i p.2‖)
        (comap i (𝓝 x) ×ˢ comap i (𝓝 x)) (𝓝 0) := by
      simpa using ((((hit x).comp tendsto_fst).sub ((hit x).comp tendsto_snd)).norm).const_mul
        (1 + ‖L‖)
    refine squeeze_zero' (.of_forall fun p => dist_nonneg) ?_ h4
    filter_upwards [(hnear hx).prod_mk (hnear hx)] with p hp
    exact (dist_eq_norm _ _).trans_le (h2 hκ hp.1 hp.2)
  refine ⟨⟨r, hr, fun κ x => h3⟩, ⟨r, hr, fun κ v hκ hv => ?_⟩, fun η hη => ?_⟩
  · refine tendsto_nhds_unique (h3 hκ hv) (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    have h4 : Tendsto (fun v' => (1 + ‖L‖) * ‖i v' - i v‖) (comap i (𝓝 (i v))) (𝓝 0) := by
      simpa using (((hit (i v)).sub_const (i v)).norm).const_mul (1 + ‖L‖)
    exact squeeze_zero' (.of_forall fun p => norm_nonneg _)
      ((hnear hv).mono fun v' hv' => h2 hκ hv' hv) h4
  · obtain ⟨r', hr', h4⟩ := hf η hη
    refine ⟨min r r', lt_min hr hr', fun κ x x' hκ hx hx' => ?_⟩
    rw [lt_min_iff] at hκ hx hx'
    have h5 := (hit x).comp (tendsto_fst (f := comap i (𝓝 x)) (g := comap i (𝓝 x')))
    have h6 := (hit x').comp (tendsto_snd (f := comap i (𝓝 x)) (g := comap i (𝓝 x')))
    have h7 := ((h3 hκ.1 hx.1).comp (tendsto_fst (g := comap i (𝓝 x')))).sub
      ((h3 hκ.1 hx'.1).comp (tendsto_snd (f := comap i (𝓝 x))))
    refine le_of_tendsto_of_tendsto (h7.sub ((L.continuous.tendsto _).comp (h5.sub h6))).norm
      (((h5.sub h6).norm).const_mul η) ?_
    filter_upwards [(hnear hx.2).prod_mk (hnear hx'.2)] with p hp
    exact h4 κ p.1 p.2 hκ.2 hp.1 hp.2

omit [NormedSpace ℝ H] in
/-- The zeros of the limits of an equivariant function are invariant. -/
private theorem limUnder_comap_eq_zero {i : X → H} (hi : DenseRange i) {f : X → ℂ} {ρ : ℝ → H → H}
    (hρ : ∀ α, Continuous (ρ α)) (hρρ : ∀ α x, ρ (-α) (ρ α x) = x) {c : ℝ → ℂ} (hc : ∀ α, c α ≠ 0)
    (hf : ∀ α v, ∃ w, i w = ρ α (i v) ∧ f w = c α * f v) (α : ℝ) {x : H}
    (hx : limUnder (comap i (𝓝 x)) f = 0) : limUnder (comap i (𝓝 (ρ α x))) f = 0 := by
  have hne (x : H) : (comap i (𝓝 x)).NeBot := comap_neBot_iff.2 fun t ht =>
    let ⟨a, ha⟩ := hi.mem_nhds ht
    ⟨a, ha⟩
  have h3 (α : ℝ) {x : H} {z : ℂ} (h : Tendsto f (comap i (𝓝 x)) (𝓝 z)) :
      Tendsto f (comap i (𝓝 (ρ α x))) (𝓝 ((c (-α))⁻¹ * z)) := by
    choose R hR hRf using hf (-α)
    have h4 : Tendsto R (comap i (𝓝 (ρ α x))) (comap i (𝓝 x)) := by
      rw [tendsto_comap_iff]
      have h5 := ((hρ (-α)).tendsto (ρ α x)).comp (tendsto_comap (f := i))
      rw [hρρ] at h5
      exact h5.congr fun v => (hR v).symm
    refine ((h.comp h4).const_mul _).congr fun v => ?_
    rw [Function.comp_apply, hRf, inv_mul_cancel_left₀ (hc _)]
  by_cases h4 : ∃ z, Tendsto f (comap i (𝓝 x)) (𝓝 z)
  · obtain ⟨z, hz⟩ := h4
    rw [hz.limUnder_eq] at hx
    rw [(h3 α hz).limUnder_eq, hx, mul_zero]
  · rw [limUnder_of_not_tendsto h4] at hx
    refine (limUnder_of_not_tendsto fun ⟨z, hz⟩ => h4 ?_).trans hx
    have h5 := h3 (-α) hz
    rw [hρρ] at h5
    exact ⟨_, h5⟩

end Extension

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) [T2Space Y]
  [ConnectedSpace Y] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Y}
  {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {S : F → BlownUp Y → ℂ}
  (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
    ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
      ∀ n, J (hT.embed n v) = hT.embed n w)

omit [T2Space Y] [ConnectedSpace Y] in
include hu0 hJ in
/-- The values of sections at triples after constant gauge transformations. -/
theorem IsSectionFamily.exists_rotate (hS : IsSectionFamily e.isFrame u p S) (α : ℝ)
    (v : FrameFields e.isFrame SpinorPair) : ∃ w : FrameFields e.isFrame SpinorPair,
      (∀ n, hT.embed n w = rotate J α (hT.embed n v)) ∧
      ∀ κ, S κ (pairPoint e.toFun (extendedSection.symm ⇑w).2) =
        Complex.exp (α * Complex.I) * S κ (pairPoint e.toFun (extendedSection.symm ⇑v).2) := by
  choose R hR hJR using hJ
  refine ⟨v + Real.sin α • R v + (1 - Real.cos α) • R (R v), fun n => by
    simp only [SemilinearFlow.rotate_apply, hJR, map_add, map_smul], fun κ => ?_⟩
  have h1 := Complex.norm_exp_ofReal_mul_I α
  rw [coe_add_phase hu0 hR v α, LinearEquiv.symm_apply_apply, pairPoint_turn hu0 h1]
  exact (hS.isBasepointSection κ).1 _ _ (const_mem_gaugeGroup h1)
    (isSmoothField_pairPoint (isSmoothExtended_symm v.contMDiff).2)

include hu hu0 hJ

/-- **Sections in an order**: near a triple the sections extend to the completion, where they are
differentiable and their zeros are invariant under rotations. -/
theorem IsSectionFamily.exists_extension [CompleteSpace F] (hS : IsSectionFamily e.isFrame u p S)
    (hJc : IsCircleAction b lam J)
    {v₀ : FrameFields e.isFrame SpinorPair} (h0 : (extendedSection.symm ⇑v₀).2.2 ≠ 0) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ (L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] ℂ)
      (T : F → Completion (FrameFields e.isFrame SpinorPair) → ℂ),
      (∀ v, HasDerivAt (fun t : ℝ => S 0 (pairPoint e.toFun (extendedSection.symm ⇑(v₀ + t • v)).2))
        (L (hT.embed (n + 2) v)) 0) ∧
      (∀ κ α x, T κ x = 0 → T κ (rotate J α x) = 0) ∧
      (∃ r > 0, ∀ κ v, ‖κ‖ < r → ‖hT.embed (n + 2) v - hT.embed (n + 2) v₀‖ < r →
        T κ (hT.embed (n + 2) v) = S κ (pairPoint e.toFun (extendedSection.symm ⇑v).2)) ∧
      ∀ η > 0, ∃ r > 0, ∀ κ x x', ‖κ‖ < r → ‖x - hT.embed (n + 2) v₀‖ < r →
        ‖x' - hT.embed (n + 2) v₀‖ < r → ‖T κ x - T κ x' - L (x - x')‖ ≤ η * ‖x - x'‖ := by
  obtain ⟨n₀, L, hL, h⟩ := hS.exists_order hu hu0 (hT := hT) h0
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk (v : FrameFields e.isFrame SpinorPair) :
      (hT.inclusion ^ k) (hT.embed (n₀ + k + 2) v) = hT.embed (n₀ + 2) v := by
    rw [add_right_comm]
    exact hT.inclusion_pow_embed (n₀ + 2) k v
  set C := ‖hT.inclusion ^ k‖ + 1
  have hC : 0 < C := by positivity
  have hkC (v : FrameFields e.isFrame SpinorPair) :
      ‖hT.embed (n₀ + 2) v‖ ≤ C * ‖hT.embed (n₀ + k + 2) v‖ := by
    rw [← hk]
    exact ((hT.inclusion ^ k).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set f := fun κ (v : FrameFields e.isFrame SpinorPair) =>
    S κ (pairPoint e.toFun (extendedSection.symm ⇑v).2)
  obtain ⟨-, h1, h2⟩ := exists_forall_tendsto (hT.denseRange_embed (n₀ + k + 2)) (f := f)
    (x₀ := hT.embed (n₀ + k + 2) v₀) (L := L ∘L hT.inclusion ^ k) fun η hη => by
      obtain ⟨r, hr, h1⟩ := h (η / C) (by positivity)
      refine ⟨min r (r / C), by positivity, fun κ v v' hκ hv hv' => ?_⟩
      have h3 {v : FrameFields e.isFrame SpinorPair}
          (hv : ‖hT.embed (n₀ + k + 2) v - hT.embed (n₀ + k + 2) v₀‖ < min r (r / C)) :
          ‖hT.embed (n₀ + 2) (v - v₀)‖ < r := by
        rw [← map_sub] at hv
        have h4 := hv.trans_le (min_le_right _ _)
        rw [lt_div_iff₀' hC] at h4
        exact (hkC _).trans_lt h4
      rw [← map_sub, ContinuousLinearMap.comp_apply, hk]
      refine (h1 κ v v' (hκ.trans_le (min_le_left _ _)) (h3 hv) (h3 hv')).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hkC _).trans_eq (mul_comm _ _)) hη.le
  refine ⟨L ∘L hT.inclusion ^ k, _, fun v => (hL v).congr_deriv ?_, fun κ α x hx => ?_, h1, h2⟩
  · rw [ContinuousLinearMap.comp_apply, hk]
  exact limUnder_comap_eq_zero (hT.denseRange_embed (n₀ + k + 2)) (ρ := fun α => rotate J α)
    (fun α => (rotate J α).continuous) hJc.rotate_neg_rotate
    (c := fun α => Complex.exp (α * Complex.I)) (fun α => Complex.exp_ne_zero _)
    (fun α v => (hS.exists_rotate hu0 hJ α v).imp fun w hw => ⟨hw.1 _, hw.2 κ⟩) α hx

end MonopoleFloer
