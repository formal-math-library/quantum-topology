/-
The first hitting of a half-disc by an arc of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.HalfDiscChart
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Tail
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Thicken

/-!
# First hitting

The half-plane is exhausted by the compact parts that parabolas cut off from it. An arc that ends in
such a part hits one of them, a last time before it meets smaller ones, transversally.

## Main results

* `StatementNotions.OpenModuli.exists_first_hit`
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The size of the part of the half-plane cut off by a parabola, the one through a point. -/
def depth (y : EuclideanHalfSpace 2) : ℝ := y.1 0 + y.1 1 ^ 2

theorem continuous_depth : Continuous depth := by
  unfold depth
  have h0 : Continuous fun y : EuclideanHalfSpace 2 => y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have h1 : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  exact h0.add (h1.pow 2)

theorem norm_le_one_of_depth_le {y : EuclideanHalfSpace 2} (h : depth y ≤ 1) : ‖y.1‖ ≤ 1 := by
  have h0 := y.2
  unfold depth at h
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_nonneg (y.1 1)]

theorem isCompact_depth_le : IsCompact {y | depth y ≤ 1} :=
  (isClosedEmbedding_val_halfSpace.isCompact_preimage
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).of_isClosed_subset
    (isClosed_le continuous_depth continuous_const)
    fun _ hy => mem_closedBall_zero_iff.2 (norm_le_one_of_depth_le hy)

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- An arc that ends in a half-disc hits one of its parts cut off by parabolas for the first time,
and comes from outside with positive speed. -/
theorem exists_first_hit {γ : ℝ → S} {T : EuclideanHalfSpace 2 → S} (hγ : ContinuousOn γ (Icc 0 1))
    (hT : ContinuousOn T {y | depth y ≤ 1}) {y₁ : EuclideanHalfSpace 2} (h1 : γ 1 = T y₁)
    (hy₁ : depth y₁ = 1 / 2) :
    ∃ u₀ ∈ Icc (0 : ℝ) 1, ∃ y₀, γ u₀ = T y₀ ∧ depth y₀ < 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ y, depth y ≤ 1 → γ u = T y →
        depth y₀ + u₀ / 4 ≤ depth y + u / 4 := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ {y | depth y ≤ 1}) := isCompact_Icc.prod isCompact_depth_le
  have hc : ContinuousOn (fun x : ℝ × EuclideanHalfSpace 2 => (γ x.1, T x.2))
      (Icc 0 1 ×ˢ {y | depth y ≤ 1}) :=
    (hγ.comp continuousOn_fst fun _ hx => hx.1).prodMk
      (hT.comp continuousOn_snd fun _ hx => hx.2)
  have hE := hK.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod (isClosed_le continuous_depth
      continuous_const)) isClosed_diagonal) inter_subset_left
  have h2 : ((1 : ℝ), y₁) ∈ Icc (0 : ℝ) 1 ×ˢ {y | depth y ≤ 1} ∩
      (fun x : ℝ × EuclideanHalfSpace 2 => (γ x.1, T x.2)) ⁻¹' diagonal S :=
    ⟨⟨⟨zero_le_one, le_rfl⟩, by rw [mem_ofPred_eq, hy₁]; norm_num⟩, h1⟩
  obtain ⟨⟨u₀, y₀⟩, ⟨⟨hu₀, hy₀⟩, h⟩, hmin⟩ := hE.exists_isMinOn ⟨_, h2⟩
    (f := fun x => depth x.2 + x.1 / 4)
    ((continuous_depth.comp continuous_snd).add (continuous_fst.div_const 4)).continuousOn
  have h3 : depth y₀ + u₀ / 4 ≤ depth y₁ + 1 / 4 := hmin h2
  exact ⟨u₀, hu₀, y₀, h, by linarith [hu₀.1], fun u hu y hy huy =>
    isMinOn_iff.1 hmin (u, y) ⟨⟨hu, hy⟩, huy⟩⟩

omit [T2Space S] in
/-- An arc is read in the coordinates of a chart. -/
theorem exists_coordinates [ChartedSpace (EuclideanHalfSpace 2) S] {F : ℝ × ℝ → S}
    {T : EuclideanHalfSpace 2 → S} {u₀ : ℝ} {y₀ : EuclideanHalfSpace 2}
    (hF : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F (u₀, 0))
    (hT : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ T y₀) (h : F (u₀, 0) = T y₀) :
    ∃ z : ℝ → EuclideanHalfSpace 2, z u₀ = y₀ ∧ ∀ᶠ u in 𝓝 u₀, T (z u) = F (u, 0) ∧
      ContDiffAt ℝ ∞ (fun u => ((z u).1 0, (z u).1 1)) u := by
  have hc : Tendsto (fun u : ℝ => (u, (0 : ℝ))) (𝓝 u₀) (𝓝 (u₀, 0)) :=
    (Continuous.prodMk_left 0).tendsto u₀
  refine ⟨fun u => hT.localInverse (F (u, 0)), (congrArg hT.localInverse h).trans
    (hT.localInverse_left_inv hT.localInverse_mem_target), ?_⟩
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (hT.localInverse ∘ F) (u₀, 0) :=
    IsLocalDiffeomorphAt.comp (hf := hF) (hg := h ▸ hT.localInverse_isLocalDiffeomorphAt)
  have h2 : ∀ᶠ p in 𝓝 (u₀, (0 : ℝ)), T (hT.localInverse (F p)) = F p :=
    hF.contMDiffAt.continuousAt.eventually (h ▸ hT.localInverse_eventuallyEq_right)
  filter_upwards [hc.eventually h2, hc.eventually (eventually_isLocalDiffeomorphAt h1)] with u h3 h4
  refine ⟨h3, ?_⟩
  have h5 : ContDiff ℝ ∞ fun u : ℝ => (u, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  exact ((contMDiff_coordinates.contMDiffAt.comp _ h4.contMDiffAt).comp u
    h5.contMDiff.contMDiffAt).contDiffAt

/-- A function that before `u₀` lies above the line of slope `-1 / 4` goes down at `u₀`. -/
theorem deriv_neg_of_le {k : ℝ → ℝ} {u₀ : ℝ} (hk : DifferentiableAt ℝ k u₀)
    (h : ∀ᶠ u in 𝓝[<] u₀, k u₀ + u₀ / 4 ≤ k u + u / 4) : deriv k u₀ < 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Iio.2 le_rfl)).1
    (hk.hasDerivAt.hasDerivWithinAt (s := Iio u₀))
  have h2 : deriv k u₀ ≤ -1 / 4 := by
    refine le_of_tendsto h1 ?_
    filter_upwards [h, self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field, div_le_iff_of_neg (sub_neg.2 hu')]
    linarith
  linarith

end StatementNotions.OpenModuli
