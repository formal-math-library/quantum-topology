/-
The smooth fibres of a Lefschetz fibration near a given fibre are plumbed from it.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.CoreEmbedding
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Plumbing

/-!
# The smooth fibres near a given fibre

The smooth fibres of a Lefschetz fibration near the fibre at `b₀` are obtained from it by an almost
conformal map away from the nodes and by annuli `u v = t` at the nodes.

## Main results

* `StableMappingClass.Moduli.IsCoreEmbedding.exists_isPlumbedBy`
* `StableMappingClass.Moduli.IsCentralFibre.eventually_isPlumbedBy`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup P]
  {E : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] {π : E → P} {b₀ : P} {X : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*} {g n : ℕ} {p : (ι × Bool) ⊕ Fin n → X}
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {Γ : ι → PlumbingChart V π b₀}

/-- A smooth fibre in which a given fibre without its nodes is embedded is completed by annuli. -/
theorem IsCoreEmbedding.exists_isPlumbedBy {r ε : ℝ} {D : StableNodalCurve g n} {j : D.carrier → E}
    {h : X → D.carrier} (hh : IsCoreEmbedding z Γ r j h) (hz : IsCoordinateSystem p z)
    (hdisj : Pairwise (Disjoint on fun k => (Γ k).source)) (hr : 0 < r) (hr1 : r ≤ 1) {b : P}
    (hb : ∀ k, b ∈ ball b₀ (Γ k).radius) (hsmall : ∀ k, ‖(Γ k).smoothing b‖ < r * (r / 4))
    (hne : ∀ k, (Γ k).smoothing b ≠ 0) (hD : D.nodes = 0) (hj : IsFibreEmbedding V π b j)
    (hdil : HasDilatationLE h (core (z ∘ Sum.inl) r) ε) (hmark : ∀ m, h (p (.inr m)) = D.mark m) :
    ∃ t ψ, Recon.IsPlumbedBy z r ε D h t ψ := by
  have := D.compactSpace
  have := nonempty_carrier D
  have hπj : ∀ y, π (j y) = b := fun y => hj.range_eq.subset (mem_range_self y)
  set t : ι → ℂ := fun k => (Γ k).smoothing b with ht
  have ht4 : ∀ k, ‖t k‖ / r < r / 4 := fun k =>
    (div_lt_iff₀ hr).2 (by linarith [hsmall k])
  let u : ι → ℂ → Bool → ℂ := fun k w β => bif β then t k / w else w
  set A : ι → Set ℂ := fun k => closedBall 0 r \ ball 0 (‖t k‖ / r) with hA
  have hmemA : ∀ k w, w ∈ A k ↔ ‖t k‖ / r ≤ ‖w‖ ∧ ‖w‖ ≤ r := fun k w => by
    rw [hA, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]
  have hA0 : ∀ k w, w ∈ A k → w ≠ 0 := fun k w hw => by
    have h1 := ((hmemA k w).1 hw).1
    exact norm_pos_iff.1 ((div_pos (norm_pos_iff.2 (hne k)) hr).trans_le h1)
  have hu : ∀ k w, w ∈ A k → ‖u k w‖ ≤ r := fun k w hw => by
    obtain ⟨h1, h2⟩ := (hmemA k w).1 hw
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun β => ?_
    cases β
    · exact h2
    · change ‖t k / w‖ ≤ r
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hA0 k w hw)), mul_comm]
      exact (div_le_iff₀ hr).1 h1
  have hpt : ∀ k w, w ∈ A k → (Γ k).point (u k w) b ∈ (Γ k).source ∧
      (Γ k).val ((Γ k).point (u k w) b) = u k w ∧ π ((Γ k).point (u k w) b) = b := fun k w hw => by
    obtain ⟨h1, h2, h3⟩ := (Γ k).point_mem (u k w) b ((hu k w hw).trans hr1)
      (hb k) (mul_div_cancel₀ _ (hA0 k w hw))
    exact ⟨h1, funext h2, h3⟩
  let ψ : ι → ℂ → D.carrier := fun k w => invFun j ((Γ k).point (u k w) b)
  have hψ : ∀ k w, w ∈ A k → j (ψ k w) = (Γ k).point (u k w) b := fun k w hw =>
    invFun_eq (hj.range_eq.symm.subset (hpt k w hw).2.2)
  have hψv : ∀ k w, w ∈ A k → j (ψ k w) ∈ (Γ k).source ∧ (Γ k).val (j (ψ k w)) = u k w :=
    fun k w hw => by
      rw [hψ k w hw]
      exact ⟨(hpt k w hw).1, (hpt k w hw).2.1⟩
  have hneck : ∀ k y, j y ∈ (Γ k).source → ‖(Γ k).val (j y)‖ < r → y ∈ ψ k '' A k := by
    intro k y hy hyr
    have hv : ∀ β, ‖(Γ k).val (j y) β‖ ≤ r := fun β => (norm_le_pi_norm _ β).trans hyr.le
    have hmul : (Γ k).val (j y) false * (Γ k).val (j y) true = t k := by
      rw [ht]
      exact ((Γ k).mul_coord _ hy).trans (congrArg _ (hπj y))
    have h0 : (Γ k).val (j y) false ≠ 0 := fun h => hne k (by
      change t k = 0
      rw [← hmul, h, zero_mul])
    have hw : (Γ k).val (j y) false ∈ A k := by
      refine (hmemA _ _).2 ⟨(div_le_iff₀ hr).2 ?_, hv false⟩
      rw [← hmul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hv true) (norm_nonneg _)
    refine ⟨_, hw, hj.injective ((Γ k).ext _ (hψv k _ hw).1 _ hy (fun β => ?_) (by rw [hπj, hπj]))⟩
    refine (congrFun (hψv k _ hw).2 β).trans ?_
    cases β
    · rfl
    · change t k / _ = _
      rw [← hmul, mul_div_cancel_left₀ _ h0]
      rfl
  refine ⟨t, ψ, hD, hne, fun k => ?_, hh.exists_nhds, hdil, fun m => ?_,
    fun k => ?_, fun k w hw w' hw' he => ?_, fun k w hw => ?_, fun k w hw => ?_, fun k => ?_,
    fun k k' hk => ?_, eq_univ_of_forall fun y => ?_⟩
  · nlinarith [hsmall k]
  · rw [← (hz.1 (.inr m)).2.2.1, (z (.inr m)).left_inv (hz.1 (.inr m)).2.1]
    exact hmark m
  · have hc := (hj.mdifferentiable.continuous.isClosedEmbedding hj.injective).isInducing
    refine hc.continuousOn_iff.2 (ContinuousOn.congr ?_ (hψ k))
    refine (Γ k).continuousOn_point.comp (f := fun w => (u k w, b)) ?_ fun w hw =>
      ⟨(hu k w hw).trans hr1, hb k, mul_div_cancel₀ _ (hA0 k w hw)⟩
    refine (continuousOn_pi.2 fun β => ?_).prodMk continuousOn_const
    cases β
    exacts [continuousOn_id, continuousOn_const.div continuousOn_id (hA0 k)]
  · have h1 := (hψv k w hw).2
    rw [he, (hψv k w' hw').2] at h1
    exact (congrFun h1 false).symm
  · have hwA : w ∈ A k := (hmemA k w).2 ⟨by linarith [ht4 k], hw.le⟩
    obtain ⟨h1, h2⟩ := hψv k w hwA
    have h3 := hh.eq_of_norm_eq k false _ h1 (by rw [h2]; exact hw) (by
      rw [h2]
      change ‖t k / w‖ ≤ _
      rw [norm_div, hw]
      exact (ht4 k).le)
    rw [h2] at h3
    exact h3.symm
  · have hwA : w ∈ A k := (hmemA k w).2 ⟨hw.ge, by linarith [ht4 k]⟩
    obtain ⟨h1, h2⟩ := hψv k w hwA
    have h3 := hh.eq_of_norm_eq k true _ h1 (by
      rw [h2]
      change ‖t k / w‖ = _
      rw [norm_div, hw, div_div_cancel₀ (norm_ne_zero_iff.2 (hne k))]) (by
      rw [h2]
      change ‖w‖ ≤ _
      exact hw.trans_le (ht4 k).le)
    rw [h2] at h3
    exact h3.symm
  · rintro _ ⟨⟨w, hw, rfl⟩, x, hx, he⟩
    obtain ⟨h1, h2⟩ := hψv k w hw
    obtain ⟨β, hβ⟩ := hh.exists_mem_rim k x hx (he ▸ h1) (by rw [he, h2]; exact hu k w hw)
    have h3 : ψ k w ∈ h '' rim (z (.inl (k, β))) r := ⟨x, hβ, he⟩
    cases β
    exacts [Or.inl h3, Or.inr h3]
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    have h1 := (hψv k' w' hw').1
    rw [he] at h1
    exact disjoint_left.1 (hdisj hk) (hψv k w hw).1 h1
  · exact (hh.cover y).imp_right fun ⟨k, h1, h2⟩ => mem_iUnion.2 ⟨k, hneck k y h1 h2⟩

variable [FiniteDimensional ℂ V] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [SigmaCompactSpace E]
  [IsManifold 𝓘(ℂ, V) ω E] [CompactSpace X] [Nonempty X] [RiemannSurface X] [Finite ι] {i : X → E}

/-- **The smooth fibres near a given fibre are plumbed from it.** -/
theorem IsCentralFibre.eventually_isPlumbedBy (H : IsCentralFibre i p z Γ)
    (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) {L : Set P} (hL : L ∈ 𝓝 b₀)
    (hπL : IsCompact (π ⁻¹' L)) {σ : Fin n → P → E} {B : Set P} (hB : IsOpen B) (hb₀ : b₀ ∈ B)
    (hσ : ∀ m, MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) (σ m) B) (hπσ : ∀ m, ∀ b ∈ B, π (σ m b) = b)
    (hσ₀ : ∀ m, σ m b₀ = i (p (.inr m))) {r ε : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 b₀, ∀ (D : StableNodalCurve g n) (j : D.carrier → E), D.nodes = 0 →
      IsFibreEmbedding V π b j → (∀ m, j (D.mark m) = σ m b) → (∀ k, (Γ k).smoothing b ≠ 0) →
      ∃ h t ψ, Recon.IsPlumbedBy z r ε D h t ψ := by
  have hsmall : ∀ᶠ b in 𝓝 b₀, ∀ k, b ∈ ball b₀ (Γ k).radius ∧
      ‖(Γ k).smoothing b‖ < r * (r / 4) := by
    refine eventually_all.2 fun k => Eventually.and (ball_mem_nhds b₀ (Γ k).radius_pos) ?_
    have h := ((Γ k).continuousOn_smoothing.continuousAt (ball_mem_nhds b₀ (Γ k).radius_pos)).norm
    refine h.eventually (gt_mem_nhds ?_)
    change ‖(Γ k).smoothing b₀‖ < _
    rw [(Γ k).smoothing_centre, norm_zero]
    positivity
  filter_upwards [hsmall,
    H.eventually_exists_isCoreEmbedding hπ hdim hL hπL hB hb₀ hσ hπσ hσ₀ hr hr4 hε]
    with b hb hcore D j hD hj hjσ hne
  have := D.compactSpace
  have := nonempty_carrier D
  obtain ⟨h, hh, hdil, hmark⟩ := hcore hj
  exact ⟨h, hh.exists_isPlumbedBy H.isCoordinateSystem H.disjoint hr (hr4.trans (by norm_num))
    (fun k => (hb k).1) (fun k => (hb k).2) hne hD hj hdil fun m => hmark m _ (hjσ m)⟩

end StableMappingClass.Moduli
