import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected
import Canon.Other.Proofs.QuantumInvariant.StringNet.BoundarySpace

/-!
# Families of discs from disjoint closed discs

Embedded discs of radius two whose closed discs of radius one are disjoint, each positive at its
centre, agree on the discs of radius one with a family of disjoint discs: the outer rings are
squeezed into thin collars.

## Main results

* `Canon.StringNet.DiscFamily.exists_eqOn_of_disjoint`: the family.
-/

open Set Metric Function Filter Topology

noncomputable section

namespace Canon.StringNet

universe s t

variable {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {δ : Type t}

/-- The squeeze of the plane that fixes the unit disc and multiplies the excess of the distance
from the origin over one by `ε`. -/
private def ringSqueeze (ε : ℝ) (w : ℂ) : ℂ := ((1 - ε) / max 1 ‖w‖ + ε) • w

private theorem ringSqueeze_of_norm_le {ε : ℝ} {w : ℂ} (h : ‖w‖ ≤ 1) : ringSqueeze ε w = w := by
  simp [ringSqueeze, max_eq_left h]

private theorem continuous_ringSqueeze : Continuous (uncurry ringSqueeze) := by
  unfold ringSqueeze Function.uncurry
  refine ((Continuous.div (by fun_prop) (by fun_prop) fun p => ?_).add continuous_fst).smul
    continuous_snd
  exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

private theorem norm_ringSqueeze {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (w : ℂ) :
    ‖ringSqueeze ε w‖ = if ‖w‖ ≤ 1 then ‖w‖ else 1 - ε + ε * ‖w‖ := by
  split_ifs with h
  · rw [ringSqueeze_of_norm_le h]
  · rw [ringSqueeze, max_eq_right (not_le.1 h).le, norm_smul, Real.norm_of_nonneg
      (add_nonneg (div_nonneg (sub_nonneg.2 h1) (norm_nonneg w)) h0), add_mul,
      div_mul_cancel₀ _ (by linarith [not_le.1 h])]

private theorem injective_ringSqueeze {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Injective (ringSqueeze ε) := fun z w e => by
  have hn := congrArg (fun u : ℂ => ‖u‖) e
  simp only [norm_ringSqueeze h0.le h1] at hn
  have hzw : ‖z‖ = ‖w‖ := by
    split_ifs at hn with hz hw hw
    · exact hn
    · nlinarith [not_le.1 hw]
    · nlinarith [not_le.1 hz]
    · exact mul_left_cancel₀ h0.ne' (by linarith)
  rw [ringSqueeze, ringSqueeze, hzw] at e
  exact smul_right_injective ℂ
    (add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 h1) (le_max_of_le_left zero_le_one))
      h0).ne' e

variable [T2Space S] [Finite δ]

/-- Discs of radius two, positive at their centres, whose closed discs of radius one are disjoint
agree on these with a family of disjoint discs. -/
theorem DiscFamily.exists_eqOn_of_disjoint (hS : manifoldInterior 2 S = univ) {d : δ → ℂ → S}
    (hc : ∀ a, ContinuousOn (d a) (closedBall 0 2)) (hi : ∀ a, InjOn (d a) (closedBall 0 2))
    (hp : ∀ a, o.IsPositiveAt (d a) 0)
    (hd : Pairwise fun a b => Disjoint (d a '' closedBall 0 1) (d b '' closedBall 0 1)) :
    ∃ D : DiscFamily o δ, ∀ a, EqOn (D.disc a) (d a) (closedBall 0 1) := by
  classical
  have := Fintype.ofFinite δ
  have hm : ∀ ε ∈ Icc (0 : ℝ) 1, MapsTo (ringSqueeze ε) (closedBall 0 2) (closedBall 0 2) := by
    intro ε hε w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_ringSqueeze hε.1 hε.2]
    split_ifs <;> nlinarith [hε.1, hε.2]
  set X : δ → δ → Set ℝ := fun a b => Prod.fst ''
    {x ∈ Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2) |
      d a (ringSqueeze x.1 x.2.1) = d b (ringSqueeze x.1 x.2.2)}
  have hX : ∀ a b, a ≠ b → (X a b)ᶜ ∈ 𝓝 (0 : ℝ) := fun a b hab => by
    refine IsOpen.mem_nhds (IsClosed.isOpen_compl (self := IsCompact.isClosed ?_)) ?_
    · have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 2)) :=
        isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      refine (hK.of_isClosed_subset ?_ fun x hx => hx.1).image continuous_fst
      exact ContinuousOn.preimage_isClosed_of_isClosed (f := fun x : ℝ × ℂ × ℂ =>
          (d a (ringSqueeze x.1 x.2.1), d b (ringSqueeze x.1 x.2.2)))
        (((hc a).comp (continuous_ringSqueeze.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
            fun x hx => hm _ hx.1 hx.2.1).prodMk
          ((hc b).comp (continuous_ringSqueeze.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn
            fun x hx => hm _ hx.1 hx.2.2))
        hK.isClosed isClosed_diagonal
    · rintro ⟨⟨ε, z, w⟩, ⟨-, e⟩, rfl : ε = 0⟩
      have hmem : ∀ u : ℂ, ringSqueeze 0 u ∈ closedBall (0 : ℂ) 1 := fun u => by
        rw [mem_closedBall_zero_iff, norm_ringSqueeze le_rfl zero_le_one]
        split_ifs with h <;> linarith
      exact disjoint_left.1 (hd hab) (mem_image_of_mem _ (hmem z)) (e ▸ mem_image_of_mem _ (hmem w))
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a b, a ≠ b → ε ∉ X a b :=
    eventually_all.2 fun a => eventually_all.2 fun b => by
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ h => absurd hab h
      · exact Eventually.mono (hX a b hab) fun ε hε _ => hε
  obtain ⟨ε, ⟨hε, hε'⟩, hεX⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT zero_lt_one)).and
    (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hsc : Continuous (ringSqueeze ε) := continuous_ringSqueeze.uncurry_left ε
  have hci := fun a => (hc a).comp hsc.continuousOn (hm ε ⟨hε.le, hε'⟩)
  have hii := fun a => (hi a).comp (injective_ringSqueeze hε hε').injOn (hm ε ⟨hε.le, hε'⟩)
  refine ⟨⟨fun a => d a ∘ ringSqueeze ε, hci, ?_, fun a w hw => ?_⟩, fun a w hw => ?_⟩
  · rintro ⟨a, z⟩ ⟨-, hz⟩ ⟨b, w⟩ ⟨-, hw⟩ e
    by_cases hab : a = b
    · subst hab
      exact congrArg _ (hii a hz hw e)
    · exact absurd ⟨(ε, z, w), ⟨⟨⟨hε.le, hε'⟩, hz, hw⟩, e⟩, rfl⟩ (hεX a b hab)
  · refine SurfaceOrientation.IsPositiveAt.of_isPreconnected isOpen_ball
      (convex_ball (0 : ℂ) 2).isPreconnected ((hci a).mono ball_subset_closedBall)
      ((hii a).mono ball_subset_closedBall) (fun z _ => hS ▸ mem_univ _) (mem_ball_self two_pos)
      hw ((hp a).congr (eventually_of_mem (closedBall_mem_nhds 0 one_pos) fun z hz => ?_))
    simp [ringSqueeze_of_norm_le (mem_closedBall_zero_iff.1 hz)]
  · simp [ringSqueeze_of_norm_le (mem_closedBall_zero_iff.1 hw)]

end Canon.StringNet
