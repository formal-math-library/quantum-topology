import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Locally injective maps of open sets of a vector space

By invariance of domain a continuous locally injective map between spaces that embed openly in one
finite-dimensional real vector space is a local homeomorphism. On the line such a map is injective
on every interval.
-/

noncomputable section

open Set Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous real function that is locally injective on an interval is injective there. -/
theorem injOn_of_locallyInjOn_real {f : ℝ → ℝ} {s : Set ℝ} [s.OrdConnected] (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, InjOn f (s ∩ U)) : InjOn f s := by
  suffices H : ∀ a ∈ s, ∀ b ∈ s, a < b → f a ≠ f b from fun a ha b hb he =>
    le_antisymm (not_lt.1 fun hlt => H b hb a ha hlt he.symm)
      (not_lt.1 fun hlt => H a ha b hb hlt he)
  intro a ha b hb hab he
  have hsub : Icc a b ⊆ s := Set.OrdConnected.out ‹_› ha hb
  obtain ⟨c, hc, hext⟩ := exists_isLocalExtr_Ioo hab (hf.mono hsub) he
  obtain ⟨U, hU, hinj⟩ := h c (hsub (Ioo_subset_Icc_self hc))
  have hev : ∀ᶠ x in 𝓝 c, (x ∈ U ∧ x ∈ Icc a b) ∧ (f c ≤ f x ∨ f x ≤ f c) := by
    filter_upwards [hU, Icc_mem_nhds hc.1 hc.2] with x h1 h2
    exact ⟨⟨h1, h2⟩, le_total _ _⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hnear : ∃ d > 0, d < η ∧ ((∀ x, |x - c| ≤ d → f c ≤ f x) ∨ ∀ x,
      |x - c| ≤ d → f x ≤ f c) := by
    rcases hext with hmin | hmax
    · obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hmin
      exact ⟨min δ η / 2, by positivity, by linarith [min_le_right δ η],
        Or.inl fun x hx => hδf (by rw [Real.dist_eq]; linarith [min_le_left δ η])⟩
    · obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hmax
      exact ⟨min δ η / 2, by positivity, by linarith [min_le_right δ η],
        Or.inr fun x hx => hδf (by rw [Real.dist_eq]; linarith [min_le_left δ η])⟩
  obtain ⟨d, hd, hdη, hd'⟩ := hnear
  have hI : Icc (c - d) (c + d) ⊆ Icc a b ∩ U := fun x hx => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hball (y := x) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ⟨h2, h1⟩
  have hm : |c - d - c| ≤ d ∧ |c + d - c| ≤ d := by simp [abs_of_pos hd]
  have hl : c - d ∈ Icc (c - d) (c + d) := ⟨le_rfl, by linarith⟩
  have hc' : c ∈ Icc (c - d) (c + d) := ⟨by linarith, by linarith⟩
  have hr : c + d ∈ Icc (c - d) (c + d) := ⟨by linarith, le_rfl⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith)
    (hf.mono fun x hx => hsub (hI hx).1)
    (hinj.mono fun x hx => show x ∈ s ∩ U from ⟨hsub (hI hx).1, (hI hx).2⟩) with hs | hs
  · rcases hd' with g | g
    · exact (g _ hm.1).not_gt (hs hl hc' (by linarith))
    · exact (g _ hm.2).not_gt (hs hc' hr (by linarith))
  · rcases hd' with g | g
    · exact (g _ hm.2).not_gt (hs hc' hr (by linarith))
    · exact (g _ hm.1).not_gt (hs hl hc' (by linarith))

end Port

end
