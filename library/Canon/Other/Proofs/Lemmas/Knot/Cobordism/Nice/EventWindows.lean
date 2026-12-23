import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericStability
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.MorsePosition

/-!
# General position near the times of a surface in Morse position

General position is an open condition on the time. Beside a critical time at which only one
non-degenerate point with nothing over it is special, all times are generic.

## Main results

* `LinkCobordism.IsGenericOver.eventually`;
* `LinkCobordism.eventually_isGenericOver_of_critical`;
* `LinkCobordism.IsMorsePosition.eventually_isGenericOver`.
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped ContDiff

namespace Canon

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {t : ℝ}

/-- General position over a closed set of the plane is an open condition on the time. -/
theorem IsGenericOver.eventually {U : Set (ℝ × ℝ)} (hU : IsClosed U) (h : T.IsGenericOver t U) :
    ∀ᶠ τ in 𝓝 t, T.IsGenericOver τ U := by
  obtain ⟨η, hη, hstab⟩ := T.exists_isGenericOver_of_small hU h
  filter_upwards [closedBall_mem_nhds t hη] with τ hτ
  refine hstab T (fun _ => 0) (differentiable_const _) (by simp) τ fun x _ => ⟨?_, fun v => ?_⟩
  · simpa [Real.dist_eq] using hτ
  · simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, abs_zero]
    positivity

/-- Beside a non-degenerate critical point at which the surface projects as an immersion, alone
over its place in an otherwise generic slice, all times are generic. -/
theorem eventually_isGenericOver_of_critical {m : SpaceTime}
    (hm : T.IsNondegenerateCriticalPoint m) (hvert : T.HasNoVerticalTangent m)
    (halone : T.IsAloneInFibre m)
    (hgen : T.IsGenericOver m.2 {shadowPoint m}ᶜ) :
    ∀ᶠ τ in 𝓝[≠] m.2, T.IsGenericOver τ univ := by
  set g : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ := shadowCLM.prod timeCLM
  have hexp : IsExpandedNear g T.carrier m :=
    T.isExpandedNear_of_tangentSpan hm.1.1 g.contDiff fun v hv h0 => by
      rw [g.fderiv] at h0
      exact hvert v hv (by simpa [g] using congrArg Prod.snd h0)
        (by simpa [g] using congrArg Prod.fst h0)
  obtain ⟨N₁, hN₁, κ, hκ⟩ := hexp
  obtain ⟨N, hNN, hNo, hmN⟩ := _root_.eventually_nhds_iff.1
    ((eventually_mem_set.2 hN₁).and ((eventually_eq_of_isNondegenerateCriticalPoint hm).and
      ((continuous_snd.tendsto m).eventually (Ioo_mem_nhds hm.2.1.1 hm.2.1.2))))
  -- the points over a small disc at nearby times are near the critical point
  have hclosed : IsClosed (g '' (T.carrier \ N)) :=
    ((T.isCompact.diff hNo).image g.continuous).isClosed
  have hnot : g m ∉ g '' (T.carrier \ N) := by
    rintro ⟨q, ⟨hq, hqN⟩, e⟩
    obtain rfl := halone q hq (by simpa [g] using congrArg Prod.snd e)
      (by simpa [g] using congrArg Prod.fst e)
    exact hqN hmN
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl _ hnot
  have hout : ∀ᶠ τ in 𝓝 m.2, T.IsGenericOver τ (ball (shadowPoint m) ρ)ᶜ := by
    refine IsGenericOver.eventually isOpen_ball.isClosed_compl (hgen.mono fun v hv e => hv ?_)
    rw [mem_singleton_iff.1 e]
    exact mem_ball_self hρ
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hout,
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds m.2 (half_pos hρ)),
    self_mem_nhdsWithin] with τ hoτ hτ hne
  have hin : ∀ p ∈ T.carrier, p.2 = τ → shadowPoint p ∈ ball (shadowPoint m) ρ → p ∈ N := by
    intro p hp hpτ hpb
    by_contra hpN
    refine hball ?_ ⟨p, ⟨hp, hpN⟩, rfl⟩
    rw [mem_ball, Prod.dist_eq]
    refine max_lt (by simpa [g] using hpb) ?_
    rw [show (g p).2 = τ by simp [g, hpτ], show (g m).2 = m.2 by simp [g]]
    exact lt_of_le_of_lt hτ (by linarith)
  have hsame : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p ∈ N → q ∈ N → p.2 = q.2 →
      shadowPoint p = shadowPoint q → p = q := fun p hp q hq hpN hqN ht hs => by
    have h := hκ p ⟨hp, (hNN p hpN).1⟩ q ⟨hq, (hNN q hqN).1⟩
    rw [show g p = g q from Prod.ext (by simpa [g] using hs) (by simpa [g] using ht), sub_self,
      norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  have hinner : T.IsGenericOver τ (ball (shadowPoint m) ρ) := by
    refine ⟨fun p ⟨hp, hpτ, hpb⟩ => ⟨fun hc => hne ?_, fun v hv hv2 hv0 => ?_⟩,
      fun p ⟨hp, hpτ, hpb⟩ q ⟨hq, hqτ, hqb⟩ hs hpq => absurd
        (hsame p hp q hq (hin p hp hpτ hpb) (hin q hq hqτ hqb) (hpτ.trans hqτ.symm) hs) hpq,
      fun p ⟨hp, hpτ, hpb⟩ q ⟨hq, hqτ, hqb⟩ _ _ hs _ => Or.inl
        (hsame p hp q hq (hin p hp hpτ hpb) (hin q hq hqτ hqb) (hpτ.trans hqτ.symm) hs)⟩
    · rw [← hpτ, (hNN p (hin p hp hpτ hpb)).2.1 hc]
      rfl
    · have hpN := hin p hp hpτ hpb
      refine T.eq_zero_of_isExpandedNear hp (hNN p hpN).2.2 g.differentiableAt
        ⟨N, hNo.mem_nhds hpN, κ, fun q hq q' hq' => hκ q ⟨hq.1, (hNN q hq.2).1⟩ q'
          ⟨hq'.1, (hNN q' hq'.2).1⟩⟩ hv ?_
      rw [g.fderiv]
      exact Prod.ext (by simpa [g] using hv0) (by simpa [g] using hv2)
  exact (hoτ.union hinner).mono fun v _ => (em (v ∈ ball (shadowPoint m) ρ)).symm

/-- Beside every time of a surface in Morse position that is critical, or generic, all times are
generic. -/
theorem IsMorsePosition.eventually_isGenericOver (h : T.IsMorsePosition)
    (ht : (∃ p, T.IsCriticalPoint p ∧ p.2 = t) ∨ T.IsGenericOver t univ) :
    ∀ᶠ τ in 𝓝[≠] t, T.IsGenericOver τ univ := by
  rcases ht with ⟨m, hm, rfl⟩ | ht
  · exact eventually_isGenericOver_of_critical (h.nondegenerate m hm) (h.noVertical m hm)
      (h.alone m hm) (h.generic_off m hm)
  · exact eventually_nhdsWithin_of_eventually_nhds (ht.eventually isClosed_univ)

end LinkCobordism

end Canon
