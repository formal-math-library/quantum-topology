/-
Straight ends for framed tangles: a framed tangle that is vertical near the end points of its
arcs can be reparametrised so that its arcs are straight segments run at constant speed near
their end points.
-/
import Canon.Lemmas.Tangle.Straighten
import Canon.Lemmas.Tangle.ProductIsotopy
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Straight ends by a change of parametrisation

Tangles are glued along a face of their boxes when their ends are straight in the sense of
`TangleB.HasStraightEnds`: near its end points each arc is a straight segment, run at constant
velocity, with the same speed at both end points.  A tangle that is vertical near the end
points of its arcs (`TangleB.HasVerticalEnds`) has a reparametrisation with straight ends
(`TangleB.HasVerticalEnds.exists_isReparam_hasStraightEnds`), and so has a framed tangle, whose
framing is carried along (`FramedTangleB.exists_isReparam_hasStraightEnds`); the framing
`(0, -1, 0)` near the end points is kept.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- Near the two ends of each arc of a tangle with vertical ends the horizontal position is
that of the end point. -/
theorem HasVerticalEnds.eventually_arc_eq {T : TangleB a c} (hT : T.HasVerticalEnds) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * δ →
      (T.arc i t).1 = (T.arc i e).1 ∧ (T.arc i t).2.1 = 0 := by
  rw [eventually_all]
  intro i
  obtain ⟨ε, hε, hv⟩ := hT i
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ e he t ht hte
  have hdiff : ∀ x, DifferentiableAt ℝ (T.arc i) x := fun x =>
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
  have hte' := abs_le.1 hte
  -- on an interval where the horizontal velocity vanishes the horizontal position is constant
  have key : ∀ S : Set ℝ, Convex ℝ S → S ⊆ Icc 0 ε ∪ Icc (1 - ε) 1 → e ∈ S → t ∈ S →
      (T.arc i t).1 = (T.arc i e).1 ∧ (T.arc i t).2.1 = (T.arc i e).2.1 := by
    intro S hS hsub heS htS
    have hc := fun x => hasDerivAt_coords (hdiff x).hasDerivAt
    have hx := hS.norm_image_sub_le_of_norm_deriv_le (f := fun s => (T.arc i s).1) (C := 0)
      (fun x _ => (hc x).1.differentiableAt) (fun x hx => by
        rw [(hc x).1.deriv, (hv x (hsub hx)).1, norm_zero]) heS htS
    have hy := hS.norm_image_sub_le_of_norm_deriv_le (f := fun s => (T.arc i s).2.1) (C := 0)
      (fun x _ => (hc x).2.1.differentiableAt) (fun x hx => by
        rw [(hc x).2.1.deriv, (hv x (hsub hx)).2, norm_zero]) heS htS
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hx hy
    exact ⟨hx, hy⟩
  rcases he with rfl | rfl
  · obtain ⟨hx, hy⟩ := key (Icc 0 ε) (convex_Icc 0 ε) subset_union_left ⟨le_rfl, hε.le⟩
      ⟨ht.1, by linarith [hδ.2]⟩
    exact ⟨hx, hy.trans (T.arc_zero_mem i).2.2.1⟩
  · obtain ⟨hx, hy⟩ := key (Icc (1 - ε) 1) (convex_Icc (1 - ε) 1) subset_union_right
      ⟨by linarith, le_rfl⟩ ⟨by linarith [hδ.2], ht.2⟩
    exact ⟨hx, hy.trans (T.arc_one_mem i).2.2.1⟩

/-- **Straight ends by a change of parametrisation.**  A tangle whose arcs are vertical near
their end points has a reparametrisation with straight ends, which is again vertical near the
end points of its arcs; the arcs keep their numbers, and so their end points. -/
theorem HasVerticalEnds.exists_isReparam_hasStraightEnds {T : TangleB a c}
    (hv : T.HasVerticalEnds) :
    ∃ S : TangleB a c, T.IsReparam S ∧ S.HasStraightEnds ∧ S.HasVerticalEnds ∧
      ∀ i, S.arc i 0 = T.arc i 0 ∧ S.arc i 1 = T.arc i 1 := by
  have hdiff : ∀ i x, DifferentiableAt ℝ (T.arc i) x := fun i x =>
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
  -- the arcs are not tangent to the faces at their end points
  have ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := by
    intro i
    obtain ⟨ε, hε, hc⟩ := hv i
    have key : ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1, t ∈ Icc (0 : ℝ) 1 →
        (deriv (T.arc i) t).2.2 ≠ 0 := by
      intro t ht ht01 h0
      exact T.arc_deriv_ne_zero i t ht01 (Prod.ext (hc t ht).1 (Prod.ext (hc t ht).2 h0))
    exact ⟨key 0 (Or.inl ⟨le_rfl, hε.le⟩) ⟨le_rfl, zero_le_one⟩,
      key 1 (Or.inr ⟨by linarith, le_rfl⟩) ⟨zero_le_one, le_rfl⟩⟩
  obtain ⟨τ, ⟨hF1, hτ2⟩, hτ⟩ := (((eventually_deriv_snd_snd_ne_zero T ht).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).and self_mem_nhdsWithin).exists
  have hτ : 0 < τ := hτ
  obtain ⟨ρ, ⟨hF2, hF2c⟩, hρ⟩ := (((eventually_isolated T hτ).and
    (eventually_le_dist_circle T)).and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  obtain ⟨η, ⟨⟨hF3, hητ⟩, hvert⟩, hη⟩ := ((((eventually_dist_arc_lt T hρ).and
    (Ioo_mem_nhdsGT (half_pos hτ))).and hv.eventually_arc_eq).and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have hητ' : 2 * η ≤ τ := by linarith [hητ.2]
  have h4 : 4 * η ≤ 1 := by linarith [hτ2.2]
  -- the arcs continued along the vertical lines through their end points
  obtain ⟨V, hVw, hVh, hVa, hVc⟩ := exists_pull T (u := 1) ⟨zero_le_one, le_rfl⟩ hη hητ'
    hτ2.2 hF1 hF2 hF2c hF3
  have hTV : T.IsReparam V := by
    refine isReparam_of_eqOn hVw.symm hVh.symm (fun i t ht01 => ?_) hVc
    rw [hVa]
    rcases le_total t (1 / 2) with h | h
    · rw [Curve.pull_of_le hη h4 h]
      rcases le_total t (2 * η) with h' | h'
      · obtain ⟨e1, e2⟩ := hvert i 0 (Or.inl rfl) t ht01
          (by rw [sub_zero, abs_of_nonneg ht01.1]; exact h')
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp [e1]
        · simp [e2]
      · rw [Curve.endBump_of_ge hη h']
        ext <;> simp
    · rw [Curve.pull_of_ge hη h4 h]
      rcases le_total (1 - t) (2 * η) with h' | h'
      · obtain ⟨e1, e2⟩ := hvert i 1 (Or.inr rfl) t ht01
          (by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht01.2])]; exact h')
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp [e1]
        · simp [e2]
      · rw [Curve.endBump_of_ge hη h']
        ext <;> simp
  have hz : ∀ i, ContDiff ℝ ∞ fun t => (T.arc i t).2.2 := fun i =>
    contDiff_snd.comp (contDiff_snd.comp (T.arc_contDiff i))
  obtain ⟨S, hVS, hS, hends, hvert'⟩ := TangleB.exists_isReparam_hasStraightEnds V hη
    (by linarith [hτ2.2]) (x₀ := fun i => (T.arc i 0).1) (x₁ := fun i => (T.arc i 1).1) hz
    (fun i e he t h => by
      rw [← Curve.deriv_snd_snd (hdiff i t)]
      exact hF1 i e he t (by linarith))
    (fun i t h => by
      rw [hVa, Curve.pull_of_le hη h4 (by linarith), Curve.endBump_of_le hη h]
      ext <;> simp)
    (fun i t h => by
      rw [hVa, Curve.pull_of_ge hη h4 (by linarith), Curve.endBump_of_le hη (by linarith)]
      ext <;> simp)
  refine ⟨S, hTV.trans hVS, hS, hS.hasVerticalEnds hvert', fun i => ?_⟩
  have h0 : V.arc i 0 = T.arc i 0 := by
    rw [hVa, Curve.pull_zero hη h4 (T.arc_zero_mem i).2.2.1]
  have h1 : V.arc i 1 = T.arc i 1 := by
    rw [hVa, Curve.pull_one hη h4 (T.arc_one_mem i).2.2.1]
  exact ⟨(hends i).1.trans h0, (hends i).2.trans h1⟩

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- **Straight ends for framed tangles.**  A framed tangle in normal form near the faces, that
is, vertical near the end points of its arcs and with the framing `(0, -1, 0)` there, has a
reparametrisation with straight ends that is again in normal form near the faces; the arcs keep
their numbers, and so their end points. -/
theorem exists_isReparam_hasStraightEnds (T : FramedTangleB a c)
    (hv : T.toTangleB.HasVerticalEnds) (hb : T.HasBlackboardEnds) :
    ∃ T' : FramedTangleB a c, T.IsReparam T' ∧ T'.toTangleB.HasStraightEnds ∧
      T'.toTangleB.HasVerticalEnds ∧ T'.HasBlackboardEnds ∧
      ∀ i, T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1 := by
  obtain ⟨S, hTS, hS, hSv, hends⟩ := hv.exists_isReparam_hasStraightEnds
  obtain ⟨T', rfl, hTT'⟩ := T.exists_isReparam_toTangle_eq hTS
  obtain ⟨ρ, hρ, hc⟩ := hb.exists_pos_forall_mem_framing
  refine ⟨T', hTT', hS, hSv, hasBlackboardEnds_of_forall_mem_framing hρ fun q hq hz => ?_,
    hends⟩
  rw [← hTT'.framing_eq] at hq
  rw [← hTT'.toTangleB.height_eq] at hz
  exact hc q hq hz

end FramedTangleB
