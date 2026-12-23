/-
Turned rectangles along an isotopy of relative framed links.
-/
import Canon.Lemmas.Supplements.TurnedArcs.EndAngles
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.FamilyTrans

/-!
# Turned rectangles along an isotopy

The class of the rectangles of a relative framed link, turned by a given number of half turns, does
not change along an isotopy of the link.

## Main results

* `Supplements.TurnedArcs.IsTurned.of_family`: the class of the turned rectangles along a family.
-/

open scoped Manifold ContDiff Topology
open Set Skein Filter

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k n m : ℕ}
  {ξ ζ : Fin k → ℝ → W} {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
  {R : Type*} [CommRing R] {A : Rˣ} {x : Directed.RelSkeinModule o N ξ R A}

/-- The ends of the rectangles do not change along a family of relative framed links. -/
theorem ends_eq_of_isRelFamily (hζ : IsFramedPoints I N ζ) (h : IsRelFamily I N ζ b a) {u u' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : a u' j (0, t) = a u j (0, t) ∧ a u' j (1, t) = a u j (1, t) := by
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨i, hi⟩ := (h.2.2 u hu).exists_endGerm_zero_eq j false
  obtain ⟨i', hi'⟩ := (h.2.2 u hu).exists_endGerm_zero_eq j true
  have h0 := h.endGerm_zero_eq hζ hu hu' hi (-t) ht'
  have h1 := h.endGerm_zero_eq hζ hu hu' hi' t ht
  rw [← hi (-t) ht', endGerm_false, endGerm_false, neg_neg] at h0
  rw [← hi' t ht, endGerm_true, endGerm_true, sub_zero] at h1
  exact ⟨h0, h1⟩

/-- **The class of the turned rectangles along an isotopy.** -/
theorem IsTurned.of_family (hE : Module.finrank ℝ E = 3) (hζ : IsFramedPoints I N ζ)
    (h : IsRelFamily I N ζ b a) {z : ℤ} (hx : IsTurned o N ξ R A (b 0) (a 0) z x) :
    IsTurned o N ξ R A (b 1) (a 1) z x := by
  obtain ⟨D₀, θ, η, ht₀, hz, hx⟩ := hx
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- other pushes turn the rectangles at other times
  have hturn : ∀ v ∈ Icc (0 : ℝ) 1, ∀ P : Fin m → ℝ × ℝ × W → W, (∀ j, IsPush I (P j)) →
      (∀ j, ∀ s ∈ Icc η (1 - η), IsPositiveAt o (P j) (a v j) s) →
      IsTurn o ξ (a v) P θ η := by
    intro v hv P hP hpos
    refine ⟨ht₀.pos, ht₀.lt, hP, ht₀.contDiff, ht₀.left, ht₀.right, ht₀.sin_left, ht₀.sin_right,
      fun j s _ hs => hpos j s (ht₀.mem_of_sin hs), fun j => ?_, fun i => ?_⟩
    · obtain ⟨i, i', hii⟩ := ht₀.ends j
      refine ⟨i, i', fun t ht => ?_⟩
      rw [(ends_eq_of_isRelFamily hζ h h0 hv j (mul_cos_mem ht _)).1,
        (ends_eq_of_isRelFamily hζ h h0 hv j (mul_cos_mem ht _)).2]
      exact hii t ht
    · obtain ⟨j, hj⟩ := ht₀.surjective i
      refine ⟨j, ?_⟩
      have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rwa [(ends_eq_of_isRelFamily hζ h h0 hv j hz).1, (ends_eq_of_isRelFamily hζ h h0 hv j hz).2]
  -- the statement at the time `u`
  let Q : ℝ → Prop := fun u => ∃ P : Fin m → ℝ × ℝ × W → W, IsTurn o ξ (a u) P θ η ∧
    IsGermClass o N ξ R A (b u) (fun j => turnRect (P j) (θ j) (a u j)) x
  have hQ : Q 0 → Q 1 := by
    refine isPreconnected_Icc.induction₂' (fun u u' => Q u → Q u') (fun u₀ hu₀ => ?_)
      (fun _ _ _ _ _ _ h h' hq => h' (h hq)) h0 h1
    obtain ⟨P, hP⟩ := exists_isPush_forall o hE (h.2.2 u₀ hu₀) ht₀.pos
    have hev : ∀ᶠ u in 𝓝 u₀, ∀ j, ∀ s ∈ Icc η (1 - η), IsPositiveAt o (P j) (a u j) s :=
      eventually_all.2 fun j => (hP j).1.eventually_isPositiveAt (a := fun u => a u j) (h.2.1 j)
        ht₀.pos (hP j).2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    -- near the time `u₀` the same pushes turn the rectangles
    have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, u ∈ Metric.ball u₀ ε →
        u' ∈ Metric.ball u₀ ε → Q u → Q u' := by
      rintro u hu u' hu' hub hub' ⟨P', ht', hx'⟩
      have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * u + r * u' ∈ Icc (0 : ℝ) 1 ∩ Metric.ball u₀ ε :=
        fun r hr => ((convex_Icc (0 : ℝ) 1).inter (convex_ball u₀ ε)) ⟨hu, hub⟩ ⟨hu', hub'⟩
          (sub_nonneg.2 hr.2) hr.1 (by ring)
      have htP : ∀ v ∈ Icc (0 : ℝ) 1 ∩ Metric.ball u₀ ε, IsTurn o ξ (a v) P θ η := fun v hv =>
        hturn v hv.1 P (fun j => (hP j).1) (hball v hv.2)
      refine ⟨P, htP u' ⟨hu', hub'⟩, ?_⟩
      have h2 := IsGermClass.turn_congr_push (h.2.2 u hu) ht' (htP u ⟨hu, hub⟩) hx'
      have h3 := h.comp (τ := fun r => (1 - r) * u + r * u') (by fun_prop) fun r hr => (hseg r hr).1
      have h4 := IsGermClass.turn_of_family (o := o) (ξ := ξ) (η := η) (A := A) (D := fun _ => P)
        (θ := fun _ => θ) (x := x) h3 (fun j => (hP j).1.contMDiff.comp contMDiff_snd)
        (fun j => (ht₀.contDiff j).comp contDiff_snd) fun r hr => htP _ (hseg r hr)
      simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h4
      exact h4 h2
    have hu₀b : u₀ ∈ Metric.ball u₀ ε := Metric.mem_ball_self hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds u₀ hε), self_mem_nhdsWithin]
      with u hu hu'
    exact ⟨key u₀ hu₀ u hu' hu₀b hu, key u hu' u₀ hu₀ hu hu₀b⟩
  obtain ⟨P, hP, hx1⟩ := hQ ⟨D₀, ht₀, hx⟩
  exact ⟨P, θ, η, hP, hz, hx1⟩

end Supplements.TurnedArcs
