/-
Functions of the time that follow curves near all sequences of times.
-/
import Mathlib

/-!
# Functions that follow curves

Let curves lead from a point `x 0` to a point `x 1` of a metric space. We look at functions which
are near `x 0` at early times and near `x 1` at late times. If their limits near all sequences of
times are near `x 0`, or near `x 1`, or follow one of the curves, then some of the functions follow
one of the curves at all times.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_dist_lt`: this statement.
-/

open Filter Set
open scoped Topology

namespace FurtherProofs.MonopoleKnot

/-- **Functions that follow curves near all sequences of times** do so as a whole. -/
theorem exists_forall_dist_lt {X Q : Type*} [PseudoMetricSpace X] {x : Fin 2 → X} {c : Q → ℝ → X}
    (hc : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1))) {ε : ℝ}
    (hε : 0 < ε) (hx : 5 * ε ≤ dist (x 0) (x 1)) {f : ℕ → ℝ → X}
    (hf : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ s : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ → X,
      (∀ t, Tendsto (fun p : ℕ × ℝ => f (ψ (φ p.1)) (s (φ p.1) + p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (F t))) ∧
      ((∃ i, ∀ t, dist (x i) (F t) < ε) ∨ ∃ q σ, ∀ t, dist (c q t) (F (σ + t)) < ε))
    (h0 : ∀ n, ∀ᶠ t in atBot, dist (x 0) (f n t) < 2 * ε)
    (h1 : ∀ n, ∀ᶠ t in atTop, dist (x 1) (f n t) < 2 * ε) :
    ∃ n q σ, ∀ t, dist (c q t) (f n (σ + t)) < 4 * ε := by
  have hfirst {A : Set ℝ} (hA : A.Nonempty) (hb : BddBelow A) : ∃ s ∈ A, ∀ t ∈ A, s - 1 < t := by
    obtain ⟨s, hs, h⟩ := exists_lt_of_csInf_lt hA (lt_add_one (sInf A))
    exact ⟨s, hs, fun t ht => by linarith [csInf_le hb ht]⟩
  -- the first times at which the functions are not near `x 0`
  choose s hs hs' using fun n => hfirst (A := {t | 2 * ε ≤ dist (x 0) (f n t)}) (by
    obtain ⟨t, ht⟩ := (h1 n).exists
    exact ⟨t, by
      rw [mem_ofPred_eq]
      linarith [dist_triangle_right (x 0) (x 1) (f n t)]⟩) (by
    obtain ⟨r, hr⟩ := eventually_atBot.1 (h0 n)
    exact ⟨r, fun t ht => le_of_not_ge fun h => (hr t h).not_ge ht⟩)
  obtain ⟨φ, hφ, F, hF, h⟩ := hf id strictMono_id s
  have hF' (t : ℝ) : Tendsto (fun n => f (φ n) (s (φ n) + t)) atTop (𝓝 (F t)) :=
    (hF t).comp (tendsto_id.prodMk tendsto_const_nhds)
  have h2 : 2 * ε ≤ dist (x 0) (F 0) :=
    ge_of_tendsto' (tendsto_const_nhds.dist (hF' 0)) fun n => by simpa using hs (φ n)
  have h3 (t : ℝ) (ht : t ≤ -1) : dist (x 0) (F t) ≤ 2 * ε :=
    le_of_tendsto' (tendsto_const_nhds.dist (hF' t)) fun n => le_of_not_ge fun h => by
      linarith [hs' (φ n) _ h]
  obtain ⟨q, σ, h⟩ : ∃ q σ, ∀ t, dist (c q t) (F (σ + t)) < ε := by
    refine h.resolve_left ?_
    rintro ⟨i, h⟩
    fin_cases i
    · exact absurd (h 0) (by simp only [Fin.zero_eta]; linarith)
    · have := h (-1)
      simp only [Fin.mk_one] at this
      linarith [dist_triangle_right (x 0) (x 1) (F (-1)), h3 (-1) le_rfl]
  by_contra! hcon
  choose τ hτ using fun n => hcon (φ n) q (s (φ n) + σ)
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun δ hδ => ?_
    have h4 := (hF t).eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))
    rw [prod_comm, eventually_map] at h4
    filter_upwards [h4.curry] with t' ht'
    exact (le_of_tendsto ((hF' t').dist tendsto_const_nhds) ht').trans_lt (half_lt_self hδ)
  obtain ⟨a, ρ, hρ, ha⟩ := CompactSpace.tendsto_subseq fun n => (τ n : EReal)
  induction a with
  | bot =>
    have ha := EReal.tendsto_coe_nhds_bot_iff.1 ha
    obtain ⟨n, hn, h4⟩ : ∃ n, τ (ρ n) ≤ -σ - 1 ∧ dist (c q (τ (ρ n))) (x 0) < ε :=
      ((ha.eventually_le_atBot _).and (((hc q).1.comp ha).eventually
        (Metric.ball_mem_nhds _ hε))).exists
    have h5 : dist (x 0) (f (φ (ρ n)) (s (φ (ρ n)) + σ + τ (ρ n))) < 2 * ε :=
      lt_of_not_ge fun h => by linarith [hs' (φ (ρ n)) _ h]
    linarith [hτ (ρ n), dist_triangle (c q (τ (ρ n))) (x 0)
      (f (φ (ρ n)) (s (φ (ρ n)) + σ + τ (ρ n)))]
  | coe t =>
    have ha := EReal.tendsto_coe.1 ha
    have h4 : Tendsto (fun n => f (φ (ρ n)) (s (φ (ρ n)) + (σ + τ (ρ n)))) atTop (𝓝 (F (σ + t))) :=
      (hF (σ + t)).comp (hρ.tendsto_atTop.prodMk (ha.const_add σ))
    have h5 : Tendsto (fun n => F (σ + τ (ρ n))) atTop (𝓝 (F (σ + t))) :=
      (hFc.tendsto _).comp (ha.const_add σ)
    have h6 := h5.dist h4
    rw [dist_self] at h6
    obtain ⟨n, hn⟩ := (h6.eventually_lt_const hε).exists
    have h7 := hτ (ρ n)
    rw [add_assoc] at h7
    linarith [h (τ (ρ n)), dist_triangle (c q (τ (ρ n))) (F (σ + τ (ρ n)))
      (f (φ (ρ n)) (s (φ (ρ n)) + (σ + τ (ρ n))))]
  | top =>
    have ha := EReal.tendsto_coe_nhds_top_iff.1 ha
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hc q).2.eventually (Metric.ball_mem_nhds _ hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually_ge_atTop T)
    have hθ : StrictMono fun n => φ (ρ (n + N)) := hφ.comp (hρ.comp (strictMono_id.add_const N))
    -- the first times after this at which they are not near `x 1`
    choose r hr hr' using fun n => hfirst (A := {t | T ≤ t ∧
      3 * ε ≤ dist (x 1) (f (φ (ρ (n + N))) (s (φ (ρ (n + N))) + σ + t))})
      ⟨τ (ρ (n + N)), hN _ (by simp), by
        have h4 : dist (c q (τ (ρ (n + N)))) (x 1) < ε := hT _ (hN (n + N) (by simp))
        linarith [hτ (ρ (n + N)), dist_triangle (c q (τ (ρ (n + N)))) (x 1)
            (f (φ (ρ (n + N))) (s (φ (ρ (n + N))) + σ + τ (ρ (n + N))))]⟩ ⟨T, fun t ht => ht.1⟩
    obtain ⟨b, χ, hχ, hb⟩ := CompactSpace.tendsto_subseq fun n => (r n : EReal)
    induction b with
    | bot =>
      obtain ⟨n, hn⟩ := ((EReal.tendsto_coe_nhds_bot_iff.1 hb).eventually_lt_atBot T).exists
      exact hn.not_ge (hr (χ n)).1
    | coe t =>
      have hb := EReal.tendsto_coe.1 hb
      have h4 := (hF (σ + t)).comp ((hρ.comp
        ((strictMono_id.add_const N).comp hχ)).tendsto_atTop.prodMk (hb.const_add σ))
      have h5 := ge_of_tendsto' (tendsto_const_nhds.dist h4) fun n => by
        simpa [add_assoc] using (hr (χ n)).2
      have h6 : dist (c q t) (x 1) < ε := hT _ (ge_of_tendsto' hb fun n => (hr (χ n)).1)
      linarith [h t, dist_triangle_left (x 1) (F (σ + t)) (c q t)]
    | top =>
      have hb := EReal.tendsto_coe_nhds_top_iff.1 hb
      obtain ⟨η, hη, G, hG, h⟩ := hf _ (hθ.comp hχ) fun n =>
        s (φ (ρ (χ n + N))) + σ + r (χ n)
      have hG' (t : ℝ) := (hG t).comp (tendsto_id.prodMk tendsto_const_nhds)
      have h4 : 3 * ε ≤ dist (x 1) (G 0) :=
        ge_of_tendsto' (tendsto_const_nhds.dist (hG' 0)) fun n => by simpa using (hr (χ (η n))).2
      have h5 (t : ℝ) (ht : t ≤ -1) : dist (x 1) (G t) ≤ 3 * ε := by
        refine le_of_tendsto (tendsto_const_nhds.dist (hG' t)) ?_
        filter_upwards [(hb.comp hη.tendsto_atTop).eventually_ge_atTop (T - t)] with n hn
        simp only [Function.comp_apply] at hn
        refine le_of_not_ge fun h => ?_
        linarith [hr' (χ (η n)) (r (χ (η n)) + t) ⟨by linarith, by simpa [add_assoc] using h⟩]
      obtain ⟨i, h⟩ | ⟨q', σ', h⟩ := h
      · fin_cases i
        · have h6 : dist (x 0) (G (-1)) < ε := h (-1)
          linarith [dist_triangle_right (x 0) (x 1) (G (-1)), h5 (-1) le_rfl]
        · have h6 : dist (x 1) (G 0) < ε := h 0
          linarith
      · obtain ⟨t, h6, h7⟩ := (((hc q').1.eventually (Metric.ball_mem_nhds _ hε)).and
          (eventually_le_atBot (-σ' - 1))).exists
        have h8 : dist (c q' t) (x 0) < ε := h6
        linarith [h t, h5 (σ' + t) (by linarith), dist_triangle_right (x 0) (x 1) (G (σ' + t)),
          dist_triangle_left (x 0) (G (σ' + t)) (c q' t)]

end FurtherProofs.MonopoleKnot
