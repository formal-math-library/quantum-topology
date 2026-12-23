/-
The end of a periodic isotopy is truncatable.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fragment.ShortTime
import Canon.Lemmas.Topology.Conical.IsotopyExtension.TimeSteps

/-!
# Fragmentation of periodic isotopies

With the starting time as a parameter one short time serves for all starting times, so the end of
a periodic isotopy over all coordinates is a composite of finitely many truncatable maps: over
every ball a compactly supported move agrees with it and moves the coordinate by a bound which
does not depend on the ball.

## Main results

* `Topology.EuclideanFactor.IsPeriodicIsotopy.isTruncatable_end`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology.EuclideanFactor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace} {P : EuclideanFactor V Y}
  {G : PartialFamily (ℝ × E) Y} {Γ : AddSubgroup V} {h : ℝ}

/-- A periodic isotopy started at any time is one. -/
theorem IsPeriodicIsotopy.shift (hG : P.IsPeriodicIsotopy G Γ h) :
    P.IsPeriodicIsotopy G.shift Γ h := by
  have hmem : ∀ z : (ℝ × ℝ × E) × Y.carrier, z.2 ∈ P.domain → ((z.1.2.1, z.1.2.2), z.2) ∈ G.target :=
    fun z hz => hG.mem_target hz
  have hfn : ∀ z : (ℝ × ℝ × E) × Y.carrier, z.2 ∈ P.domain → G.shift.fn z =
      G.fn ((z.1.2.1 + z.1.1, z.1.2.2), G.symm.fn ((z.1.2.1, z.1.2.2), z.2)) :=
    fun z hz => PartialFamily.shift_fn (hmem z hz)
  refine ⟨?_, ?_, PartialFamily.StartsAtId.shift G, fun z hz hzh => ?_, fun γ hγ z hz => ?_⟩
  · ext ⟨⟨s, t, e⟩, y⟩
    rw [PartialFamily.mem_shift_source]
    refine ⟨fun hy => ⟨trivial, ?_⟩, fun hy => ⟨hG.mem_target hy.2,
      hG.mem_source (z := ((t + s, e), _)) (hG.symm_mem_domain (z := ((t, e), y)) hy.2)⟩⟩
    have h1 := hy.1
    rw [hG.target_eq] at h1
    exact h1.2
  · ext ⟨⟨s, t, e⟩, y⟩
    change ((s, t, e), y) ∈ G.shift.symm.source ↔ _
    rw [PartialFamily.shift, PartialFamily.symm_trans, PartialFamily.mem_trans_source]
    refine ⟨fun hy => ⟨trivial, ?_⟩, fun hy => ⟨hG.mem_target (z := ((t + s, e), y)) hy.2,
      hG.mem_source (z := ((t, e), _)) (hG.symm_mem_domain (z := ((t + s, e), y)) hy.2)⟩⟩
    have h1 : ((t + s, e), y) ∈ G.target := hy.1
    rw [hG.target_eq] at h1
    exact h1.2
  · rw [hfn z hz, hG.symm_eq_of_le_height (z := (_, z.2)) hz hzh]
    exact hG.eq_of_le_height (_, z.2) hz hzh
  · rw [hfn (z.1, P.shift γ z.2) (P.shift_mem _ hz), hfn z hz,
      hG.symm_fn_shift hγ (z := ((z.1.2.1, z.1.2.2), z.2)) hz]
    exact hG.fn_shift γ hγ ((z.1.2.1 + z.1.1, z.1.2.2), _) (hG.symm_mem_domain hz)

/-- **The end of a periodic isotopy is truncatable.** -/
theorem IsPeriodicIsotopy.isTruncatable_end [ProperSpace V] [FiniteDimensional ℝ E]
    (hG : P.IsPeriodicIsotopy G Γ h) {O : Set Y.carrier} (hIE : IsotopyExtensionIn Y O)
    (hO : P.domain ⊆ O) {p p₁ : ℝ} (hp : 0 < p) (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖)
    (hcov : ∀ v : V, ∃ γ ∈ Γ, ‖v - γ‖ ≤ p₁) {h' : ℝ} (hh : h < h') {K : Set E}
    (hK : IsCompact K) (hGK : ∀ e ∉ K, G.TrivialAt e) :
    P.IsTruncatable h' {e | G.TrivialAt e} fun z => G.fn ((1, z.1), z.2) := by
  obtain ⟨T, hT, Q, hQ, hQG⟩ := hG.shift.exists_short_truncatable hIE hO hp hΓ hcov hh
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hT
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  suffices hind : ∀ n : ℕ, n ≤ N + 1 →
      P.IsTruncatable h' {e | G.TrivialAt e} fun z => G.fn ((n / (N + 1), z.1), z.2) by
    have h1 := hind (N + 1) le_rfl
    simpa [div_self hN0.ne'] using h1
  have htrivS : ∀ (t : ℝ) e, G.TrivialAt e → G.shift.TrivialAt (t, e) := fun t e he s y hy => by
    obtain ⟨h1, h2⟩ := PartialFamily.mem_shift_source.1 hy
    rw [PartialFamily.shift_fn h1]
    have h3 := G.fn_symm_fn h1
    rw [he _ _ (G.mk_symm_fn_mem_source h1)] at h3
    rw [show G.symm.fn ((t, e), y) = y from h3] at h2 ⊢
    exact he _ _ h2
  intro n
  induction n with
  | zero =>
    refine fun _ => isTruncatable_snd.congr fun z hz => ?_
    simpa using hG.startsAtId z.1 z.2 (hG.mem_source hz)
  | succ n ih =>
    intro hn
    set t : ℝ := n / (N + 1) with ht
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [ht, div_le_one hN0]
      exact_mod_cast Nat.le_of_succ_le hn⟩
    obtain ⟨L, hL, hQF⟩ := hQ.pullback (A := fun e : E => ((1 : ℝ) / (N + 1), t, e))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hQ' : P.IsTruncatable h' {e | G.TrivialAt e}
        fun z => Q.fn (((1 : ℝ) / (N + 1), t, z.1), z.2) := ⟨L, hL, fun M => by
      obtain ⟨F, hm, hout, hd, heq, hZ⟩ := hQF M
      exact ⟨F, hm, hout, hd, heq, fun e he y => hZ e (htrivS t e he) y⟩⟩
    refine (hQ'.comp (ih (Nat.le_of_succ_le hn))).congr fun z hz => ?_
    have hz' : G.fn ((t, z.1), z.2) ∈ P.domain := hG.mem_domain hz
    have hstep : ((n + 1 : ℕ) : ℝ) / (N + 1) = t + 1 / (N + 1) := by
      rw [ht, Nat.cast_succ, add_div]
    show G.fn ((((n + 1 : ℕ) : ℝ) / (N + 1), z.1), z.2) =
      Q.fn (((1 : ℝ) / (N + 1), t, z.1), G.fn ((t, z.1), z.2))
    rw [hstep]
    by_cases he : z.1 ∈ K
    · rw [hQG _ ⟨by positivity, hN.le⟩ (t, z.1) ⟨ht1, he⟩ _ hz']
      exact (PartialFamily.shift_apply (hG.mem_source hz) (hG.mem_source hz)).2.symm
    · obtain ⟨F, -, -, -, heq, hZ⟩ := hQF ‖P.coord (G.fn ((t, z.1), z.2))‖
      have h1 := heq (z.1, G.fn ((t, z.1), z.2)) hz' le_rfl
      dsimp only at h1
      rw [← h1, hZ z.1 (htrivS t _ (hGK _ he)),
        hGK _ he t z.2 (hG.mem_source hz), hGK _ he _ z.2 (hG.mem_source hz)]

end Topology.EuclideanFactor
