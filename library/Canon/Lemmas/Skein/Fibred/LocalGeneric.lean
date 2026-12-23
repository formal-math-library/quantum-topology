/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.PushedFamily
import Canon.Lemmas.Skein.Fibred.LocalStatic
import Canon.Lemmas.Skein.Fibred.ClosedEvents
import Canon.Lemmas.Skein.Fibred.ClosedPictureFamily
import Canon.Lemmas.Skein.Fibred.TwistGeneric

/-!
# A family of band germs which moves in one fibre chart is made generic

Let `p : M → F` be a fibred map from an oriented three-manifold and `G` a smooth family of band
germs which moves only over the unit disc of the base chart of a fibre chart and is regular at
its two ends.  This file replaces it by a family with the same ends whose shadows are regular
except at finitely many times, at each of which they have one nondegenerate cusp, tangency or
triple point.

The cores are treated first: a closed picture of the cores
(`Skein.Fibred.IsLocalCoreFamily.exists_closedPicture`) is perturbed by the horizontal pushes of
the fibre chart (`Skein.Fibred.IsFibreChart.exists_pushed_family`); for almost every small
coefficient vector the perturbed picture has the generic properties
(`Reidemeister.Smooth.exists_ae_genericJets_of_local`), and its events are the events of the
shadows of the pushed cores (`Skein.Fibred.IsClosedPicture.exists_events`).  Then the bands are
turned about their cores (`Skein.Fibred.IsLocalFamily.exists_regular_junctions`), which makes
the germs between the events regular and the twist functions simple at the cusps.

## Main results

* `Skein.Fibred.IsLocalFamily.exists_generic_cores`: the family with generic shadows of the
  cores;
* `Skein.Fibred.IsLocalFamily.exists_generic`: the generic family of band germs.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory

noncomputable section

namespace Skein.Fibred

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A family of band germs which moves in one fibre chart is pushed to a family whose cores
have generic shadows.**  Let `G` be a smooth family of band germs which moves only over the
closed unit disc of the base chart of a fibre chart and is regular at the times `0` and `1`.
Then there are band germs `G' u` for all times `u`, jointly smooth, with `G' 0 = G 0` and
`G' 1 = G 1`, moving only over the closed disc of radius `3/2` and regular over its complement,
and times `0 = τ 0 < τ 1 < ⋯ < τ m = 1` at which the shadows of the cores of `G'` are regular,
such that between two consecutive times either the shadows are regular throughout, or they are
regular except at one time strictly in between, at which they have one nondegenerate cusp, one
nondegenerate tangency or one nondegenerate triple point. -/
theorem IsLocalFamily.exists_generic_cores [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e 1 G)
    (h0 : IsRegularGerm o p (G 0)) (h1 : IsRegularGerm o p (G 1)) :
    ∃ (G' : ℝ → Fin n → ℝ × ℝ → M) (m : ℕ) (τ : ℕ → ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G' q.1 i q.2) ∧
      (∀ u, IsBandGerm I (G' u)) ∧ G' 0 = G 0 ∧ G' 1 = G 1 ∧
      (∀ i s, (∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), G' u i (s, t) = G' 0 i (s, t)) ∨
        ∀ u, p (G' u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 (3 / 2)) ∧
      (∀ u, IsRegularGermOver o p (G' u) (e.symm '' Metric.closedBall 0 (3 / 2))ᶜ) ∧
      τ 0 = 0 ∧ τ m = 1 ∧ (∀ j < m, τ j < τ (j + 1)) ∧
      (∀ j ≤ m, IsRegularOver o p (fun i s => G' (τ j) i (s, 0)) Set.univ) ∧
      ∀ j < m,
        (∀ u ∈ Set.Icc (τ j) (τ (j + 1)),
          IsRegularOver o p (fun i s => G' u i (s, 0)) Set.univ) ∨
        ∃ c ∈ Set.Ioo (τ j) (τ (j + 1)),
          (∀ u ∈ Set.Icc (τ j) (τ (j + 1)), u ≠ c →
            IsRegularOver o p (fun i s => G' u i (s, 0)) Set.univ) ∧
          ((∃ i s₀, IsCuspEvent o p e (fun u i s => G' u i (s, 0)) c i s₀) ∨
            (∃ i j s₁ s₂, IsTangencyEvent o p e (fun u i s => G' u i (s, 0)) c i j s₁ s₂) ∨
            ∃ i j k s₁ s₂ s₃,
              IsTripleEvent o p e (fun u i s => G' u i (s, 0)) c i j k s₁ s₂ s₃) := by
  classical
  -- the clamped family
  have hσmem : ∀ u, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set Gc : ℝ → Fin n → ℝ × ℝ → M := fun u => G (Real.smoothTransition u) with hGc
  have hGc0 : Gc 0 = G 0 := by rw [hGc]; simp only [Real.smoothTransition.zero]
  have hGc1 : Gc 1 = G 1 := by rw [hGc]; simp only [Real.smoothTransition.one]
  have hGcs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => Gc q.1 i q.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((Real.smoothTransition q.1, q.2) : ℝ × ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hG.1 i).comp h1.contMDiff
  have hGcb : ∀ u, IsBandGerm I (Gc u) := fun u => hG.2 _ (hσmem u)
  have hGcloc : ∀ i s, (∀ u, ∀ᶠ t in 𝓝 (0 : ℝ), Gc u i (s, t) = Gc 0 i (s, t)) ∨
      ∀ u, p (Gc u i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1 := by
    intro i s
    rcases hloc i s with h | h
    · refine Or.inl fun u => ?_
      rw [hGc0]
      exact h _ (hσmem u)
    · exact Or.inr fun u => h _ (hσmem u)
  -- the closed picture of the given family, clamped
  obtain ⟨K₀, hK₀s, hK₀per, hK₀in, hK₀out, hK₀stat, hK₀gen⟩ :=
    hloc.isLocalCoreFamily.exists_closedPicture hp hψ hG.isCoreFamily
      (u₀ := 0) ⟨le_rfl, zero_le_one⟩ (h0.2.1.mono (Set.subset_univ _)) (ρ := 3) (by norm_num)
  set Kc : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u => K₀ (Real.smoothTransition u)
    with hKc
  have hKc0 : Kc 0 = K₀ 0 := by rw [hKc]; simp only [Real.smoothTransition.zero]
  have hKcs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Kc q.1 i q.2 := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((Real.smoothTransition q.1, q.2) : ℝ × ℝ) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (hK₀s i).comp h1
  have hKcpic : IsClosedPicture p e (fun u i s => Gc u i (s, 0)) Kc 3 :=
    ⟨hKcs, fun u i => hK₀per _ i, fun u i s h => hK₀in _ (hσmem u) i s h,
      fun u i s h => hK₀out _ (hσmem u) i s h⟩
  -- the static part
  have hGcout : ∀ u, IsRegularGermOver o p (Gc u) (e.symm '' Metric.closedBall 0 1)ᶜ :=
    fun u => isRegularGermOver_compl_of_local hp hψ hGcb hGcloc (hGc0 ▸ h0) u
  have hsurj : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∃ u, Real.smoothTransition u = v := by
    intro v hv
    have h1 : Set.Icc (Real.smoothTransition 0) (Real.smoothTransition 1) ⊆
        Real.smoothTransition '' Set.Icc 0 1 :=
      intermediate_value_Icc zero_le_one Real.smoothTransition.continuous.continuousOn
    rw [Real.smoothTransition.zero, Real.smoothTransition.one] at h1
    obtain ⟨u, -, hu⟩ := h1 hv
    exact ⟨u, hu⟩
  have hKcgen : ∀ u, IsGenericOn (2 * Real.pi) (Kc u) fun i => {t | 1 < ‖Kc u i t‖} := by
    intro u
    refine hKcpic.isGenericOn_of_local hψ (by norm_num)
      (fun i s => ?_) (fun i s hs u => ?_) (hKc0 ▸ hK₀gen) u
    · rcases hGcloc i s with h | h
      · exact Or.inl fun u => (h u).self_of_nhds
      · exact Or.inr h
    · have h2 : ∀ v ∈ Set.Icc (0 : ℝ) 1, G v i (s, 0) = G 0 i (s, 0) := by
        intro v hv
        obtain ⟨u', rfl⟩ := hsurj v hv
        have := hs u'
        rw [hGc0] at this
        exact this
      have h3 := hK₀stat i s h2
      show K₀ (Real.smoothTransition u) i (2 * Real.pi * s) =
        K₀ (Real.smoothTransition 0) i (2 * Real.pi * s)
      rw [Real.smoothTransition.zero]
      exact h3 _ (hσmem u)
  -- the pushed family
  obtain ⟨θ, Γ, hθ, hΓ, hθper, hΓper, hθne, hflat, hΓd, hΓinj, hev⟩ :=
    hψ.exists_pushed_family hp hGcs hGcb hGcloc hGcout hKcpic
  have hlocK : ∀ i t, (∀ u ∈ Set.Icc (0 : ℝ) 1, Kc u i t = Kc 0 i t) ∨
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖Kc u i t‖ ≤ 1 := by
    intro i t
    have ht : t = 2 * Real.pi * (t / (2 * Real.pi)) := by
      field_simp
    rcases hGcloc i (t / (2 * Real.pi)) with h | h
    · refine Or.inl fun u _ => ?_
      have h2 : ∀ v ∈ Set.Icc (0 : ℝ) 1,
          G v i (t / (2 * Real.pi), 0) = G 0 i (t / (2 * Real.pi), 0) := by
        intro v hv
        obtain ⟨u', rfl⟩ := hsurj v hv
        have := (h u').self_of_nhds
        rw [hGc0] at this
        exact this
      have h3 := hK₀stat i _ h2
      rw [ht]
      show K₀ (Real.smoothTransition u) i _ = K₀ (Real.smoothTransition 0) i _
      rw [Real.smoothTransition.zero]
      exact h3 _ (hσmem u)
    · refine Or.inr fun u _ => ?_
      obtain ⟨x, hx, hxe⟩ := h u
      have h2 := hKcpic.eq_of_mem u i (t / (2 * Real.pi))
        (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num)) (h u))
      rw [← ht] at h2
      rw [h2, ← hxe, e.right_inv (by rw [hψ.target_eq]; exact Set.mem_univ x)]
      exact mem_closedBall_zero_iff.1 hx
  obtain ⟨ε, hε, -, hae⟩ := exists_ae_genericJets_of_local (S := 43) (D := 23) (by norm_num)
    le_rfl hθ hΓ hKcs hθper hΓper hKcpic.periodic (U := Set.Ioo 0 1) Set.Ioo_subset_Icc_self
    (r := 1) (r' := 5 / 4) (r₂ := 3 / 2) (by norm_num) (by norm_num) hlocK (hKc0 ▸ hK₀gen)
    (fun u hu i t h => (hθne u i t).2 ⟨hu, h⟩)
    (fun u hu i t h => hΓd u i t ((hθne u i t).2 ⟨hu, h⟩))
    (fun u hu i j s t hs ht h => hΓinj u i j s t ((hθne u i s).2 ⟨hu, hs⟩)
      ((hθne u j t).2 ⟨hu, ht⟩) h) Measure.addHaar
  have hevε : ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)), ‖b‖ < ε :=
    Metric.eventually_nhds_iff.2 ⟨ε, hε, fun b hb => by rwa [dist_zero_right] at hb⟩
  obtain ⟨b, ⟨⟨G', hG's, hG'b, hG'out01, hG'loc, hG'reg, hG'pic, hG'in⟩, hbε⟩, hjets⟩ :=
    exists_and_of_eventually_of_ae Measure.addHaar 0 (hev.and hevε) hae
  have hgen : GenericJets (pertCurve 43 23 θ Γ Kc b) (Set.Ioo 0 1) := hjets hbε
  -- outside the disc of radius `3/2` the closed picture is the static one
  have hθout : ∀ u i t, 3 / 2 < ‖pertCurve 43 23 θ Γ Kc b u i t‖ → θ u i t = 0 := by
    intro u i t h
    by_contra hcon
    exact absurd (hG'in u i t hcon) (not_lt.2 h.le)
  have hKeq : ∀ u i t, θ u i t = 0 → pertCurve 43 23 θ Γ Kc b u i t = Kc u i t ∧
      deriv (pertCurve 43 23 θ Γ Kc b u i) t = deriv (Kc u i) t :=
    fun u i t h => ⟨pertCurve_of_eq_zero 43 23 Γ Kc b h,
      deriv_pertCurve_of_eq_zero 43 23 hθ hΓ hKcs b h (hflat u i t h)⟩
  have hKout : ∀ u, IsGenericOn (2 * Real.pi) (pertCurve 43 23 θ Γ Kc b u)
      fun i => {t | 3 / 2 < ‖pertCurve 43 23 θ Γ Kc b u i t‖} := by
    intro u
    have hmem : ∀ i t, 3 / 2 < ‖pertCurve 43 23 θ Γ Kc b u i t‖ → 1 < ‖Kc u i t‖ := by
      intro i t h
      rw [← (hKeq u i t (hθout u i t h)).1]
      linarith
    refine ⟨fun i t ht => ?_, fun i j s hs t ht hst hns => ?_,
      fun i j k s hs t ht w hw h1 h2 => ?_⟩
    · rw [(hKeq u i t (hθout u i t ht)).2]
      exact (hKcgen u).deriv_ne_zero i t (hmem i t ht)
    · rw [(hKeq u i s (hθout u i s hs)).2, (hKeq u j t (hθout u j t ht)).2]
      refine (hKcgen u).transversal i j s (hmem i s hs) t (hmem j t ht) ?_ hns
      rw [← (hKeq u i s (hθout u i s hs)).1, ← (hKeq u j t (hθout u j t ht)).1]
      exact hst
    · refine (hKcgen u).no_triple i j k s (hmem i s hs) t (hmem j t ht) w (hmem k w hw) ?_ ?_
      · rw [← (hKeq u i s (hθout u i s hs)).1, ← (hKeq u j t (hθout u j t ht)).1]
        exact h1
      · rw [← (hKeq u j t (hθout u j t ht)).1, ← (hKeq u k w (hθout u k w hw)).1]
        exact h2
  -- the cores of the pushed family
  have hC : ∀ u, IsCoreSystem I fun i s => G' u i (s, 0) := fun u => (hG'b u).isCoreSystem
  have hG'0 : G' 0 = G 0 := by
    rw [hG'out01 0 (fun h => lt_irrefl _ h.1), hGc0]
  have hG'1 : G' 1 = G 1 := by
    rw [hG'out01 1 (fun h => lt_irrefl _ h.2), hGc1]
  have hK0 : IsGeneric (2 * Real.pi) (pertCurve 43 23 θ Γ Kc b 0) := by
    refine hG'pic.isGeneric_of_isRegularOver hψ (by norm_num) (hKout 0) ?_
    show IsRegularOver o p (fun i s => G' 0 i (s, 0)) Set.univ
    rw [hG'0]
    exact h0.2.1
  have hK1 : IsGeneric (2 * Real.pi) (pertCurve 43 23 θ Γ Kc b 1) := by
    refine hG'pic.isGeneric_of_isRegularOver hψ (by norm_num) (hKout 1) ?_
    show IsRegularOver o p (fun i s => G' 1 i (s, 0)) Set.univ
    rw [hG'1]
    exact h1.2.1
  obtain ⟨m, τ, hτ0, hτm, hτmono, hτreg, hevents⟩ :=
    hG'pic.exists_events hp hψ hC (by norm_num) (fun u => (hG'reg u).1) hKout hgen hK0 hK1
  exact ⟨G', m, τ, hG's, hG'b, hG'0, hG'1, hG'loc, hG'reg, hτ0, hτm, hτmono, hτreg, hevents⟩

/-- **A family of band germs which moves in one fibre chart is made generic, keeping its
ends.**  Let `G` be a smooth family of band germs which moves only over the closed unit disc of
the base chart of a fibre chart and is regular at the times `0` and `1`.  Then there are a smooth
family `G'` of band germs with the same ends, moving only over the closed disc of radius `3`,
and times `0 = τ 0 < τ 1 < ⋯ < τ m = 1` at which the germs of `G'` are regular, such that
between two consecutive times either the shadows of the cores are regular throughout, or they
are regular except at one time strictly in between, at which they have one nondegenerate cusp
where the twist function has a simple zero, one nondegenerate tangency or one nondegenerate
triple point. -/
theorem IsLocalFamily.exists_generic [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e 1 G)
    (h0 : IsRegularGerm o p (G 0)) (h1 : IsRegularGerm o p (G 1)) :
    ∃ (G' : ℝ → Fin n → ℝ × ℝ → M) (m : ℕ) (τ : ℕ → ℝ), IsGermFamily I G' ∧
      IsLocalFamily p e 3 G' ∧ G' 0 = G 0 ∧ G' 1 = G 1 ∧ τ 0 = 0 ∧ τ m = 1 ∧
      (∀ j < m, τ j < τ (j + 1)) ∧ (∀ j ≤ m, IsRegularGerm o p (G' (τ j))) ∧
      ∀ j < m,
        (∀ u ∈ Set.Icc (τ j) (τ (j + 1)),
          IsRegularOver o p (fun i s => G' u i (s, 0)) Set.univ) ∨
        ∃ c ∈ Set.Ioo (τ j) (τ (j + 1)),
          (∀ u ∈ Set.Icc (τ j) (τ (j + 1)), u ≠ c →
            IsRegularOver o p (fun i s => G' u i (s, 0)) Set.univ) ∧
          ((∃ i s₀, IsCuspEvent o p e (fun u i s => G' u i (s, 0)) c i s₀ ∧
              deriv (twistDet p e (G' c) i) s₀ ≠ 0) ∨
            (∃ i j s₁ s₂, IsTangencyEvent o p e (fun u i s => G' u i (s, 0)) c i j s₁ s₂) ∨
            ∃ i j k s₁ s₂ s₃,
              IsTripleEvent o p e (fun u i s => G' u i (s, 0)) c i j k s₁ s₂ s₃) := by
  classical
  obtain ⟨G₁, m, τ, hG₁s, hG₁b, hG₁0, hG₁1, hG₁loc, hG₁reg, hτ0, hτm, hτmono, hτreg, hevents⟩ :=
    hloc.exists_generic_cores hp hψ hG h0 h1
  -- the junction times are increasing
  have hτlt : ∀ k, k ≤ m → ∀ j, j < k → τ j < τ k := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · exact (ih (by omega) j hj').trans (hτmono k (by omega))
      · exact hτmono j (by omega)
  have hτle : ∀ j k, j ≤ k → k ≤ m → τ j ≤ τ k := by
    intro j k hjk hk
    rcases Nat.lt_or_eq_of_le hjk with h | rfl
    · exact (hτlt k hk j h).le
    · exact le_rfl
  -- the junction times in the interior and the cusps
  set J : Finset ℝ := (Finset.Ioo 0 m).image τ with hJdef
  set Q : ℕ → ℝ × Fin n × ℝ → Prop := fun j x => x.1 ∈ Set.Ioo (τ j) (τ (j + 1)) ∧
    (∀ u ∈ Set.Icc (τ j) (τ (j + 1)), u ≠ x.1 →
      IsRegularOver o p (fun i s => G₁ u i (s, 0)) Set.univ) ∧
    IsCuspEvent o p e (fun u i s => G₁ u i (s, 0)) x.1 x.2.1 x.2.2 with hQdef
  set P : Finset (ℝ × Fin n × ℝ) := (Finset.range m).biUnion fun j =>
    if h : ∃ x, Q j x then {h.choose} else ∅ with hPdef
  have hPmem : ∀ x ∈ P, ∃ j < m, Q j x := by
    intro x hx
    rw [hPdef, Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hx⟩ := hx
    by_cases h : ∃ x, Q j x
    · rw [dif_pos h, Finset.mem_singleton] at hx
      exact ⟨j, Finset.mem_range.1 hj, hx ▸ h.choose_spec⟩
    · rw [dif_neg h] at hx
      exact absurd hx (Finset.notMem_empty _)
  have hPof : ∀ j < m, (∃ x, Q j x) → ∃ x ∈ P, Q j x := by
    intro j hj h
    refine ⟨h.choose, ?_, h.choose_spec⟩
    rw [hPdef, Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.2 hj, by rw [dif_pos h]; exact Finset.mem_singleton_self _⟩
  have hJ : ∀ τ' ∈ J, τ' ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsRegularOver o p (fun i s => G₁ τ' i (s, 0)) Set.univ := by
    intro τ' hτ'
    rw [hJdef, Finset.mem_image] at hτ'
    obtain ⟨j, hj, rfl⟩ := hτ'
    rw [Finset.mem_Ioo] at hj
    refine ⟨⟨?_, ?_⟩, hτreg j hj.2.le⟩
    · rw [← hτ0]
      exact hτlt j hj.2.le 0 hj.1
    · rw [← hτm]
      exact hτlt m le_rfl j hj.2
  have hP : ∀ x ∈ P, x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      p (G₁ x.1 x.2.1 (x.2.2, 0)) ∈ e.source ∧
      deriv (fun s => e (p (G₁ x.1 x.2.1 (s, 0)))) x.2.2 = 0 ∧
      iteratedDeriv 2 (fun s => e (p (G₁ x.1 x.2.1 (s, 0)))) x.2.2 ≠ 0 := by
    intro x hx
    obtain ⟨j, hj, hx1, -, hcusp⟩ := hPmem x hx
    refine ⟨⟨?_, ?_⟩, hcusp.mem_source, hcusp.deriv_eq_zero, fun h => hcusp.planeDet_cusp ?_⟩
    · have := hτle 0 j (Nat.zero_le j) hj.le
      rw [hτ0] at this
      exact lt_of_le_of_lt this hx1.1
    · have := hτle (j + 1) m hj le_rfl
      rw [hτm] at this
      exact lt_of_lt_of_le hx1.2 this
    · rw [h]
      exact planeDet_zero_left _
  obtain ⟨G₂, hG₂, hG₂loc, hG₂0, hG₂1, hG₂core, hG₂J, hG₂P⟩ :=
    IsLocalFamily.exists_regular_junctions hp hψ (r := 3 / 2) (by norm_num)
      ⟨hG₁s, fun u _ => hG₁b u⟩
      (fun i s => (hG₁loc i s).imp (fun h u _ => h u) fun h u _ => h u) (hG₁0 ▸ h0) J hJ P hP
  have hcoreF : (fun u i s => G₂ u i (s, 0)) = fun u i s => G₁ u i (s, 0) := by
    funext u i s
    exact hG₂core u i s
  have hcoreu : ∀ u, (fun i s => G₂ u i (s, 0)) = fun i s => G₁ u i (s, 0) := fun u =>
    congrFun hcoreF u
  refine ⟨G₂, m, τ, hG₂, hG₂loc, hG₂0.trans hG₁0, hG₂1.trans hG₁1, hτ0, hτm, hτmono,
    fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hτ0, hG₂0, hG₁0]
      exact h0
    · rcases Nat.lt_or_eq_of_le hj with hjm | rfl
      · exact hG₂J _ (Finset.mem_image_of_mem τ (Finset.mem_Ioo.2 ⟨hj0, hjm⟩))
      · rw [hτm, hG₂1, hG₁1]
        exact h1
  · rcases hevents j hj with hreg | ⟨c, hc, hR, hcusp | htan | htri⟩
    · refine Or.inl fun u hu => ?_
      rw [hcoreu u]
      exact hreg u hu
    · obtain ⟨i, s₀, hcu⟩ := hcusp
      obtain ⟨x, hxP, hxQ⟩ := hPof j hj ⟨(c, i, s₀), hc, hR, hcu⟩
      refine Or.inr ⟨x.1, hxQ.1, fun u hu hne => ?_, Or.inl ⟨x.2.1, x.2.2, ?_, hG₂P x hxP⟩⟩
      · rw [hcoreu u]
        exact hxQ.2.1 u hu hne
      · rw [hcoreF]
        exact hxQ.2.2
    · refine Or.inr ⟨c, hc, fun u hu hne => ?_, Or.inr (Or.inl ?_)⟩
      · rw [hcoreu u]
        exact hR u hu hne
      · rw [hcoreF]
        exact htan
    · refine Or.inr ⟨c, hc, fun u hu hne => ?_, Or.inr (Or.inr ?_)⟩
      · rw [hcoreu u]
        exact hR u hu hne
      · rw [hcoreF]
        exact htri

end Skein.Fibred
