/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndGluing.Basic
import Canon.Lemmas.Skein.EndGluing.Chain
import Canon.Lemmas.Skein.WindowReplacement

/-!
# Chains of strips are smooth and immersed

The chain of a walk of smooth strips which run on into each other is smooth on the rectangle,
jointly with the parameter, and immersed where its strips are; the chain of a cycle agrees on the
closed strip with a smooth map of period `1`, immersed where its strips are.

## Main results

* `Skein.EndGluing.contDiffOn_walkMap`, `Skein.EndGluing.injective_fderivWithin_walkMap`: walks.
* `Skein.EndGluing.exists_contDiff_cycleMap`, `Skein.EndGluing.injective_fderiv_of_cycleMap`:
  cycles.
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace EndGluing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Type*}

/-- The rectangle is a set of unique differentiability. -/
theorem uniqueDiffOn_rect : UniqueDiffOn ℝ rect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

/-- **The chain of a walk is smooth** on the rectangle, jointly with the parameter. -/
theorem contDiffOn_walkMap {S : P × Bool → ℝ × ℝ × ℝ → V} (hSs : ∀ δ, ContDiff ℝ ∞ (S δ))
    {w : ℕ → P × Bool} {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (w (k + 1)) (u, x, t) = S (w k) (u, 1 + x, t)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => walkMap S w K q.1 q.2) (univ ×ˢ rect) := by
  rintro ⟨u₀, s₀, t₀⟩ ⟨-, ⟨hs0, hs1⟩, ht₀⟩
  simp only at hs0 hs1 ht₀
  obtain ⟨hi1, hi2, hiK⟩ := walkIndex_spec hK hs0 hs1
  set k : ℕ := min ⌊(K : ℝ) * s₀⌋₊ (K - 1) with hk
  have hev := eventually_walkMap_eq hρ hρ1 hK hjoin hiK hi1 hi2
  have hG : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => S (w k) (q.1, K * q.2.1 - k, q.2.2)) :=
    (hSs _).comp (by fun_prop)
  refine hG.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have h1 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝[univ ×ˢ rect] (u₀, s₀, t₀), q ∈ univ ×ˢ rect :=
      eventually_mem_nhdsWithin
    have h2 := (((continuous_fst.comp continuous_snd).tendsto
      ((u₀, s₀, t₀) : ℝ × ℝ × ℝ)).eventually hev).filter_mono
        (nhdsWithin_le_nhds (s := univ ×ˢ rect))
    filter_upwards [h1, h2] with q hq hq'
    exact hq' hq.2.1.1 hq.2.1.2 q.1 q.2.2 (abs_le.2 hq.2.2)
  · exact hev.self_of_nhds hs0 hs1 u₀ t₀ (abs_le.2 ht₀)

/-- **The chain of a walk is immersed** where its strips are. -/
theorem injective_fderivWithin_walkMap {S : P × Bool → ℝ × ℝ × ℝ → V}
    (hSs : ∀ δ, ContDiff ℝ ∞ (S δ))
    (hSd : ∀ δ u, ∀ q ∈ rect, Injective (fderiv ℝ (fun q' : ℝ × ℝ => S δ (u, q')) q))
    {w : ℕ → P × Bool} {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (w (k + 1)) (u, x, t) = S (w k) (u, 1 + x, t))
    (u : ℝ) {x : ℝ × ℝ} (hx : x ∈ rect) :
    Injective (fderivWithin ℝ (walkMap S w K u) rect x) := by
  obtain ⟨s₀, t₀⟩ := x
  obtain ⟨⟨hs0, hs1⟩, ht₀⟩ := hx
  simp only at hs0 hs1 ht₀
  obtain ⟨hi1, hi2, hiK⟩ := walkIndex_spec hK hs0 hs1
  set k : ℕ := min ⌊(K : ℝ) * s₀⌋₊ (K - 1) with hk
  have hev := eventually_walkMap_eq hρ hρ1 hK hjoin hiK hi1 hi2
  set S' : ℝ × ℝ → V := fun q' => S (w k) (u, q') with hS'
  have hS's : ContDiff ℝ ∞ S' := (hSs _).comp (by fun_prop)
  set G : ℝ × ℝ → V := fun p => S' (-(k : ℝ) + K * p.1, 1 * p.2) with hG
  have hGs : ContDiff ℝ ∞ G := hS's.comp (by fun_prop)
  have hGeq : ∀ q : ℝ × ℝ, S (w k) (u, K * q.1 - k, q.2) = G q := fun q => by
    simp only [hG, hS', one_mul]
    congr 2
    ring_nf
  have heq : walkMap S w K u =ᶠ[𝓝[rect] (s₀, t₀)] G := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝[rect] (s₀, t₀), q ∈ rect := eventually_mem_nhdsWithin
    have h2 := ((continuous_fst.tendsto ((s₀, t₀) : ℝ × ℝ)).eventually hev).filter_mono
      (nhdsWithin_le_nhds (s := rect))
    filter_upwards [h1, h2] with q hq hq'
    exact (hq' hq.1.1 hq.1.2 u q.2 (abs_le.2 hq.2)).trans (hGeq q)
  have hxe : walkMap S w K u (s₀, t₀) = G (s₀, t₀) :=
    (hev.self_of_nhds hs0 hs1 u t₀ (abs_le.2 ht₀)).trans (hGeq (s₀, t₀))
  rw [heq.fderivWithin_eq hxe, ((hGs.differentiable (by simp)) _).fderivWithin
    (uniqueDiffOn_rect _ ⟨⟨hs0, hs1⟩, ht₀⟩)]
  refine WindowReplacement.injective_fderiv_comp_affine (S := S') (a := -(k : ℝ)) (c := K)
    (e := 1) (Nat.cast_ne_zero.2 hK.ne') one_ne_zero ((hS's.differentiable (by simp)) _) ?_
  exact hSd (w k) u _ ⟨⟨by simp only; linarith, by simp only; linarith⟩,
    by simpa using ht₀⟩

/-- **The chain of a cycle is smooth**: it agrees on the closed strip, for every value of the
parameter, with a smooth map of period `1` in the lengthwise variable.  The variables of this map
are the lengthwise variable, the parameter and the variable across the strip, in this order. -/
theorem exists_contDiff_cycleMap {S : P × Bool → ℝ × ℝ × ℝ → V} (hSs : ∀ δ, ContDiff ℝ ∞ (S δ))
    {c : ℕ → P × Bool} {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c (k + 1)) (u, x, t) = S (c k) (u, 1 + x, t))
    (hwrap : ∀ u x t, |x| < ρ → |t| ≤ 1 → S (c 0) (u, x, t) = S (c (K - 1)) (u, 1 + x, t)) :
    ∃ β : ℝ × ℝ × ℝ → V, ContDiff ℝ ∞ β ∧ (∀ s τ, β (s + 1, τ) = β (s, τ)) ∧
      ∀ s u t, |t| ≤ 1 → β (s, u, t) = cycleMap S c K u (s, t) := by
  obtain ⟨β₀, h₀, h₀F⟩ := exists_contDiff_eqOn {τ : ℝ × ℝ | |τ.2| ≤ 1}
    (fun q : ℝ × ℝ × ℝ => cycleMap S c K q.2.1 (q.1, q.2.2)) fun s₀ => by
      have hev := eventually_cycleMap_eq hρ hρ1 hK hjoin hwrap (n := ⌊(K : ℝ) * s₀⌋)
        (Int.floor_le _) (Int.lt_floor_add_one _).le
      exact ⟨_, hev, fun q => S (c (⌊(K : ℝ) * s₀⌋ % K).toNat)
        (q.2.1, K * q.1 - ⌊(K : ℝ) * s₀⌋, q.2.2), (hSs _).comp (by fun_prop),
        fun s hs τ hτ => hs τ.1 τ.2 hτ⟩
  obtain ⟨β, hβ, hper, hββ₀⟩ := exists_contDiff_periodic_eqOn {τ : ℝ × ℝ | |τ.2| ≤ 1} h₀
    fun s τ hτ => by
      rw [h₀F _ _ hτ, h₀F _ _ hτ]
      exact cycleMap_add_one S c K τ.1 s τ.2
  exact ⟨β, hβ, hper, fun s u t ht => (hββ₀ s (u, t) ht).trans (h₀F s (u, t) ht)⟩

/-- **The chain of a cycle is immersed** where its strips are: a smooth map which agrees with
the chain on the closed strip has an injective derivative at the points of the closed strip. -/
theorem injective_fderiv_of_cycleMap {S : P × Bool → ℝ × ℝ × ℝ → V}
    (hSs : ∀ δ, ContDiff ℝ ∞ (S δ))
    (hSd : ∀ δ u, ∀ q ∈ rect, Injective (fderiv ℝ (fun q' : ℝ × ℝ => S δ (u, q')) q))
    {c : ℕ → P × Bool} {K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c (k + 1)) (u, x, t) = S (c k) (u, 1 + x, t))
    (hwrap : ∀ u x t, |x| < ρ → |t| ≤ 1 → S (c 0) (u, x, t) = S (c (K - 1)) (u, 1 + x, t))
    {b : ℝ × ℝ → V} (hb : ContDiff ℝ ∞ b) (u : ℝ)
    (hbF : ∀ s t, |t| ≤ 1 → b (s, t) = cycleMap S c K u (s, t)) (s t : ℝ) (ht : |t| ≤ 1) :
    Injective (fderiv ℝ b (s, t)) := by
  set n : ℤ := ⌊(K : ℝ) * s⌋ with hn
  have hev := eventually_cycleMap_eq hρ hρ1 hK hjoin hwrap (n := n) (s₀ := s)
    (Int.floor_le _) (Int.lt_floor_add_one _).le
  set S' : ℝ × ℝ → V := fun q' => S (c (n % K).toNat) (u, q') with hS'
  have hS's : ContDiff ℝ ∞ S' := (hSs _).comp (by fun_prop)
  set G : ℝ × ℝ → V := fun p => S' (-(n : ℝ) + K * p.1, 1 * p.2) with hG
  have hGs : ContDiff ℝ ∞ G := hS's.comp (by fun_prop)
  have hGeq : ∀ q : ℝ × ℝ, S (c (n % K).toNat) (u, K * q.1 - n, q.2) = G q := fun q => by
    simp only [hG, hS', one_mul]
    congr 2
    ring_nf
  rw [fderiv_eq_of_eqOn_strip hev ht ((hb.differentiable (by simp)) _)
    ((hGs.differentiable (by simp)) _) fun s' hs' t' ht' =>
      (hbF s' t' ht').trans ((hs' u t' ht').trans (hGeq (s', t')))]
  refine WindowReplacement.injective_fderiv_comp_affine (S := S') (a := -(n : ℝ)) (c := K)
    (e := 1) (Nat.cast_ne_zero.2 hK.ne') one_ne_zero ((hS's.differentiable (by simp)) _) ?_
  exact hSd _ u _ ⟨⟨by simp only; linarith [Int.floor_le ((K : ℝ) * s)],
    by simp only; linarith [Int.lt_floor_add_one ((K : ℝ) * s)]⟩, by simpa using abs_le.1 ht⟩

end EndGluing

end Skein
