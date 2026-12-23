/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Tangency

/-!
# Tangencies of families of germs of tangles whose cores agree near a point

Tools for the shift of the time of a tangency event of a family of germs of tangles with a wall:
tangency to the wall and tangency events depend only on the cores near the time and the
parameter.

## Main results

* `Skein.KRel.IsTangentAt.of_eventuallyEq`: tangency to the wall depends only on the core near
  the parameter.
* `Skein.KRel.IsTangencyEvent.of_eventuallyEq_shift`: a tangency event of a family is an event,
  at the shifted time, of a family whose cores are near the event those of the given family at
  the shifted times; `Skein.KRel.IsTangencyEvent.of_eventuallyEq` is the case without shift.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

/-! ### Tangencies of families whose cores agree near a point -/

variable {S : Type*} [TopologicalSpace S] {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {n m : ℕ} {K K' : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L L' : ℝ → Fin m → ℝ × ℝ → S × ℝ}
  {k : Fin n ⊕ Fin m}

/-- Tangency to the wall depends only on the core near the parameter: if the core of `(K', L')`
at the time `u'` is, near the parameter `s`, the core of `(K, L)` at the time `u`, a tangency of
the second at `s` is one of the first. -/
theorem IsTangentAt.of_eventuallyEq {u u' s : ℝ} (h : IsTangentAt e K L u k s)
    (hev : ∀ᶠ s' in 𝓝 s, core (K' u') (L' u') k s' = core (K u) (L u) k s') :
    IsTangentAt e K' L' u' k s := by
  have hs : core (K' u') (L' u') k s = core (K u) (L u) k s := hev.self_of_nhds
  have hd : (fun s' => e (core (K' u') (L' u') k s').1 0) =ᶠ[𝓝 s]
      fun s' => e (core (K u) (L u) k s').1 0 := by
    filter_upwards [hev] with s' hs'
    rw [hs']
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    exact h.1
  · rw [hs]
    exact h.2.1
  · rw [hd.deriv_eq]
    exact h.2.2

/-- **An event at a shifted time.**  If, near the time `u₀ + ε` and the parameter `s₀`, the
cores of `(K', L')` at the time `u` are the cores of `(K, L)` at the time `u - ε`, a tangency
event of `(K, L)` at the time `u₀` and the parameter `s₀` is a tangency event of `(K', L')` at
the time `u₀ + ε` and the same parameter. -/
theorem IsTangencyEvent.of_eventuallyEq_shift {u₀ s₀ ε : ℝ} (h : IsTangencyEvent e K L u₀ k s₀)
    (hmem : u₀ + ε ∈ Ioo (0 : ℝ) 1)
    (hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀ + ε, s₀),
      core (K' p.1) (L' p.1) k p.2 = core (K (p.1 - ε)) (L (p.1 - ε)) k p.2) :
    IsTangencyEvent e K' L' (u₀ + ε) k s₀ := by
  have hcs : Continuous fun s : ℝ => ((u₀ + ε, s) : ℝ × ℝ) := by fun_prop
  have hcu : Continuous fun u : ℝ => ((u, s₀) : ℝ × ℝ) := by fun_prop
  have hs : ∀ᶠ s in 𝓝 s₀,
      core (K' (u₀ + ε)) (L' (u₀ + ε)) k s = core (K u₀) (L u₀) k s := by
    filter_upwards [(hcs.tendsto s₀).eventually hev] with s hs
    simpa using hs
  have hu : ∀ᶠ u in 𝓝 (u₀ + ε),
      core (K' u) (L' u) k s₀ = core (K (u - ε)) (L (u - ε)) k s₀ :=
    (hcu.tendsto (u₀ + ε)).eventually hev
  have h1 : (fun s => e (core (K' (u₀ + ε)) (L' (u₀ + ε)) k s).1 0) =ᶠ[𝓝 s₀]
      fun s => e (core (K u₀) (L u₀) k s).1 0 := by
    filter_upwards [hs] with s hs'
    rw [hs']
  have h2 : (fun s => (core (K' (u₀ + ε)) (L' (u₀ + ε)) k s).2) =ᶠ[𝓝 s₀]
      fun s => (core (K u₀) (L u₀) k s).2 := by
    filter_upwards [hs] with s hs'
    rw [hs']
  have h3 : (fun s => e (core (K' (u₀ + ε)) (L' (u₀ + ε)) k s).1 1) =ᶠ[𝓝 s₀]
      fun s => e (core (K u₀) (L u₀) k s).1 1 := by
    filter_upwards [hs] with s hs'
    rw [hs']
  have h4 : (fun u => e (core (K' u) (L' u) k s₀).1 0) =ᶠ[𝓝 (u₀ + ε)]
      fun u => e (core (K (u - ε)) (L (u - ε)) k s₀).1 0 := by
    filter_upwards [hu] with u hu'
    rw [hu']
  refine ⟨hmem, h.mem_dom, h.tangent.of_eventuallyEq hs, ?_, ?_, ?_, ?_⟩
  · rw [h1.deriv.deriv_eq]
    exact h.deriv2
  · rw [h2.deriv_eq]
    exact h.slope
  · rw [h3.deriv_eq]
    exact h.shadow
  · rw [h4.deriv_eq, deriv_comp_sub_const (fun u => e (core (K u) (L u) k s₀).1 0) ε (u₀ + ε),
      add_sub_cancel_right]
    exact h.speed

/-- A tangency event depends only on the cores near the time and the parameter. -/
theorem IsTangencyEvent.of_eventuallyEq {u₀ s₀ : ℝ} (h : IsTangencyEvent e K L u₀ k s₀)
    (hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, s₀),
      core (K' p.1) (L' p.1) k p.2 = core (K p.1) (L p.1) k p.2) :
    IsTangencyEvent e K' L' u₀ k s₀ := by
  have h' := h.of_eventuallyEq_shift (ε := 0) (K' := K') (L' := L') (by simpa using h.mem)
    (by simpa using hev)
  simpa using h'

end Skein.KRel
