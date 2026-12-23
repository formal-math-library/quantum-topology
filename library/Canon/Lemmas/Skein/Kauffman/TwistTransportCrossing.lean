/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.TwistTransport
import Canon.Lemmas.Skein.Kauffman.TwistIntegral
import Canon.Lemmas.Skein.Kauffman.TwistCrossing

/-!
# The total twist of a family of bands cut and reglued at a standard crossing

A family of bands in standard position at a crossing is changed inside the box of the crossing
only: the new cores are the old ones outside the box, and near each point of its cores the new
family is either a lengthwise reparametrisation of an old band, or has no twist density and lies
in the box.  Then the total twist against the blackboard framing is unchanged.  This applies to
the two smoothings of the crossing and to the change of the crossing.

## Main results

* `Skein.KauffmanSphere.IsStandardCrossing.bbTwist_eq_of_locally_reparam`: the total twist of a
  family of bands obtained by cutting and regluing inside the box of a standard crossing.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The points of the link of the cores of a family of bands are the points `b i (s, 0)`. -/
theorem mem_carrier_coreLink {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {hb : IsBandFamily 𝓘(ℝ, E3) b}
    {x : E3} : x ∈ (coreLink b hb).carrier ↔ ∃ i s, b i (s, 0) = x := by
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  rw [Knot.Link.carrier, mem_iUnion]
  constructor
  · rintro ⟨i, θ, rfl⟩
    exact ⟨i, θ / (2 * Real.pi), rfl⟩
  · rintro ⟨i, s, rfl⟩
    refine ⟨i, 2 * Real.pi * s, ?_⟩
    rw [coreLink_apply, mul_div_cancel_left₀ _ hpi]

/-- The image of the box of a crossing by the chart is closed. -/
theorem isClosed_image_crossBox {q₀ : E3} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    IsClosed (boxChart q₀ ε η '' crossBox) := by
  have e : boxChart q₀ ε η '' crossBox =
      {q : E3 | |q 0 - q₀ 0| ≤ 5 / 2 * ε ∧ |q 1 - q₀ 1| ≤ 5 / 2 * ε ∧
        |q 2 - q₀ 2| ≤ 5 / 2 * η} := by
    ext q
    exact mem_image_crossBox_iff hε hη
  rw [e]
  have h : ∀ k : Fin 3, Continuous fun q : E3 => |q k - q₀ k| := fun k => by fun_prop
  exact ((isClosed_le (h 0) continuous_const).inter
    ((isClosed_le (h 1) continuous_const).inter (isClosed_le (h 2) continuous_const)))

namespace IsStandardCrossing

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n}
  {q₀ : E3} {ε η : ℝ}

/-- **Cutting and regluing inside the box of a standard crossing keeps the total twist.**  Let
`b` be a family of bands in standard position at a crossing and `b'` a family of bands whose
cores are, outside the box of the crossing, those of `b`, and inside the box any set `C`.  If
near each point of a core of `b'` the family `b'` is a lengthwise reparametrisation of a band of
`b`, possibly turned over across the core, or else the point lies in the box and the twist
density of `b'` vanishes there, then `b'` and `b` have the same total twist. -/
theorem bbTwist_eq_of_locally_reparam (hs : IsStandardCrossing b hb D q₀ ε η) {n' : ℕ}
    {b' : Fin n' → ℝ × ℝ → E3} (hb' : IsBandFamily 𝓘(ℝ, E3) b') {C : Set E3}
    (hcore : (coreLink b' hb').carrier =
      ((coreLink b hb).carrier \ boxChart q₀ ε η '' crossBox) ∪ boxChart q₀ ε η '' (C ∩ crossBox))
    (hloc : ∀ i' s',
      (b' i' (s', 0) ∈ boxChart q₀ ε η '' crossBox ∧ twistDensity (b' i') s' = 0) ∨
      ∃ (i : Fin n) (g : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ g s' ∧ deriv g s' ≠ 0 ∧
        ∀ᶠ p in 𝓝 ((s', 0) : ℝ × ℝ), b' i' p = b i (g p.1, e * p.2)) :
    bbTwist b' = bbTwist b := by
  have hsm := (isBandFamily_iff_fderiv.1 hb).1
  refine Skein.KauffmanSphere.bbTwist_eq_of_locally_reparam hb hb'
    (isClosed_image_crossBox hs.pos_fst hs.pos_snd)
    (fun i => (contDiff_twistDensity hb hs.proj i).continuous.intervalIntegrable 0 1)
    (fun x hx => ?_) (fun i s h => hs.twistDensity_eq_zero_of_mem_box h) (fun i' s' h => ?_)
    (fun i' s' h => ?_)
  · rw [← mem_carrier_coreLink (hb := hb'), ← mem_carrier_coreLink (hb := hb), hcore]
    constructor
    · rintro (h | ⟨p, hp, rfl⟩)
      · exact h.1
      · exact absurd (mem_image_of_mem _ hp.2) hx
    · exact fun h => Or.inl ⟨h, hx⟩
  · rcases hloc i' s' with h0 | ⟨i, g, e, he, hg, hg', hev⟩
    · exact h0.2
    · have h1 : b' i' (s', 0) = b i (g s', 0) := by
        simpa using hev.self_of_nhds
      rw [twistDensity_comp (hsm i) he hg hg' hev,
        hs.twistDensity_eq_zero_of_mem_box (h1 ▸ h), mul_zero]
  · rcases hloc i' s' with h0 | h1
    · exact absurd h0.1 h
    · exact h1

end IsStandardCrossing

end KauffmanSphere

end Skein
