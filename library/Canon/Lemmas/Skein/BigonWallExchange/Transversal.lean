/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.Transversal

/-!
# The transversal through a point of a core of a germ

The cores of a germ of a tangle of the thickened strip are embedded and pairwise disjoint, and
its closed components have the period `1`.  So a point of a core lies on one band only, at one
parameter of its core up to the period, and there is one transversal through it: two
transversals of the germ (`Skein.Bigon.IsTransversal`) with the same point on the cores agree on
the segment `[-1/2, 1/2]` on which transversals are compared.

## Main statement

* `Skein.Bigon.IsTangleGerm.isTransversal_eqOn`: two transversals of a germ through one point of
  a core are the same on `[-1/2, 1/2]`.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The transversal through a point of a core.**  Two transversals of a germ of a tangle
through one point of a core are the same on `[-1/2, 1/2]`. -/
theorem IsTangleGerm.isTransversal_eqOn
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    {f f' : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hf : IsTransversal c a f)
    (hf' : IsTransversal c a f') (h : f 0 = f' 0) :
    ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = f' t := by
  intro t ht
  obtain ⟨k, s, hs, hk⟩ := hf
  obtain ⟨k', s', hs', hk'⟩ := hf'
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hcore : Sum.elim c a k (s, 0) = Sum.elim c a k' (s', 0) := by
    rw [hk 0 h0, hk' 0 h0, h]
  rw [← hk t ht, ← hk' t ht]
  rcases k with i | j <;> rcases k' with i' | j'
  · -- two parameters of closed cores: the same component, up to the period
    obtain ⟨rfl, z, rfl⟩ := hg.closed.2.2.2.1 i i' s s' hcore
    exact (apply_add_int_of_periodic (hg.closed.2.1 i) z s t).symm
  · exact absurd hcore (hg.closed_ne_arc i s j' s' hs')
  · exact absurd hcore.symm (hg.closed_ne_arc i' s' j s hs)
  · -- two parameters of arcs: the same arc, the same parameter
    obtain ⟨rfl, rfl⟩ := hg.arc_injective j j' s hs s' hs' hcore
    rfl

end Skein.Bigon
