/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.WordBranches
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# A window in which a tangle is vertical

A window of the plane of the diagram over which, at the levels of an interval of heights, a
tangle runs vertically inside the plane `y = 0`, and over whose two sides the tangle has no point
at these levels, reads one word at all these levels.

* `TangleB.finite_levelJets_of_snd_ne_zero`: a level has finitely many points in a window, when
  no point of the level lies over the sides of the window and the points of the level in the
  window are regular for the height.
* `TangleB.exists_isLevelWord_of_vertical`: the levels of a vertical window are regular and read
  one word.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The points of a level in a window are finitely many, when no point of the level lies over the
two sides of the window and the points of the level in the window are regular for the height. -/
theorem finite_levelJets_of_snd_ne_zero {T : TangleB a c} {x₀ x₁ z : ℝ}
    (hclear : T.IsClearLevel x₀ x₁ z) (hreg : ∀ j ∈ T.levelJets x₀ x₁ z, j.2.2.2 ≠ 0) :
    (T.levelJets x₀ x₁ z).Finite := by
  have hfin : ∀ κ : Fin a ⊕ Fin c,
      {t ∈ Icc (0 : ℝ) 1 | (T.comp κ t).2.2 = z ∧ (T.comp κ t).1 ∈ Icc x₀ x₁}.Finite := by
    intro κ
    have hcont : Continuous (T.comp κ) := (T.comp_contDiff κ).continuous
    have hclosed : IsClosed
        {t ∈ Icc (0 : ℝ) 1 | (T.comp κ t).2.2 = z ∧ (T.comp κ t).1 ∈ Icc x₀ x₁} :=
      isClosed_Icc.inter ((isClosed_eq hcont.snd.snd continuous_const).inter
        (isClosed_Icc.preimage hcont.fst))
    have hcompact : IsCompact
        {t ∈ Icc (0 : ℝ) 1 | (T.comp κ t).2.2 = z ∧ (T.comp κ t).1 ∈ Icc x₀ x₁} :=
      isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
    refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
    obtain ⟨ht, hz, hx⟩ := ht
    have hj : (T.comp κ t, deriv (T.comp κ) t) ∈ T.jets := T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩
    have hne := hclear _ hj hz
    have hd : (deriv (T.comp κ) t).2.2 ≠ 0 :=
      hreg _ ⟨hj, hz, lt_of_le_of_ne hx.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2 hne.2⟩
    have hder : HasDerivAt (fun τ => (T.comp κ τ).2.2) (deriv (T.comp κ) t).2.2 t := by
      rw [← T.deriv_comp_height κ t]
      exact ((T.contDiff_comp_height κ).differentiable (by simp) t).hasDerivAt
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [hder.eventually_ne (c := z) hd] with s hs hmem
    exact hs hmem.2.1
  refine (finite_iUnion fun κ => (hfin κ).image fun t =>
    (T.comp κ t, deriv (T.comp κ) t)).subset ?_
  rintro j ⟨hj, hz, h0, h1⟩
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
  exact mem_iUnion.2 ⟨κ, t, ⟨ht, hz, h0.le, h1.le⟩, rfl⟩

/-- **A vertical window reads one word.**  Let the tangle, at the levels from `p` to `q` and
inside the window from `x₀` to `x₁`, lie in the plane `y = 0` with vertical velocity, and let no
point of these levels lie over the two sides of the window.  Then all these levels are regular
in the window and read the same word. -/
theorem exists_isLevelWord_of_vertical {T : TangleB a c} {x₀ x₁ p q : ℝ} (hp : 0 ≤ p)
    (hq : q ≤ T.height) (hclear : ∀ z ∈ Icc p q, T.IsClearLevel x₀ x₁ z)
    (hvert : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc p q → x₀ < j.1.1 → j.1.1 < x₁ →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) :
    ∃ l, ∀ z ∈ Icc p q, T.IsLevelWord x₀ x₁ z l := by
  refine exists_isLevelWord_of_forall hp hq fun z hz => ?_
  have hreg : ∀ j ∈ T.levelJets x₀ x₁ z, j.2.2.2 ≠ 0 := by
    rintro j ⟨hj, hjz, h0, h1⟩ hd
    obtain ⟨-, hx, hy⟩ := hvert j hj (hjz ▸ hz) h0 h1
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
    exact T.comp_deriv_ne_zero κ ht (Prod.ext hx (Prod.ext hy hd))
  refine exists_isLevelWord_of_finite (hclear z hz)
    (finite_levelJets_of_snd_ne_zero (hclear z hz) hreg) hreg ?_
  rintro j ⟨hj, hjz, h0, h1⟩ j' ⟨hj', hjz', h0', h1'⟩ hx
  obtain ⟨hy, -, -⟩ := hvert j hj (hjz ▸ hz) h0 h1
  obtain ⟨hy', -, -⟩ := hvert j' hj' (hjz' ▸ hz) h0' h1'
  exact T.jets_ext hj hj' (Prod.ext hx (Prod.ext (hy.trans hy'.symm) (hjz.trans hjz'.symm)))

end TangleB
