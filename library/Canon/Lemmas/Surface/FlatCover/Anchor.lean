/-
A deck transformation is long, anchored or fixes a cusp.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Separated
import Canon.Lemmas.Surface.FlatCover.Anchor.Unseparated

/-!
# Long segments, anchors and cusps

In an irreducible structure there is a length such that below it every deck transformation
other than the identity is horizontally long, has a vertical anchor, or fixes a cusp: if it
separates a horizontal leaf it is long or anchored at the turn along that leaf, and otherwise it
fixes a special point, which is not singular as the action is free.

* `Surface.FlatCover.eq_one_of_fixes`: only the identity fixes a singular point.
* `Surface.FlatCover.exists_anchor_threshold`: the trichotomy.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- A deck transformation fixing a singular point is the identity. -/
theorem eq_one_of_fixes {γ : G} {q : D.Special} {x : X} (hq : D.point q = some x)
    (h : D.Fixes γ q) : γ = 1 := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨q', s', -, hp, hq'⟩ := D.smul_quarter γ q
  have hz : ((D.radius / 2 : ℝ) : ℂ) ∈ quarterDisc D.radius :=
    ofReal_mem_quarterDisc ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
  obtain ⟨rfl, -⟩ := quarter_eq_quarter hz hz ((hs 0 _ hz).symm.trans (hq' 0 _ hz))
  rw [hq, Option.map_some, Option.some_inj] at hp
  obtain ⟨U, hU, hfree⟩ := D.exists_nhds_disjoint x
  exact hfree γ ⟨x, ⟨x, mem_of_mem_nhds hU, hp.symm⟩, mem_of_mem_nhds hU⟩

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [ContinuousConstSMul G X]

/-- **Long, anchored or cuspidal.** Below some length every deck transformation other than the
identity is horizontally long, is anchored or fixes a cusp. -/
theorem exists_anchor_threshold (P : D.IsIrreducible)
    (htf : ∀ γ : G, γ ≠ 1 → ¬ IsOfFinOrder γ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ γ : G, γ ≠ 1 →
      D.HLong γ ε ∨ D.VAnchor γ ε ∨ ∃ q, D.point q = none ∧ D.Fixes γ q := by
  obtain ⟨ρ₀, hρ₀, hsquare⟩ := D.exists_square
  refine ⟨min (ρ₀ / 4) (D.radius / 24), lt_min (by linarith) (by linarith [D.radius_pos]),
    fun ε hε γ hγ => ?_⟩
  have hr : 24 * ε ≤ D.radius := by linarith [hε.2.trans (min_le_right _ _)]
  by_cases hsep : ∃ l, D.IsHSeg l univ ∧ Separates γ (range l)
  · obtain ⟨l, hl, hs⟩ := hsep
    have hsq : ∀ x, D.OutsideStars (8 * ε) x → ∃ f : ℂ → X, f 0 = x ∧
        IsNatural D.charts f {z | |z.re| < 4 * ε ∧ |z.im| < 4 * ε} := fun x hx => by
      obtain ⟨f, hf0, hf, -⟩ := hsquare (4 * ε)
        ⟨by linarith [hε.1], by linarith [hε.2.trans (min_le_left _ _)]⟩ x hx.1
        fun q k z hz => hx.2 q k z (quarterDisc_mono (by linarith) hz)
      exact ⟨f, hf0, hf⟩
    exact (hLong_or_vAnchor_of_separates P hl (htf γ hγ) hs hε.1 hr hsq).imp_right Or.inl
  · obtain ⟨q, hq⟩ := exists_fixes_of_not_separates
      (fun l hl hs => hsep ⟨l, hl, hs⟩) P (htf γ hγ)
    cases hp : D.point q with
    | none => exact Or.inr (Or.inr ⟨q, hp, hq⟩)
    | some x => exact absurd (eq_one_of_fixes hp hq) hγ

end Surface.FlatCover
