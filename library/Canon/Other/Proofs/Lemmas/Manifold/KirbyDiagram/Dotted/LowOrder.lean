import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField

/-!
# The low part of a handle order

The source of a handle order and its saddles of index one form a low system; the points coming
from them are those whose orbit goes below the lower level, and such an orbit either stays below
it, ending in a saddle, or crosses it once.

## Main results

* `Canon.IsHandleOrder.isLowSystem`, `Canon.IsHandleOrder.lowBasin_eq`;
* `Canon.IsHandleOrder.tendsto_saddle_or_existsUnique_level`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.IsHandleOrder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {a b : ℝ} {p q : M} (h : IsHandleOrder f X φ a b)
include h

/-- The smooth field, source and saddles of index one of a handle order form a low system. -/
theorem isLowSystem (hp : IsLinearZero X p 0) :
    IsLowSystem X φ p (Subtype.val : {q // IsLinearZero X q 1} → M) where
  isFlow := h.isFlow
  contMDiff_field := h.isGradientLike.1
  source := hp
  saddle u := u.2
  injective := Subtype.val_injective
  branch u x hne hlim := by
    obtain ⟨p', hp', hlim'⟩ := h.branch_low x u u.2 hne hlim
    rwa [← h.existsUnique_source.unique hp' hp]

/-- The critical points below the lower level are the source and the saddles of index one. -/
theorem eq_source_or_isLinearZero_one (hp : IsLinearZero X p 0)
    (hq : IsCriticalPoint (𝓡 4) f q) (hlt : f q < a) : q = p ∨ IsLinearZero X q 1 := by
  obtain ⟨i, hi⟩ := h.isCriticalPoint_iff.1 hq
  rcases h.index_cases hi with ⟨-, h1⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with rfl | rfl
    exacts [.inl (h.existsUnique_source.unique hi hp), .inr hi]
  · exact absurd hlt hb.1.not_gt
  · exact absurd (hlt.trans h.lt) hb.not_gt

/-- The saddles of index one are finitely many. -/
theorem finite_saddles [T2Space M] [CompactSpace M] : Finite {q // IsLinearZero X q 1} :=
  (h.isMorse.finite_setOf_isCriticalPoint.subset fun _ hq =>
    h.isCriticalPoint_iff.2 ⟨1, hq⟩).to_subtype

variable [T2Space M] [CompactSpace M]

/-- The points coming from the source and the saddles of index one are those whose orbit goes
below the lower level. -/
theorem lowBasin_eq (hp : IsLinearZero X p 0) :
    lowBasin φ p (Subtype.val : {q // IsLinearZero X q 1} → M) =
      {x | ∃ t, f (φ t x) < a} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun ⟨t, ht⟩ => ?_⟩
  · have key : ∀ {c}, Tendsto (fun t => φ t x) atBot (𝓝 c) → f c < a → ∃ t, f (φ t x) < a :=
      fun hc hlt => (((h.isMorse.1.continuous.tendsto _).comp hc).eventually_lt_const hlt).exists
    rcases hx with hx | ⟨u, hx⟩
    exacts [key hx (h.index_low p 0 hp zero_le_one), key hx (h.index_low u 1 u.2 le_rfl)]
  · obtain ⟨c, hc, hlim⟩ := h.isGradientLike.exists_tendsto_atBot h.isFlow h.isMorse x
    have hle : f c ≤ f (φ t x) :=
      (h.isGradientLike.monotone_height h.isFlow h.isMorse.1 x).le_of_tendsto
        ((h.isMorse.1.continuous.tendsto c).comp hlim) t
    rcases h.eq_source_or_isLinearZero_one hp hc (hle.trans_lt ht) with rfl | h1
    exacts [.inl hlim, .inr ⟨⟨c, h1⟩, hlim⟩]

/-- An orbit going below the lower level ends in the source, where it stands, or in a saddle of
index one below the level, or crosses the level exactly once. -/
theorem tendsto_saddle_or_existsUnique_level (hp : IsLinearZero X p 0) {x : M}
    (hx : ∃ t, f (φ t x) < a) :
    x = p ∨ (∀ t, f (φ t x) < a) ∧
        (∃ q, IsLinearZero X q 1 ∧ Tendsto (fun t => φ t x) atTop (𝓝 q)) ∨
      ∃! t, f (φ t x) = a := by
  obtain ⟨t₀, ht₀⟩ := hx
  obtain ⟨c, hc, hlim⟩ := h.isGradientLike.exists_tendsto_atTop h.isFlow h.isMorse x
  have hflim := (h.isMorse.1.continuous.tendsto c).comp hlim
  rcases (h.ne_low hc).lt_or_gt with hlt | hgt
  · have hall : ∀ t, f (φ t x) < a := fun t =>
      ((h.isGradientLike.monotone_height h.isFlow h.isMorse.1 x).ge_of_tendsto hflim t).trans_lt hlt
    rcases h.eq_source_or_isLinearZero_one hp hc hlt with rfl | h1
    · exact .inl (hp.eq_of_tendsto_atTop h.isFlow h.isGradientLike.1 hlim)
    · exact .inr (.inl ⟨hall, c, h1, hlim⟩)
  · have hcrit : ¬IsCriticalPoint (𝓡 4) f x := fun hxc => by
      have : x = c := tendsto_nhds_unique
        (by simp [h.isGradientLike.flow_eq_self h.isFlow hxc]) hlim
      rw [h.isGradientLike.flow_eq_self h.isFlow hxc, this] at ht₀
      exact hgt.not_gt ht₀
    have hmono := h.isGradientLike.strictMono_height h.isFlow h.isMorse.1 hcrit
    obtain ⟨t₁, ht₁⟩ := (hflim.eventually_const_lt hgt).exists
    have hcont : Continuous fun t => f (φ t x) :=
      h.isMorse.1.continuous.comp (h.isFlow.continuous.comp (Continuous.prodMk_left x))
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn (a := t₀) (b := t₁)
      (mem_uIcc.2 (.inl ⟨ht₀.le, ht₁.le⟩))
    exact .inr (.inr ⟨t, ht, fun s hs => hmono.injective (hs.trans ht.symm)⟩)

end Canon.IsHandleOrder

end
