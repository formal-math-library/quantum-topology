import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarRoots
import Canon.Published3.Topology.SimplePath

/-!
# Simple paths in the plane: two versions that agree

The proofs on planar drawings use paths `γ : ℝ → ℂ` of which only the values on `[0, 1]` count, and
the property `Canon.StringNet.PlanarWords.IsArc` that such a path is continuous and meets itself at
most at its two ends. This says that its restriction to `[0, 1]` is an official simple path.
-/

open Set
open scoped unitInterval

namespace Published3.Links.SimplePath

/-- **Simple paths agree**: a path has the property of the proofs exactly when its restriction to
`[0, 1]` is continuous and a simple path in the official sense. -/
theorem isArc_iff (γ : ℝ → ℂ) :
    Canon.StringNet.PlanarWords.IsArc γ ↔ ∃ γ' : C(I, ℂ), (∀ t : I, γ' t = γ t) ∧
      IsSimplePath γ' := by
  constructor
  · intro h
    refine ⟨⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 h.continuousOn⟩, fun _ => rfl,
      fun s t hst e => ?_⟩
    by_contra hor
    refine h.ne s t s.2.1 hst t.2.2 ?_ e
    rcases not_and_or.1 hor with h0 | h1
    · exact .inl (unitInterval.pos_iff_ne_zero.2 h0)
    · exact .inr (unitInterval.lt_one_iff_ne_one.2 h1)
  · rintro ⟨γ', he, h⟩
    refine ⟨continuousOn_iff_continuous_domRestrict.2 (γ'.continuous.congr he),
      fun s t hs hst ht hor e => ?_⟩
    obtain ⟨h0, h1⟩ := h ⟨s, hs, hst.le.trans ht⟩ ⟨t, hs.trans hst.le, ht⟩ hst (by rwa [he, he])
    rcases hor with h2 | h2
    · exact h2.ne' (congrArg Subtype.val h0)
    · exact h2.ne (congrArg Subtype.val h1)

end Published3.Links.SimplePath
