/-
Maps out of two manifolds glued along a part of their boundaries.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Covers
import Canon.Lemmas.StatementNotions.PLUnion.Boundary

/-!
# The glued manifold as a pushout

If `W` is `M` and `M'` glued along `Y`, then `W` is the pushout of `M` and `M'` over `Y` in the
category of piecewise-linear maps.

## Main result

* `PLBlob.GluedAlong.existsUnique_isPL_comp_iff`
-/

open Function

noncomputable section

namespace PLBlob

variable {k : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k}

/-- **The manifold glued from `M` and `M'` along `Y` is their pushout over `Y`**: two
piecewise-linear maps on `M` and `M'` are the restrictions of such a map on it exactly if they agree
on `Y`, and then of one only. -/
theorem GluedAlong.existsUnique_isPL_comp_iff (G : GluedAlong M M' Y W) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set V} {f : M → Q} {f' : M' → Q} (hf : IsPL f)
    (hf' : IsPL f') :
    (∃! g : W → Q, IsPL g ∧ g ∘ G.inl = f ∧ g ∘ G.inr = f') ↔
      ∀ y, f (M.incl (G.left.incl y)) = f' (M'.incl (G.right.incl y)) := by
  refine ⟨fun ⟨g, ⟨_, h, h'⟩, _⟩ y => ?_, fun h => ?_⟩
  · rw [← h, ← h']
    exact congrArg g (G.isCover.apply_eq y)
  · obtain ⟨g, hg, hl, hr⟩ := G.isCover.exists_desc hf hf' h
    refine ⟨g, ⟨hg, funext hl, funext hr⟩, fun g' ⟨_, hl', hr'⟩ => funext fun w => ?_⟩
    rcases G.mem_or_mem w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [(congrFun hl' x).trans (hl x).symm, (congrFun hr' x).trans (hr x).symm]

end PLBlob
