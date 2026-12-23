import Canon.Lemmas.StatementNotions.PLManifold.Push

/-!
# Moving a point of a manifold

A point of a connected open set of interior points is taken to every other one by a piecewise-linear
homeomorphism that fixes all points outside of this set.

## Main results

* `PLBlob.exists_homeo_apply_eq`: the homeomorphism.
-/

open Set Filter Topology

noncomputable section

namespace PLBlob

/-- **Moving a point** in a connected open set of interior points by a homeomorphism that fixes all
other points. -/
theorem exists_homeo_apply_eq {k : ℕ} {W : Manifold (k + 1)} {U : Set W} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUW : Disjoint U (range W.incl)) {a b : W} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ e : W.Homeo W, e a = b ∧ ∀ x ∉ U, e x = x := by
  refine hUc.induction₂' (fun a b => ∃ e : W.Homeo W, e a = b ∧ ∀ x ∉ U, e x = x)
    (fun x hx => nhdsWithin_le_nhds ?_) ?_ ha hb
  · filter_upwards [exists_isotopy (disjoint_left.1 hUW hx) (hU.mem_nhds hx)] with y hy
    obtain ⟨H, -, -, h, h'⟩ := hy
    refine ⟨⟨H 1, h, fun x hx => h' 1 x (.inl hx)⟩, (H 1).symm, ?_, fun x hx => ?_⟩
    · rw [← h, PLHomeo.symm_apply_apply]
    · conv_lhs => rw [← h' 1 x (.inl hx), PLHomeo.symm_apply_apply]
  · rintro x y z - - - ⟨e, rfl, he⟩ ⟨e', rfl, he'⟩
    exact ⟨e.trans e', rfl, fun w hw => (congrArg e' (he w hw)).trans (he' w hw)⟩

end PLBlob
