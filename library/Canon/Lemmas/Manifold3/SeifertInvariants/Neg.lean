/-
Seifert invariants of a manifold with the reversed orientation.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.MirrorTube
import Canon.Manifold3.SeifertInvariants

/-!
# Seifert invariants and the orientation

* `Manifold3.SeifertFibration.HasInvariants.exists_mirror`: invariants read from tubes that are
  positive for the reversed orientation.
* `Manifold3.SeifertFibration.HasInvariants.neg`: the invariants for the reversed orientation.
-/

open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {I : SeifertSymbol}

/-- Seifert invariants are the negatives of the integers of tubes that are positive for the
reversed orientation. -/
theorem HasInvariants.exists_mirror (h : S.HasInvariants o I) :
    ∃ (r : ℕ) (V : Fin (r + 1) → S.FibredTube) (σ : Set M) (β : Fin (r + 1) → ℤ),
      S.IsTubeSystem V ∧ (∀ i, (V i).IsPositive (-o)) ∧ S.IsSectionOff V σ ∧
        (∀ i, (V i).HasBoundaryPair σ (-β i)) ∧ I.b = β 0 ∧
        I.pairs = Finset.univ.val.map fun i : Fin r => ((V i.succ).α, β i.succ) := by
  obtain ⟨-, r, V, σ, β, hV, hpos, hσ, hβ, hb, hp⟩ := h
  exact ⟨r, fun i => (V i).mirror, σ, β, hV.mirror, fun i => (V i).isPositive_mirror_iff.2 (hpos i),
    isSectionOff_mirror_iff.2 hσ, fun i => (hβ i).mirror, hb, hp⟩

/-- **Reversing the orientation** of the manifold changes the sign of `b` and of every `β`. -/
theorem HasInvariants.neg (h : S.HasInvariants o I) : S.HasInvariants (-o)
    ⟨-I.b, I.orientableBase, I.genus, I.pairs.map fun x => (x.1, -x.2)⟩ := by
  obtain ⟨r, V, σ, β, hV, hpos, hσ, hβ, hb, hp⟩ := h.exists_mirror
  refine ⟨h.1, r, V, σ, fun i => -β i, hV, hpos, hσ, hβ, congrArg Neg.neg hb, ?_⟩
  simp only [hp, Multiset.map_map, Function.comp_def]

end Manifold3.SeifertFibration
