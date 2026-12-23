/-
Seifert invariants read on tori oriented from the outside.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.SeifertInvariants.Neg
import Canon.Lemmas.Manifold3.SeifertInvariants.OuterPair

/-!
# Seifert invariants and tori oriented from the outside

To orient the boundary tori of the fibred tubes as the boundary of the outside is to reverse the
orientation of the manifold.

* `Manifold3.SeifertFibration.HasOuterInvariants`: the invariants with the tori oriented so.
* `Manifold3.SeifertFibration.hasOuterInvariants_neg_iff`: the comparison.
-/

open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The tuple `I` is a Seifert invariant of the fibration `S` when each torus is oriented as the
boundary of the outside of its tube. -/
def HasOuterInvariants (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
    (I : SeifertSymbol) : Prop :=
  (if I.orientableBase then Surface.IsOfType (Quotient S.fibres) I.genus 0 0
    else Surface.IsNonorientableOfGenus (Quotient S.fibres) I.genus) ∧
  ∃ (r : ℕ) (V : Fin (r + 1) → S.FibredTube) (σ : Set M) (β : Fin (r + 1) → ℤ),
    S.IsTubeSystem V ∧ (∀ i, (V i).IsPositive o) ∧ S.IsSectionOff V σ ∧
      (∀ i, (V i).HasOuterPair σ (β i)) ∧ I.b = β 0 ∧
      I.pairs = Finset.univ.val.map fun i : Fin r => ((V i.succ).α, β i.succ)

/-- **Tori oriented from the outside** give the invariants of the reversed orientation. -/
theorem hasOuterInvariants_neg_iff {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
    {I : SeifertSymbol} : S.HasOuterInvariants (-o) I ↔ S.HasInvariants o I := by
  constructor
  · rintro ⟨hB, r, V, σ, β, hV, hpos, hσ, hβ, hb, hp⟩
    refine ⟨hB, r, fun i => (V i).mirror, σ, β, hV.mirror, fun i => ?_,
      isSectionOff_mirror_iff.2 hσ, fun i => ?_, hb, hp⟩
    · exact o.neg_neg ▸ (V i).isPositive_mirror_iff.2 (hpos i)
    · exact neg_neg (β i) ▸ (FibredTube.hasOuterPair_iff.1 (hβ i)).mirror
  · intro h
    obtain ⟨r, V, σ, β, hV, hpos, hσ, hβ, hb, hp⟩ := h.exists_mirror
    exact ⟨h.1, r, V, σ, β, hV, hpos, hσ, fun i => FibredTube.hasOuterPair_iff.2 (hβ i), hb, hp⟩

end Manifold3.SeifertFibration
