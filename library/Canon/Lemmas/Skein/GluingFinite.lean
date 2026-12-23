/-
Finiteness of the sets of stated tangles that glue to a given stated tangle.
-/
import Canon.Skein.TangleGluing
import Canon.Lemmas.Skein.StripGluing

/-!
# Finitely many stated tangles glue to a given one

With finitely many labels, the pairs of stated tangles that glue to a given stated tangle, and the
stated tangles that glue to themselves into a given one, are finitely many: the bands of the
pieces are determined by the glued tangle, and a set of bands carries finitely many states
(`Skein.StatedTangle.finite_setOf_fst_eq`).  Hence a sum over the compatible states of the pieces
of a glued tangle, as in the State Sum Formula of Bonahon and Wong, is a finite sum.

## Main results

* `Skein.StatedTangle.finite_setOf_isGluing`: finitely many pairs glue to a given stated tangle.
* `Skein.StatedTangle.finite_setOf_isSelfGluing`: finitely many stated tangles glue to
  themselves into a given stated tangle.
-/

open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  {L : Type*}

/-- If the labels are finitely many, only finitely many pairs of stated tangles glue to a given
stated tangle: their bands are the preimages of its bands, and a set of bands carries finitely
many states. -/
theorem StatedTangle.finite_setOf_isGluing [Finite L] (j₁ : S₁ → S) (j₂ : S₂ → S)
    (T : StatedTangle I (I.boundary S) L) :
    {q : StatedTangle I (I.boundary S₁) L × StatedTangle I (I.boundary S₂) L |
      StatedTangle.IsGluing j₁ j₂ T q.1 q.2}.Finite := by
  refine ((StatedTangle.finite_setOf_fst_eq (Prod.map j₁ id ⁻¹' T.1.1)).prod
    (StatedTangle.finite_setOf_fst_eq (Prod.map j₂ id ⁻¹' T.1.1))).subset ?_
  rintro ⟨q₁, q₂⟩ h
  exact ⟨h.2.1, h.2.2.1⟩

/-- If the labels are finitely many, only finitely many stated tangles glue to themselves into a
given stated tangle: their bands are the preimage of its bands. -/
theorem StatedTangle.finite_setOf_isSelfGluing [Finite L] (j : S₁ → S)
    (T : StatedTangle I (I.boundary S) L) :
    {q : StatedTangle I (I.boundary S₁) L | StatedTangle.IsSelfGluing j T q}.Finite :=
  (StatedTangle.finite_setOf_fst_eq (Prod.map j id ⁻¹' T.1.1)).subset fun _ h => h.2.1

end Skein
