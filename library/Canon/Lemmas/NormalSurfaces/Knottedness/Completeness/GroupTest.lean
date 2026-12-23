/-
The test of the classes that receive the group over a layer.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordCases
import Canon.Lemmas.NormalSurfaces.Knottedness.RestJunctions

/-!
# The test of the classes that receive a group

When all groups of a list but leaves are one group received in the bundle, every plate glued into
the bundle is the plate of that group. So the test of a class that receives it is the test of the
base with this one plate.

## Main results

* `PatternedComplex.Pattern.IsLeafList.exists_out_of_side`: the receivers in the bundle.
* `PatternedComplex.Pattern.IsLeafList.hasUsefulReceivers`: the test, by that of the base with the
  plate of the group.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset

variable {C : PatternedComplex} {P : C.Pattern}

/-- A receiver in the bundle is one of the only given group. -/
theorem IsLeafList.exists_out_of_side
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {r : (C.cut P).CapRecord} {rs : List (C.cut P).CapRecord} (hl : IsLeafList hV [r] rs)
    {D : (C.cut P).PlateData} {K : Finset (Fin (C.cut P).size)}
    (hD : D.IsPlateOf K ((C.cut P).receivedPlates rs)) {i : Fin D.sides} {e : Fin (C.cut P).size}
    (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ∃ o ∈ r.out, (C.cut P).glue o = e := by
  obtain ⟨r', hr', o, ho, rfl⟩ := hD.exists_of_side he
  rcases hl.receivers r' hr' with h | ⟨h, -⟩
  · exact absurd hm (h o ho)
  · exact ⟨o, List.mem_singleton.1 h ▸ ho, rfl⟩

open scoped Classical in
/-- **The classes that receive the only given group pass**, when the base with one plate glued
along the chain of that group does. -/
theorem IsLeafList.hasUsefulReceivers
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {r : (C.cut P).CapRecord} {rs : List (C.cut P).CapRecord} (hl : IsLeafList hV [r] rs)
    (hbase : ∀ (D : (C.cut P).PlateData) (e : Fin (r.out.length + (r.lakes : ℕ)) → Fin D.sides),
      D.IsNumbering r e → P.HasBundlePlates D →
      (∀ i u, D.side i = some u →
        u ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
        ∃ o ∈ r.out, (C.cut P).glue o = u) →
      ∀ (W : Finset (Fin ((C.cut P).plated D).size)) (hW : ((C.cut P).plated D).IsUngluable W),
      (∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
        ¬ (d ∈ ((C.cut P).plated D).productDarts
              ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
                (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
            ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
              ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
                (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding))) →
      ∀ x, P.IsParallelGap x → ∀ hxk : cutEquiv P (.seg x) ∈ D.kept,
      (∃ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).productDarts
        (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) →
      ∃ hK : (((C.cut P).plated D).unglue hW).IsProductSet (baseComponent
          (C := ((C.cut P).plated D).unglue hW)
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
          (D.dartNumber (.old ⟨_, hxk⟩))), IsUsefulBase _ _ hK) :
    P.HasUsefulReceivers [r] rs := by
  intro D hD W hW hWspec x hx hxk ⟨r', hr', hrec⟩
  obtain ⟨e, he⟩ := hD.exists_isNumbering (hl.subset (List.mem_singleton.2 rfl))
  obtain rfl := List.mem_singleton.1 hr'
  exact hbase D e he (hl.hasBundlePlates hD) (fun i u hu hm => hl.exists_out_of_side hD hu hm)
    W hW hWspec x hx hxk hrec

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
