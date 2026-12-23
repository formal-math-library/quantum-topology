/-
Plates glued into the parallelity bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleCensus
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCore
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# Plates at the parallelity bundle

A purge glues each plate either outside the parallelity bundle or into it, along horizontals of
regions that lead out of the bundle. The receivers of one plate may be in several components of the
bundle (at a pinched layer), and then the plate joins these components.

## Main definitions

* `Pattern.HasBundlePlates`: the condition on plate data of a cut.
* `Pattern.plateSetoid`: the gaps of one component of the bundle with the plates.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Finset

variable {C : PatternedComplex} {P : C.Pattern}

/-- Each plate is glued outside the bundle or into it only: with one receiver in the bundle all
are horizontals of it, glued out of the bundle. They may be in several components. -/
def HasBundlePlates (P : C.Pattern) (D : (C.cut P).PlateData) : Prop :=
  ∀ ⦃i : Fin D.sides⦄ ⦃e⦄, D.side i = some e →
    e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
    ∀ ⦃k : Fin D.sides⦄ ⦃e'⦄, D.succ.SameCycle i k → D.side k = some e' →
      (∃ p, e' = cutEquiv P (.along p)) ∧
      e' ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
      (C.cut P).glue e' ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)

/-- The gaps of one component of the bundle with the plates: the gaps of two receivers of one plate
in the bundle are joined as well. -/
def plateSetoid (P : C.Pattern) (D : (C.cut P).PlateData) : Setoid (Place P.count) :=
  Relation.EqvGen.setoid fun x y => P.IsBundleStep x y ∨
    (P.IsParallelGap x ∧ P.IsParallelGap y ∧ ∃ i k e e', D.succ.SameCycle i k ∧
      D.side i = some e ∧ D.side k = some e' ∧
      x = dartGap ((cutEquiv P).symm e) ∧ y = dartGap ((cutEquiv P).symm e'))

variable {D : (C.cut P).PlateData}

/-- The gaps of one component of the bundle are joined. -/
theorem plateSetoid_of_bundleSetoid {x y : Place P.count} (h : P.bundleSetoid x y) :
    P.plateSetoid D x y :=
  h.mono fun _ _ => .inl

/-- The gaps of two receivers in the bundle of one plate are joined. -/
theorem plateSetoid_of_sameCycle {i k : Fin D.sides} {e e' : Fin (C.cut P).size}
    (hik : D.succ.SameCycle i k) (he : D.side i = some e) (hk : D.side k = some e')
    (hx : P.IsParallelGap (dartGap ((cutEquiv P).symm e)))
    (hy : P.IsParallelGap (dartGap ((cutEquiv P).symm e'))) :
    P.plateSetoid D (dartGap ((cutEquiv P).symm e)) (dartGap ((cutEquiv P).symm e')) :=
  .rel _ _ (.inr ⟨hx, hy, i, k, e, e', hik, he, hk, rfl, rfl⟩)

/-- A gap is joined only to parallel ones, or to itself. -/
theorem plateSetoid_eq_or {x y : Place P.count} (h : P.plateSetoid D x y) :
    x = y ∨ (P.IsParallelGap x ∧ P.IsParallelGap y) := by
  induction h with
  | rel x y h => exact .inr (h.elim (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩)
  | refl x => exact .inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm And.symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      exacts [.inr h₁, .inr ⟨h₁.1, h₂.2⟩]

/-- The joined gaps of a parallel gap are parallel. -/
theorem isParallelGap_of_plateSetoid {x y : Place P.count} (hx : P.IsParallelGap x)
    (h : P.plateSetoid D x y) : P.IsParallelGap y := by
  rcases plateSetoid_eq_or h with rfl | h
  exacts [hx, h.2]

open scoped Classical in
/-- The gaps joined to a parallel one are closed in the bundle. -/
theorem isBundleClosed_plateClass {x : Place P.count} (hx : P.IsParallelGap x) :
    P.IsBundleClosed (univ.filter fun y => P.plateSetoid D x y) :=
  ⟨fun _ hz => isParallelGap_of_plateSetoid hx (mem_filter.1 hz).2, fun _ hz _ hw =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans _ _ _ (.rel _ _ (.inl hw))⟩⟩

namespace HasBundlePlates

/-- All receivers of a plate that is glued into the bundle are in it. -/
theorem mem_productDarts (h : P.HasBundlePlates D) {i k : Fin D.sides}
    {e e' : Fin (C.cut P).size} (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hik : D.succ.SameCycle i k) (hk : D.side k = some e') :
    e' ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
  (h he hm hik hk).2.1

/-- The gaps of all receivers of such a plate are joined. -/
theorem plateSetoid_gap (h : P.HasBundlePlates D) {i k : Fin D.sides}
    {e e' : Fin (C.cut P).size} (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hik : D.succ.SameCycle i k) (hk : D.side k = some e') :
    P.plateSetoid D (dartGap ((cutEquiv P).symm e)) (dartGap ((cutEquiv P).symm e')) := by
  have hm' := h.mem_productDarts he hm hik hk
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps] at hm hm'
  exact plateSetoid_of_sameCycle hik he hk hm hm'

/-- A receiver in the bundle is a horizontal glued out of it. -/
theorem receiver (h : P.HasBundlePlates D) {i : Fin D.sides} {e : Fin (C.cut P).size}
    (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (∃ p, e = cutEquiv P (.along p)) ∧
      (C.cut P).glue e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
  ⟨(h he hm (Equiv.Perm.SameCycle.refl _ _) he).1,
    (h he hm (Equiv.Perm.SameCycle.refl _ _) he).2.2⟩

end HasBundlePlates

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
