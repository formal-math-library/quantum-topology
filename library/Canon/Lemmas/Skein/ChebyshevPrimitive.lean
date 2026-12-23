/-
The curves of a family that lists the components of a class of multicurves up to isotopy form a
primitive diagram.
-/
import Canon.Lemmas.Skein.ChebyshevFamily
import Canon.Lemmas.Surface.AnnulusIsotopy

/-!
# The primitive diagram of a family of components

Let curves `c j` with integers `l j` list the components of an isotopy class of smooth
multicurves up to isotopy, as in `Canon.Lemmas.Skein.ChebyshevFamily`: the curves are components
of a multicurve of the class, pairwise not isotopic, and every component is isotopic to one of
them.  Then the curves form a smooth primitive diagram: they are pairwise disjoint, bound no
disc, and two of them that cobound a smooth annulus would be isotopic
(`Surface.CoboundSmoothAnnulus.smoothIsotopic`).

## Main results

* `Skein.isSmoothPrimitiveDiagram_iUnion_of_componentTypes`: the union of the curves of a family
  is a smooth primitive diagram.
* `Skein.componentTypes_and_isSmoothPrimitiveDiagram`: the condition on a family together with
  this consequence.
* `Skein.not_coboundSmoothAnnulus_of_componentTypes`: no two curves of a family cobound a smooth
  annulus.
* `Skein.isSmoothPrimitiveDiagram_iUnion_fin_zero`, `Skein.isSmoothPrimitiveDiagram_iUnion_const`:
  the empty family, and a family that repeats one curve.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {k : ℕ} {c : Fin k → Set F} {l : Fin k → ℕ} {α : SmoothMulticurveClass F}

/-- The curves of a family that lists the components of a class up to isotopy form a smooth
primitive diagram. -/
theorem isSmoothPrimitiveDiagram_iUnion_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) :
    IsSmoothPrimitiveDiagram (⋃ j, c j) := by
  have hdisc := fun j => not_boundsSmoothDisk_of_componentTypes h j
  have hdis : Pairwise (Function.onFun Disjoint c) := fun i j hij =>
    disjoint_of_componentTypes h hij
  obtain ⟨C, -, hcomp, hne, -⟩ := h
  exact isSmoothPrimitiveDiagram_iUnion (fun j => ⟨(hcomp j).2, hdisc j⟩) hdis hne

/-- The condition on a family that lists the components of a class up to isotopy, together with
its consequence that the curves of the family form a smooth primitive diagram. -/
theorem componentTypes_and_isSmoothPrimitiveDiagram
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) :
    (∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j) ∧
      IsSmoothPrimitiveDiagram (⋃ j, c j) :=
  ⟨h, isSmoothPrimitiveDiagram_iUnion_of_componentTypes h⟩

/-- No two curves of a family that lists the components of a class up to isotopy cobound a
smooth annulus. -/
theorem not_coboundSmoothAnnulus_of_componentTypes
    (h : ∃ C ∈ α, (∀ j, c j ⊆ C ∧ IsSmoothSimpleClosedCurve (c j)) ∧
      (∀ j j', SmoothIsotopic (c j) (c j') → j = j') ∧
      (∀ S ⊆ C, IsSmoothSimpleClosedCurve S → ∃ j, SmoothIsotopic S (c j)) ∧
      ∀ j, {S | S ⊆ C ∧ IsSmoothSimpleClosedCurve S ∧ SmoothIsotopic S (c j)}.ncard = l j)
    (i j : Fin k) : ¬ CoboundSmoothAnnulus (c i) (c j) := fun hann => by
  obtain ⟨C, -, -, hne, -⟩ := h
  have hij := hne i j hann.smoothIsotopic
  subst hij
  exact not_coboundSmoothAnnulus_self _ hann

/-- The curves of the empty family form the empty primitive diagram. -/
theorem isSmoothPrimitiveDiagram_iUnion_fin_zero (c : Fin 0 → Set F) :
    IsSmoothPrimitiveDiagram (⋃ j, c j) := by
  rw [iUnion_of_empty]
  exact isSmoothPrimitiveDiagram_empty

/-- A family that repeats one curve, a primitive diagram, has that curve as its union. -/
theorem isSmoothPrimitiveDiagram_iUnion_const {k : ℕ} (hk : 0 < k) {S : Set F}
    (hS : IsSmoothPrimitiveDiagram S) : IsSmoothPrimitiveDiagram (⋃ _ : Fin k, S) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [iUnion_const]
  exact hS

end Skein
