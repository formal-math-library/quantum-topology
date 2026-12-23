/-
The module of states of a marked surface and state sums on curve diagrams.
-/
import Canon.MarkedSurface.Skein
import Canon.Lemmas.MarkedSurface.Isotopy
import Mathlib.Data.Finsupp.Single

/-!
# State sums on curve diagrams

The module of states of a marked surface `(S, M)` is the free `ℤ`-module on the ambient isotopy
classes of the irreducible diagrams.  A state sum is a function on subsets with values in this
module which satisfies the linear relations of the skein algebra on curve diagrams (isotopy, the
resolution of a crossing, the removal of a loop that bounds a disc with no or with one marked
point, the vanishing on monogons) and sends every irreducible diagram to its own class.

## Main definitions

* `MarkedSurface.IrrClass M`, `MarkedSurface.IrrClass.mk M h`: the ambient isotopy classes of
  irreducible diagrams.
* `MarkedSurface.StateModule M`: the free `ℤ`-module on these classes.
* `MarkedSurface.StateModule.of M h`: the basis vector of an irreducible diagram.
* `MarkedSurface.IsStateSum M N`: the function `N` is a state sum.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The ambient isotopy classes of the irreducible diagrams on the marked surface `(S, M)`. -/
def IrrClass (M : Set S) : Type _ :=
  Quot fun K K' : {K : Set S // IsIrreducible M K} => AmbientIsotopic M (K : Set S) K'

/-- The ambient isotopy class of an irreducible diagram. -/
def IrrClass.mk (M : Set S) {K : Set S} (h : IsIrreducible M K) : IrrClass M :=
  Quot.mk _ ⟨K, h⟩

/-- Two irreducible diagrams have the same class exactly when they are ambient isotopic. -/
theorem IrrClass.mk_eq_mk_iff {M K K' : Set S} (h : IsIrreducible M K)
    (h' : IsIrreducible M K') :
    IrrClass.mk M h = IrrClass.mk M h' ↔ AmbientIsotopic M K K' := by
  have hequiv : Equivalence fun K K' : {K : Set S // IsIrreducible M K} =>
      AmbientIsotopic M (K : Set S) K' :=
    ⟨fun K => exists_isotopy_refl M K, fun h => exists_isotopy_symm h,
      fun h h' => exists_isotopy_trans h h'⟩
  exact ⟨fun e => (hequiv.quot_mk_eq_iff _ _).mp e, fun e => Quot.sound e⟩

/-- Every class is the class of an irreducible diagram. -/
theorem IrrClass.exists_eq_mk {M : Set S} (c : IrrClass M) :
    ∃ (K : Set S) (h : IsIrreducible M K), c = IrrClass.mk M h := by
  obtain ⟨⟨K, h⟩, rfl⟩ := Quot.exists_rep c
  exact ⟨K, h, rfl⟩

/-- The module of states of the marked surface `(S, M)`: the free `ℤ`-module on the ambient
isotopy classes of the irreducible diagrams. -/
abbrev StateModule (M : Set S) : Type _ :=
  IrrClass M →₀ ℤ

/-- The basis vector of the module of states given by an irreducible diagram. -/
noncomputable def StateModule.of (M : Set S) {K : Set S} (h : IsIrreducible M K) :
    StateModule M :=
  Finsupp.single (IrrClass.mk M h) 1

/-- Two irreducible diagrams give the same basis vector of the module of states exactly when
they are ambient isotopic. -/
theorem StateModule.of_eq_of_iff {M K K' : Set S} (h : IsIrreducible M K)
    (h' : IsIrreducible M K') :
    StateModule.of M h = StateModule.of M h' ↔ AmbientIsotopic M K K' := by
  unfold StateModule.of
  rw [Finsupp.single_left_inj one_ne_zero, IrrClass.mk_eq_mk_iff]

/-- The function `N` on subsets of `S`, with values in the module of states of `(S, M)`, is a
*state sum*: on curve diagrams it is invariant under ambient isotopy, it is additive over the two
resolutions of a crossing, it is multiplied by `-2` when a loop that bounds a disc without marked
points and off the rest of the diagram is added, by `2` when such a loop bounds a disc with
exactly one marked point, it vanishes on diagrams with a monogon, and its value on an
irreducible diagram is the basis vector of that diagram. -/
structure IsStateSum (M : Set S) (N : Set S → StateModule M) : Prop where
  /-- Invariance under ambient isotopy. -/
  isotopy : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → AmbientIsotopic M K K' →
    N K = N K'
  /-- Relation (C): a crossing is the sum of its two resolutions. -/
  resolution : ∀ K K₁ K₂ p, IsCurveDiagram M K → IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
    IsResolution M K p K₁ K₂ → N K = N K₁ + N K₂
  /-- Relation (U): a loop bounding a disc without marked points is `-2`. -/
  loop : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' ∅ →
    N K = (-2 : ℤ) • N K'
  /-- Relation (P): a loop bounding a disc with exactly one marked point is `2`. -/
  puncture : ∀ K K' p, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' {p} →
    N K = (2 : ℤ) • N K'
  /-- Relation (M): a diagram with a monogon is `0`. -/
  monogon : ∀ K, IsCurveDiagram M K → HasMonogon M K → N K = 0
  /-- An irreducible diagram is its own state. -/
  irreducible : ∀ K (h : IsIrreducible M K), N K = StateModule.of M h

end MarkedSurface
