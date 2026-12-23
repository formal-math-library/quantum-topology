/-
The universal weight system of a metrized Lie superalgebra.
-/
import Canon.LieSuper.Koszul
import Canon.LieSuper.SuperCenter
import Canon.LieSuper.Metrized
import Canon.Lemmas.LieSuper.WordWeight
import Canon.ChordDiagram.Circles
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The universal weight system of a metrized Lie superalgebra

Kontsevich's construction assigns to a chord diagram on the circle an element of the universal
enveloping algebra of a metrized Lie algebra: the chords carry the Casimir tensor of the form, and
its legs are multiplied in the order in which they are met along the circle. For a metrized Lie
superalgebra the legs are reordered with the Koszul sign rule.

## Main definitions

* `LieSuper.universalWeightSystem g B h`: the universal weight system of the metrized Lie
  superalgebra `(g, B)`, a function on chord diagrams with values in the supercentre of the
  universal enveloping superalgebra.
* `LieSuper.universalWeightSystem.stateSum`: the signed state sum of a word in the universal
  enveloping superalgebra.
* `LieSuper.universalWeightSystem.homogeneousBasis`: a homogeneous basis of a finite-dimensional
  Lie superalgebra.
* `LieSuper.universalWeightSystem.codeWeight`: the state sum of a word of natural numbers over
  the homogeneous basis and its dual basis for a non-degenerate form.

## Main statements

* `LieSuper.universalWeightSystem.codeWeight_mem_superCenter`: the state sum of a word in which
  every letter occurs twice is supercentral. The proof is in `Canon.Lemmas.LieSuper.WordWeight`.
-/

namespace LieSuper

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The signed state sum of a word `w` in the universal enveloping superalgebra of `g`, for two
families of vectors `x`, `y` of `g` indexed by `J` with degrees `par`: the sum over all labellings
`ℓ` of the letters of the alphabet by `J` of the ordered product along `w` of the images of
`x (ℓ a)` at the first and `y (ℓ a)` at the last occurrence of each letter `a`, with the Koszul
sign of the word whose letters have the degrees of their labels. -/
noncomputable def universalWeightSystem.stateSum (g : LieSuperalgebraB R L) {J : Type*} [Fintype J] (x y : J → L)
    (par : J → ZMod 2) {α : Type*} [Fintype α] [LinearOrder α] (w : List α) :
    UniversalEnveloping g :=
  ∑ ℓ : α → J, sign R (koszul (w.map fun a => (a, par (ℓ a)))) •
    wordProd (fun a => UniversalEnveloping.ι g (x (ℓ a)))
      (fun a => UniversalEnveloping.ι g (y (ℓ a))) w

variable {K : Type*} [Field K] [Module K L] [FiniteDimensional K L]

/-- A homogeneous basis of a finite-dimensional Lie superalgebra: a basis of the even part
together with a basis of the odd part. The vector with index `⟨i, k⟩` has degree `i`. -/
noncomputable def universalWeightSystem.homogeneousBasis (g : LieSuperalgebraB K L) :
    Module.Basis (Σ i : ZMod 2, Module.Free.ChooseBasisIndex K (g.part i)) K L :=
  g.isInternal_part.collectedBasis fun i => Module.Free.chooseBasis K (g.part i)

/-- The weight of a word of natural numbers for a finite-dimensional Lie superalgebra with a
non-degenerate form `B`: the signed state sum of the word over the homogeneous basis `e` and the
dual basis `e*` with `B (e* i) (e j) = 1` for `i = j` and `0` otherwise, the letters that occur
in the word being the alphabet. -/
noncomputable def universalWeightSystem.codeWeight (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (w : List ℕ) : UniversalEnveloping g :=
  stateSum g (homogeneousBasis g) (B.dualBasis hB (homogeneousBasis g)) Sigma.fst w.attach

/-- The weight of a word in which every letter occurs twice is supercentral, when the form is
even, supersymmetric, invariant and non-degenerate. -/
theorem universalWeightSystem.codeWeight_mem_superCenter (g : LieSuperalgebraB K L) {B : LinearMap.BilinForm K L}
    (h : g.IsMetrized B) (w : List ℕ) (hw : ∀ a ∈ w, w.count a = 2) :
    codeWeight g B h.nondegenerate w ∈ superCenter (UniversalEnveloping.part g) :=
  wordSum_mem_superCenter g h (homogeneousBasis g)
    (fun i => DirectSum.IsInternal.collectedBasis_mem _ _ i) w.attach
    fun a => by convert (List.count_attach (l := w) (a := a)).trans (hw a.1 a.2)

/-- The **universal weight system** `φ_g` of a finite-dimensional metrized Lie superalgebra `g`
with form `B` over a field of characteristic zero, a function on the chord diagrams on one circle
with values in the supercentre of the universal enveloping superalgebra `U(g)`.

Take a homogeneous basis `e_i` of `g` and the dual basis `e_i^*` for the form, so that
`B (e_i^*) (e_j)` is `1` for `i = j` and `0` otherwise. A base point on the circle orders the end
points of the chords. Give every chord an index `i`, put `e_i` at its first end point and `e_i^*`
at its second end point, and multiply these elements in `U(g)` in the order of the circle; give the
product the sign of the rearrangement of the odd factors from the order chord by chord into the
order of the circle, each exchange of two odd neighbours counting `-1` (no sign if `g` is a Lie
algebra). The value of `φ_g` at the diagram is the sum of these signed products over all ways of
giving indices to the chords.

See more: cdm-vassiliev-book p.170
See more: cdm-vassiliev-book p.198
See more: cdm-vassiliev-book p.199
Convention: left dual basis, the choice for which the chord tensor is invariant when there are odd elements; a Gauss code of the diagram (base point, names of the chords) and a homogeneous basis are chosen, and the value does not depend on them. -/
noncomputable def universalWeightSystem [CharZero K] (g : LieSuperalgebraB K L)
    (B : LinearMap.BilinForm K L) (h : g.IsMetrized B) (D : ChordDiagram.OnCircles 1) :
    superCenter (UniversalEnveloping.part g) :=
  ⟨universalWeightSystem.codeWeight g B h.nondegenerate (Classical.choose D.2 0),
    universalWeightSystem.codeWeight_mem_superCenter g h _ fun a ha => by
      simpa using (Classical.choose_spec D.2).1 0 a ha⟩

end LieSuper
