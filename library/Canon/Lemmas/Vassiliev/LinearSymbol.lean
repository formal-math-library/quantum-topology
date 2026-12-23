/-
The symbol of a Vassiliev invariant of knots with values in a module, as a linear map.
-/
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.Universal
import Canon.ChordDiagram.DiagramClass
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The symbol of a module-valued Vassiliev invariant is linear on unframed chord diagrams

Let `u` be a Vassiliev invariant of knots of order at most `d` with values in a module `G` over a
commutative ring `R`, and let `s` be its symbol in order `d`, a function on the chord diagrams
with `d` chords.

* `Vassiliev.fourTerm_sup_oneTerm_le_ker_of_isSymbol`: the linear extension of `s` to the free
  module on the chord diagrams vanishes on the four-term and on the one-term relations.  The
  four-term relations are known for invariants with values in a commutative ring; the module `G`
  is the ideal of square zero of the ring `R ⊕ G`, and there the relation for `u` is read off.
* `Vassiliev.linearSymbol`: the linear map from the space of unframed chord diagrams of order `d`
  to `G` that `s` induces, with `Vassiliev.linearSymbol_unframedClass`: the class of a diagram
  `D` goes to `s D`.
* `Vassiliev.exists_linearMap_isSymbolAt`: every Vassiliev invariant of order at most `d` with
  values in `G` has such a linear map.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot ChordDiagram

variable {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G] {d : ℕ}

/-- A function on the chord diagrams with `d` chords with values in a module, extended to the
chord diagrams of all orders by the value zero. -/
def extendZero (s : {D : OnCircles 1 // D.order = d} → G) (D : OnCircles 1) : G :=
  if h : D.order = d then s ⟨D, h⟩ else 0

/-- The value of `Vassiliev.extendZero` at a diagram with `d` chords. -/
theorem extendZero_apply (s : {D : OnCircles 1 // D.order = d} → G)
    (D : {D : OnCircles 1 // D.order = d}) : extendZero s D.1 = s D := by
  unfold extendZero
  rw [dif_pos D.2]

/-- A linear map applied to the extension by zero is the extension by zero of the composite. -/
theorem map_extendZero {G' : Type*} [AddCommGroup G'] [Module R G'] (j : G →ₗ[R] G')
    (s : {D : OnCircles 1 // D.order = d} → G) (D : OnCircles 1) :
    j (extendZero s D) = extendZero (fun D => j (s D)) D := by
  unfold extendZero
  split_ifs
  · rfl
  · exact map_zero j

/-- The linear extension of the symbol in order `d` of a Vassiliev invariant of knots of order at
most `d` with values in a module vanishes on the four-term and on the one-term relations. -/
theorem fourTerm_sup_oneTerm_le_ker_of_isSymbol
    {u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → G}
    (hu : Link.IsVassilievOfOrderLE d u) {s : {D : OnCircles 1 // D.order = d} → G}
    (hs : IsSymbol d u s) :
    fourTerm R 1 ⊔ oneTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R (extendZero s)) := by
  have hs' : s = braidSymbol d (braidVal u) := isSymbol_unique hs (isSymbol_braidSymbol hu)
  let _ : Module Rᵐᵒᵖ G := Module.compHom G ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R G := ⟨fun _ _ => rfl⟩
  let ι : G →+ TrivSqZeroExt R G := (TrivSqZeroExt.inrHom R G).toAddMonoidHom
  have hu' : Link.IsVassilievOfOrderLE d fun K => ι (u K) := isVassilievOfOrderLE_map hu ι
  have hmem := braidSymbol_mem_unframedWeightSystem (R := TrivSqZeroExt R G) hu'
  have hsym : braidSymbol d (braidVal fun K => ι (u K)) = fun D => ι (s D) :=
    isSymbol_unique (isSymbol_braidSymbol hu') (isSymbol_map hs ι)
  have key : ∀ D, extendByZero (TrivSqZeroExt R G) d (fun D => ι (s D)) D
      = ι (extendZero s D) := by
    intro D
    unfold extendByZero extendZero
    split_ifs
    · rfl
    · exact (map_zero ι).symm
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩
    have h4 := hmem.1 _ (Submodule.subset_span
      ⟨w, a, b, c₁, c₂, i₁, i₂, k₁, k₂, k₃, k₄, h₁, h₂, hne, rfl⟩)
    rw [hsym] at h4
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul] at h4
    rw [key, key, key, key, ← map_sub, ← map_add, ← map_sub] at h4
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    exact TrivSqZeroExt.inr_injective (h4.trans (map_zero ι).symm)
  · rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
    unfold extendZero
    split_ifs with h
    · rw [hs']
      exact braidSymbol_eq_zero_of_hasIsolatedChord hu ⟨D, h⟩ hD
    · rfl

/-- The linear map from the space of unframed chord diagrams of order `d` to a module that a
function on the chord diagrams with `d` chords induces, when the linear extension of the function
vanishes on the four-term and on the one-term relations. -/
def linearSymbol (s : {D : OnCircles 1 // D.order = d} → G)
    (h : fourTerm R 1 ⊔ oneTerm R 1 ≤
      LinearMap.ker (Finsupp.linearCombination R (extendZero s))) :
    ReducedSpace.degree R 1 d →ₗ[R] G :=
  ((fourTerm R 1 ⊔ oneTerm R 1).liftQ (Finsupp.linearCombination R (extendZero s)) h).domRestrict
    (ReducedSpace.degree R 1 d)

/-- The induced linear map sends the class of a chord diagram to the value of the function. -/
theorem linearSymbol_unframedClass (s : {D : OnCircles 1 // D.order = d} → G)
    (h : fourTerm R 1 ⊔ oneTerm R 1 ≤
      LinearMap.ker (Finsupp.linearCombination R (extendZero s)))
    (D : {D : OnCircles 1 // D.order = d}) :
    linearSymbol s h (unframedClass R d D) = s D := by
  change Finsupp.linearCombination R (extendZero s) (Finsupp.single D.1 1) = s D
  rw [Finsupp.linearCombination_single, one_smul, extendZero_apply]

/-- A Vassiliev invariant of knots of order at most `d` with values in a module over `R` has a
linear symbol: a linear map on the space of unframed chord diagrams of order `d` that takes at
the class of every chord diagram the value of the symbol of the invariant. -/
theorem exists_linearMap_isSymbolAt
    {u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → G}
    (hu : Link.IsVassilievOfOrderLE d u) :
    ∃ Φ : ReducedSpace.degree R 1 d →ₗ[R] G,
      ∀ D : {D : OnCircles 1 // D.order = d}, IsSymbolAt u D.1 (Φ (unframedClass R d D)) :=
  ⟨linearSymbol _ (fourTerm_sup_oneTerm_le_ker_of_isSymbol (R := R) hu (isSymbol_braidSymbol hu)),
    fun D => by
      rw [linearSymbol_unframedClass]
      exact isSymbol_braidSymbol hu D⟩

end Vassiliev

end
