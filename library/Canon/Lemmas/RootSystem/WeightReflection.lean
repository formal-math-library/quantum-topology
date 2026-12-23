/-
The pairing of the root lattice with the weight lattice and the reflections.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# Reflections and the pairing of the root lattice with the weight lattice

The pairing of the root lattice with a weight is invariant under the reflections,
`(μ | s_i x) = (s_i μ | x)`, and so along a word.

* `CartanDatum.weight_simpleReflection`: one reflection.
* `CartanDatum.weight_foldr_simpleReflection`: a word.
* `CartanDatum.d_mul_foldr_simpleReflection`: on a simple root,
  `d_i ⟨h_i, s_{i_k} ⋯ s_{i_1} x⟩ = (s_{i_1} ⋯ s_{i_k} α_i | x)`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The pairing of the root lattice with the weight lattice is invariant under a simple
reflection: `(μ | s_i x) = (s_i μ | x)` for a weight `x`, given by its coordinates
`x j = ⟨h_j, x⟩`, and `μ` in the root lattice. -/
theorem weight_simpleReflection (i : I) (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight (C.simpleReflection i x) μ = C.weight x (C.rootLatticeReflection i μ) := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add μ μ' h h' => rw [map_add, map_add, map_add, h, h']
  | single j m =>
    rw [rootLatticeReflection_single, map_sub, weight_single, weight_single, weight_single,
      simpleReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simpleRoot]
    have hs := C.symm i j
    linear_combination (m * x i) * hs

/-- The pairing of the root lattice with the weight lattice along a word: for the word
`l = [i_k, …, i_1]`, `(μ | s_{i_k} ⋯ s_{i_1} x) = (s_{i_1} ⋯ s_{i_k} μ | x)`. -/
theorem weight_foldr_simpleReflection (l : List I) (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight (l.foldr C.simpleReflection x) μ = C.weight x (C.wordProd l.reverse μ) := by
  induction l generalizing μ with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, weight_simpleReflection, ih, List.reverse_cons,
      wordProd_append_singleton, AddMonoidHom.comp_apply]

/-- The coordinates of a reflected weight through the roots of the word: for the word
`l = [i_k, …, i_1]`, `d_i ⟨h_i, s_{i_k} ⋯ s_{i_1} x⟩ = (γ | x)` for the element
`γ = s_{i_1} ⋯ s_{i_k} α_i` of the root lattice. -/
theorem d_mul_foldr_simpleReflection (l : List I) (x : I → ℤ) (i : I) :
    (C.d i : ℤ) * l.foldr C.simpleReflection x i =
      C.weight x (C.wordProd l.reverse (Finsupp.single i 1)) := by
  rw [← weight_foldr_simpleReflection, weight_single, one_mul]

end QuantumGroup.CartanDatum
