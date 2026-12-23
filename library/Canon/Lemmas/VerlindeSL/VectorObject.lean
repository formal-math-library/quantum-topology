import Canon.Lemmas.KazhdanWenzl.TwistPower
import Canon.Lemmas.VerlindeSL.Trace

/-!
# The vector object of the Verlinde category and the degrees of its tensor powers

The vector object of `VerlindeSL.Ver q n` is the class of the vector comodule of `O_q(SL_n)`.
The centre of `SL_n` acts on the vector comodule through the generating character, so the `m`-th
tensor power of the vector object is homogeneous of degree `m` for the grading of the Verlinde
category by `ℤ/n`.

## Main results

* `VerlindeSL.Ver.vectorObj`: the vector object.
* `VerlindeSL.Ver.grading_component_lpow_vectorObj`: its `m`-th tensor power has degree `m`.
* `VerlindeSL.Ver.modEq_of_hom_ne_zero`: a nonzero morphism between the `m`-th and the `m'`-th
  tensor power of the vector object forces `m ≡ m' [MOD n]`.
-/

open CategoryTheory MonoidalCategory TensorCat QuantumGroup KazhdanWenzl

namespace VerlindeSL

/-- The vector object of the Verlinde category: the class of the vector comodule. -/
noncomputable def Ver.vectorObj (q : ℂˣ) (n : ℕ) : (Ver q n).1 :=
  (negligibleIdeal q n).quotientFunctor.obj
    ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩

variable (q : ℂˣ) (n : ℕ)

/-- The `m`-th tensor power of the vector object of the Verlinde category is homogeneous of
degree `m`. -/
theorem Ver.grading_component_lpow_vectorObj [NeZero n] (m : ℕ) :
    (grading q n).component (Multiplicative.ofAdd (m : ZMod n)) (lpow (Ver.vectorObj q n) m) := by
  have h := lpow_mem (grading q n) (grading_component_vector (q := q) (n := n)) m
  rwa [← ofAdd_nsmul, nsmul_one] at h

/-- Nonzero morphisms between tensor powers of the vector object of the Verlinde category exist
only between powers congruent modulo `n`. -/
theorem Ver.modEq_of_hom_ne_zero (hn : 2 ≤ n) {m m' : ℕ}
    (f : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) m') (hf : f ≠ 0) :
    m ≡ m' [MOD n] := by
  have : NeZero n := ⟨by omega⟩
  by_contra h
  refine hf ((grading q n).eq_zero_of_ne (fun heq => h ?_)
    (Ver.grading_component_lpow_vectorObj q n m) (Ver.grading_component_lpow_vectorObj q n m') f)
  exact (ZMod.natCast_eq_natCast_iff m m' n).1 (Multiplicative.ofAdd.injective heq)

end VerlindeSL
