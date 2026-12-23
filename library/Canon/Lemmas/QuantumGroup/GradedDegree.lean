/-
A nonzero homogeneous element of the quantum group has one degree only.
-/
import Canon.Lemmas.QuantumGroup.CartanIndependent

/-!
# Degrees of homogeneous elements of `U_q(𝔤)`

The homogeneous parts of `U_q(𝔤)` for the grading by the lattice of the torus part are
independent, so a nonzero element lies in at most one of them.

* `Uq.eq_of_mem_gradedPart_of_ne_zero`: a nonzero element that is homogeneous of degrees `μ` and
  `ν` has `μ = ν`.
* `Uq.ne_of_mem_gradedPart`: homogeneous elements of different degrees, one of them nonzero, are
  different.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {Λ : Type*}
  [AddCommGroup Λ] {R : LatticeDatum C Λ}

/-- A nonzero element of `U_q(𝔤)` that is homogeneous of degree `μ` and of degree `ν` has
`μ = ν`. -/
theorem eq_of_mem_gradedPart_of_ne_zero {μ ν : Λ} {x : Uq k q R} (hx : x ≠ 0)
    (hμ : x ∈ gradedPart k q R μ) (hν : x ∈ gradedPart k q R ν) : μ = ν := by
  classical
  by_contra h
  have h1 := degreeProj_of_mem k q R hμ μ
  have h2 := degreeProj_of_mem k q R hν μ
  rw [if_pos rfl] at h1
  rw [if_neg (Ne.symm h)] at h2
  exact hx (h1.symm.trans h2)

/-- Two homogeneous elements of `U_q(𝔤)` of different degrees are different, if the first is
not zero. -/
theorem ne_of_mem_gradedPart {μ ν : Λ} (h : μ ≠ ν) {x y : Uq k q R} (hx : x ≠ 0)
    (hμ : x ∈ gradedPart k q R μ) (hν : y ∈ gradedPart k q R ν) : x ≠ y := by
  rintro rfl
  exact h (eq_of_mem_gradedPart_of_ne_zero hx hμ hν)

end Uq

end QuantumGroup
