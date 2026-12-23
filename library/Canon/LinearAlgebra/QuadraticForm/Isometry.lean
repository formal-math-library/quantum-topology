import Canon.LinearAlgebra.QuadraticForm.Space
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Reflection

namespace QuadraticMap

section OrthogonalSum

variable {R N ι κ : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]

/-- The orthogonal sum `q ⊥ q'` of a quadratic form `q` in the variables `(Xᵢ)_{i ∈ ι}` and a
quadratic form `q'` in a disjoint set of variables `(Yⱼ)_{j ∈ κ}`. It is the form `q + q'` in the
variables `(Xᵢ, Yⱼ)`, indexed by `ι ⊕ κ`:
`(q ⊥ q')(v) = q(v ∘ Sum.inl) + q'(v ∘ Sum.inr)`. Through `(ι ⊕ κ → R) ≃ (ι → R) × (κ → R)` it is
the orthogonal sum `QuadraticMap.prod q q'` of the quadratic spaces `(R^ι, q)` and `(R^κ, q')`.
Milne's `q ⊥ q'` on `k^{m+n}` is the case `ι = Fin m`, `κ = Fin n` over a field `k`. If either
set of variables is empty, `q ⊥ q'` is the other form, with its variables reindexed.
Original citation: Milne (2020), Class Field Theory, p. 251.
See more: Clark, Quadratic forms, Chapter I: Witt's theory, Section 3; Schulze-Pillot, Lecture Notes
on Quadratic Forms and their Arithmetic, arXiv:2008.12847, Chapter 1, §§1.1–1.2.
Catalogue: nt-def-equivalent-quadratic-forms. -/
def orthogonalSum (q : QuadraticMap R (ι → R) N) (q' : QuadraticMap R (κ → R) N) :
    QuadraticMap R (ι ⊕ κ → R) N :=
  (q.prod q').comp (LinearEquiv.sumArrowLequivProdArrow ι κ R R).toLinearMap

@[simp]
theorem orthogonalSum_apply (q : QuadraticMap R (ι → R) N) (q' : QuadraticMap R (κ → R) N)
    (v : ι ⊕ κ → R) :
    q.orthogonalSum q' v = q (fun i => v (Sum.inl i)) + q' (fun j => v (Sum.inr j)) :=
  rfl

end OrthogonalSum

section Reflection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The symmetry (reflection) `σ_y` of a quadratic space `(V, Q)` with respect to a vector `y`
with `Q(y) ≠ 0`, or equivalently with respect to the line `k·y`:
`σ_y(x) = x - (B(x, y)/Q(y))·y`, where `B(x, y) = Q(x + y) - Q(x) - Q(y)` is the polar form.
Milne writes `2B(x, y)/Q(y)` for the symmetric form with `B(y, y) = Q(y)`, which is half the polar
form, so the two formulas agree. It is Mathlib's `Module.reflection` for the vector `y` and the
linear form `x ↦ B(x, y)/Q(y)`, which takes the value `2` at `y`. So `σ_y` is a linear
involution, with `σ_y(y) = -y`, that fixes the hyperplane `(k·y)^⊥ = {x | B(x, y) = 0}`. It is
defined over any field, for any quadratic form, and `V` may be infinite-dimensional.
Original citation: Milne (2020), Class Field Theory, p. 251.
See more: Clark, Quadratic forms, Chapter I: Witt's theory, Section 3; Schulze-Pillot, Lecture Notes
on Quadratic Forms and their Arithmetic, arXiv:2008.12847, Chapter 1, §§1.1–1.2.
Catalogue: nt-def-reflection-in-a-quadratic-space. -/
noncomputable def reflection (Q : QuadraticForm K V) (y : V) (hy : Q y ≠ 0) : V ≃ₗ[K] V :=
  Module.reflection (x := y) (f := (Q y)⁻¹ • (polarBilin Q).flip y) (by
    rw [LinearMap.smul_apply, LinearMap.flip_apply, polarBilin_apply_apply, polar_self,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, mul_left_comm, inv_mul_cancel₀ hy, mul_one])

@[simp]
theorem reflection_apply (Q : QuadraticForm K V) (y : V) (hy : Q y ≠ 0) (x : V) :
    Q.reflection y hy x = x - ((Q y)⁻¹ * polar Q x y) • y :=
  rfl

end Reflection

end QuadraticMap
