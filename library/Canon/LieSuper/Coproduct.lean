/-
The coproduct and the counit of the universal enveloping superalgebra of a Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Enveloping
import Canon.Lemmas.LieSuper.GradedTensor

/-!
# The coproduct of the universal enveloping superalgebra

The universal enveloping superalgebra `U(g)` of a Lie superalgebra `g` is a bialgebra in the
category of super vector spaces.  Its coproduct is the algebra map from `U(g)` to the graded
tensor square of `U(g)` that sends `x ∈ g` to `x ⊗ 1 + 1 ⊗ x`.  In the graded tensor square the
product carries the Koszul sign, `(a ⊗ b) (c ⊗ d) = (-1)^(|b| |c|) ac ⊗ bd`; for a purely even
`g` this is the usual tensor product of algebras and the usual coproduct of `U(g)`.

## Main definitions

* `LieSuper.UniversalEnveloping.comul g`: the coproduct, as a linear map from `U(g)` to
  `U(g) ⊗ U(g)`.
* `LieSuper.UniversalEnveloping.counit g`: the counit, the algebra map `U(g) → R` that vanishes
  on `g`.
* `LieSuper.UniversalEnveloping.convolve g f h`: the convolution `μ ∘ (f ⊗ h) ∘ Δ` of two linear
  maps from `U(g)` to an algebra, and `LieSuper.UniversalEnveloping.convPow g f n`, the `n`-fold
  convolution of `f` with itself.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- The element `x ⊗ 1 + 1 ⊗ x` of the graded tensor square of `U(g)`, as a linear function of
`x ∈ g`. -/
noncomputable def comulGen : L →ₗ[R] part g ᵍ⊗[R] part g :=
  (GradedTensorProduct.of R (part g) (part g)).toLinearMap ∘ₗ
    ((TensorProduct.mk R (UniversalEnveloping g) (UniversalEnveloping g)).flip 1 +
      TensorProduct.mk R (UniversalEnveloping g) (UniversalEnveloping g) 1) ∘ₗ ι g

/-- In the graded tensor square of `U(g)` the elements `x ⊗ 1 + 1 ⊗ x` satisfy the defining
relations of `U(g)`. -/
theorem comulGen_mul (i j : ZMod 2) (x y : L) (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    comulGen g x * comulGen g y =
      (-1 : R) ^ (i.val * j.val) • (comulGen g y * comulGen g x) +
        comulGen g (g.bracket x y) := by
  have hxp := ι_mem_part hx
  have hyp := ι_mem_part hy
  have hs := neg_one_pow_mul_self (R := R) i j
  have hxy := ι_mul_ι hx hy
  have hgen : ∀ z : L, comulGen g z =
      GradedTensorProduct.includeLeft (part g) (part g) (ι g z) +
        GradedTensorProduct.includeRight (part g) (part g) (ι g z) := fun _ => rfl
  rw [hgen x, hgen y, hgen (g.bracket x y)]
  simp only [mul_add, add_mul, ← map_mul, includeLeft_mul_includeRight,
    includeRight_mul_includeLeft (part g) (part g) hxp hyp,
    includeRight_mul_includeLeft (part g) (part g) hyp hxp, hxy, map_add, map_smul, smul_add,
    smul_smul]
  rw [mul_comm j.val i.val, hs, one_smul]
  abel

/-- The coproduct of `U(g)` as an algebra map into the graded tensor square: the extension of
`x ↦ x ⊗ 1 + 1 ⊗ x`. -/
noncomputable def comulAlgHom : UniversalEnveloping g →ₐ[R] part g ᵍ⊗[R] part g :=
  lift (g := g) (comulGen g) (comulGen_mul g)

/-- The **coproduct** `Δ : U(g) → U(g) ⊗ U(g)` of the universal enveloping superalgebra of a Lie
superalgebra `g`.  It is given by `Δ x = x ⊗ 1 + 1 ⊗ x` for `x ∈ g` and is multiplicative for the
product `(a ⊗ b) (c ⊗ d) = (-1)^(|b| |c|) ac ⊗ bd` of the graded tensor square; here it is read
as a linear map into the tensor square of the underlying module.

See more: cdm-vassiliev-book p.474
Convention: for a Lie superalgebra the tensor square is multiplied with the Koszul sign, as for every bialgebra in super vector spaces; for a purely even `g` this is the coproduct of the source. -/
noncomputable def comul :
    UniversalEnveloping g →ₗ[R] UniversalEnveloping g ⊗[R] UniversalEnveloping g :=
  (GradedTensorProduct.of R (part g) (part g)).symm.toLinearMap ∘ₗ (comulAlgHom g).toLinearMap

/-- The counit `ε : U(g) → R` of the universal enveloping superalgebra: the algebra map that
vanishes on `g`. -/
noncomputable def counit : UniversalEnveloping g →ₐ[R] R :=
  lift (g := g) 0 fun _ _ _ _ _ _ => by simp

/-- The convolution `μ ∘ (f ⊗ h) ∘ Δ` of two linear maps `f`, `h` from `U(g)` to an algebra `A`
with product `μ`. -/
noncomputable def convolve {A : Type*} [Ring A] [Algebra R A]
    (f h : UniversalEnveloping g →ₗ[R] A) : UniversalEnveloping g →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map f h ∘ₗ comul g

/-- The `n`-fold convolution of a linear map `f` from `U(g)` to an algebra with itself; for
`n = 0` it is the unit of the convolution, the counit followed by the unit of the algebra. -/
noncomputable def convPow {A : Type*} [Ring A] [Algebra R A]
    (f : UniversalEnveloping g →ₗ[R] A) (n : ℕ) : UniversalEnveloping g →ₗ[R] A :=
  (convolve g f)^[n] (Algebra.linearMap R A ∘ₗ (counit g).toLinearMap)

end UniversalEnveloping

end LieSuper
