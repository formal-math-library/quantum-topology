import Canon.Lemmas.Skein.LensTensor
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The skein module of a lens space as a quotient of the skein algebra of the torus

In the tensor product presentation of the skein module of the lens space glued by a matrix
`(a p; b q)` of determinant `-1` every class is of the form `1 ⊗ k` for an element `k` of the
skein algebra of the torus.  The kernel of `k ↦ 1 ⊗ k` is the sum of the left ideal `J` of the
solid torus and of its image under the gluing map `g`, which is a right ideal.  Hence a module
that is the quotient of the skein algebra of the torus by `J + g J` is the skein module of the
lens space.

Main definitions:

* `Skein.lensIdeal R A a b p q`: the submodule `J + g J`.

Main results:

* `Skein.ker_lensClass`: the kernel of `k ↦ 1 ⊗ k` is `J + g J`.
* `Skein.exists_lensSkein_linearEquiv`: a surjective linear map from the skein algebra of the
  torus with kernel `J + g J` identifies its target with the skein module of the lens space.
-/

namespace Skein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (a b p q : ℤ)

/-- The relations of the lens space glued by the matrix `(a p; b q)`, seen in the skein algebra of
the torus: the sum of the left ideal `J` of the solid torus and of its image under the gluing map
`(m, n)_T ↦ (a m + p n, b m + q n)_T`, as a submodule over the ground ring. -/
noncomputable def lensIdeal : Submodule R (symmetricSubalgebra A detForm) :=
  (solidTorusIdeal R A).restrictScalars R ⊔
    ((solidTorusIdeal R A).restrictScalars R).map (torusGluing R A a b p q)

variable {a b p q}

/-- For a gluing matrix `(a p; b q)` of determinant `-1` the gluing map of the inverse matrix
`(-q p; b -a)` is a right inverse of the gluing map. -/
theorem torusGluing_torusGluing_inv (hdet : a * q - b * p = -1)
    (γ : symmetricSubalgebra A detForm) :
    torusGluing R A a b p q (torusGluing R A (-q) b p (-a) γ) = γ := by
  refine torusGluing_torusGluing R A ?_ γ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- For a gluing matrix of determinant `-1` the image of the left ideal of the solid torus under
the gluing map absorbs products on the right. -/
theorem torusGluing_mul_mem_lensIdeal (hdet : a * q - b * p = -1)
    {j : symmetricSubalgebra A detForm} (hj : j ∈ solidTorusIdeal R A)
    (k : symmetricSubalgebra A detForm) :
    torusGluing R A a b p q j * k ∈ lensIdeal R A a b p q := by
  refine Submodule.mem_sup_right ⟨torusGluing R A (-q) b p (-a) k * j, ?_, ?_⟩
  · exact (solidTorusIdeal R A).smul_mem _ hj
  · rw [torusGluing_mul R A a b p q hdet, torusGluing_torusGluing_inv R A hdet]

/-- The product `g x * y` modulo `J + g J`, as a bilinear map on the skein algebra of the torus. -/
private noncomputable def lensProduct (a b p q : ℤ) :
    symmetricSubalgebra A detForm →ₗ[R] symmetricSubalgebra A detForm →ₗ[R]
      symmetricSubalgebra A detForm ⧸ lensIdeal R A a b p q :=
  ((LinearMap.mul R (symmetricSubalgebra A detForm)).compr₂
    (lensIdeal R A a b p q).mkQ).comp (torusGluing R A a b p q)

/-- The value of the bilinear map at `(x, y)` is the class of `g x * y` modulo `J + g J`. -/
private theorem lensProduct_apply (x y : symmetricSubalgebra A detForm) :
    lensProduct R A a b p q x y
      = (lensIdeal R A a b p q).mkQ (torusGluing R A a b p q x * y) := rfl

/-- The bilinear map `(x, y) ↦ g x * y` modulo `J + g J` on the two solid torus modules. -/
private noncomputable def lensPairing (hdet : a * q - b * p = -1) :
    SolidTorusSkein R A →ₗ[R] SolidTorusSkein R A →ₗ[R]
      symmetricSubalgebra A detForm ⧸ lensIdeal R A a b p q :=
  ((lensProduct R A a b p q).liftQ₂ ((solidTorusKernel R A).restrictScalars R)
    ((solidTorusKernel R A).restrictScalars R)
    (fun j hj => by
      rw [LinearMap.mem_ker]
      ext y
      rw [lensProduct_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact torusGluing_mul_mem_lensIdeal R A hdet ((solidTorusKernel_eq R A).le hj) y)
    (fun j hj => by
      rw [LinearMap.mem_ker]
      ext x
      rw [LinearMap.flip_apply, lensProduct_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_left
        ((solidTorusIdeal R A).smul_mem _ ((solidTorusKernel_eq R A).le hj)))).compl₁₂
    (Submodule.Quotient.restrictScalarsEquiv R (solidTorusKernel R A)).symm.toLinearMap
    (Submodule.Quotient.restrictScalarsEquiv R (solidTorusKernel R A)).symm.toLinearMap

/-- On the classes of `x` and `y` in the two solid torus modules the bilinear map is the class of
`g x * y` modulo `J + g J`. -/
private theorem lensPairing_class (hdet : a * q - b * p = -1)
    (x y : symmetricSubalgebra A detForm) :
    lensPairing R A hdet (solidTorusClass R A x) (solidTorusClass R A y)
      = (lensIdeal R A a b p q).mkQ (torusGluing R A a b p q x * y) := rfl

/-- For a gluing matrix `(a p; b q)` of determinant `-1` the kernel of the map `k ↦ 1 ⊗ k` from
the skein algebra of the torus onto the skein module of the lens space is `J + g J`: the left
ideal of the second solid torus plus the image under the gluing map of the left ideal of the
first. -/
theorem ker_lensClass (hdet : a * q - b * p = -1) :
    LinearMap.ker (lensClass R A a b p q) = lensIdeal R A a b p q := by
  apply le_antisymm
  · intro k hk
    obtain ⟨f, hf, -⟩ := existsUnique_lens_lift R A a b p q (lensPairing R A hdet) (by
      intro m n x y
      obtain ⟨x, rfl⟩ := solidTorusClass_surjective R A x
      obtain ⟨y, rfl⟩ := solidTorusClass_surjective R A y
      rw [← solidTorusClass_mul, ← solidTorusClass_mul, lensPairing_class, lensPairing_class,
        torusGluing_mul R A a b p q hdet, torusGluing_threaded, mul_assoc])
    have h := hf (solidTorusClass R A 1) (solidTorusClass R A k)
    rw [← lensClass_apply, LinearMap.mem_ker.mp hk, map_zero, lensPairing_class,
      torusGluing_one, one_mul] at h
    exact (Submodule.Quotient.mk_eq_zero _).mp h.symm
  · refine sup_le ?_ ?_
    · intro j hj
      rw [LinearMap.mem_ker, lensClass_apply, (solidTorusClass_eq_zero_iff R A).mpr hj, tmul_zero,
        map_zero]
    · rintro _ ⟨j, hj, rfl⟩
      have h := lensClass_gluing_mul_eq_zero R A a b p q hj 1
      rwa [mul_one] at h

/-- A module that is the quotient of the skein algebra of the torus by `J + g J`, for a gluing
matrix `(a p; b q)` of determinant `-1`, is the skein module of the lens space: the quotient map
becomes `k ↦ 1 ⊗ k`. -/
theorem exists_lensSkein_linearEquiv (hdet : a * q - b * p = -1) {N : Type*} [AddCommGroup N]
    [Module R N] (Φ : symmetricSubalgebra A detForm →ₗ[R] N) (hΦ : Function.Surjective Φ)
    (hker : LinearMap.ker Φ = lensIdeal R A a b p q) :
    ∃ e : LensSkein R A a b p q ≃ₗ[R] N, ∀ k, e (lensClass R A a b p q k) = Φ k := by
  refine ⟨((lensClass R A a b p q).quotKerEquivOfSurjective
      (lensClass_surjective R A a b p q)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ ((ker_lensClass R A hdet).trans hker.symm) ≪≫ₗ
    Φ.quotKerEquivOfSurjective hΦ, fun k => ?_⟩
  have h : ((lensClass R A a b p q).quotKerEquivOfSurjective
      (lensClass_surjective R A a b p q)).symm (lensClass R A a b p q k)
      = Submodule.Quotient.mk k :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h]
  rfl

end Skein
