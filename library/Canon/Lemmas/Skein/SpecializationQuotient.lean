import Canon.Lemmas.Skein.MullerEmptyBracelet

/-!
# The specialisation of the quantum parameter is a quotient

The specialisation of the quantum parameter `q` of the skein algebra of a marked surface at a unit
`a` is a homomorphism of rings onto the skein algebra at `a`, and its kernel consists of the
multiples of `q - a`.

## Main result

* `Skein.MullerSkein.exists_ringHom_specialize`
-/

open scoped Manifold ContDiff LaurentPolynomial Pointwise

noncomputable section

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S) {R : Type*}
  [CommRing R] (a : Rˣ)

/-- The skein algebra at `a` is the quotient of the skein algebra over the Laurent polynomials by
the multiples of `q - a`: the specialisation is a homomorphism of rings onto it with this kernel. -/
theorem exists_ringHom_specialize :
    ∃ φ : MullerSkein o P R[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit →+* MullerSkein o P R a,
      (∀ x, φ x = specialize o P a x) ∧ Function.Surjective φ ∧
        ∀ x, φ x = 0 ↔ ∃ y, (LaurentPolynomial.T 1 - LaurentPolynomial.C (a : R)) • y = x := by
  let f := baseChange o P (LaurentPolynomial.eval₂ (RingHom.id R) a) (eval₂_isUnit_T_unit a)
  have h₁ (K : MarkedTangle I P) (y) : f (mk o P _ _ K * y) = f (mk o P _ _ K) * f y := by
    induction y using induction_on with
    | hmk L => simp only [f, mk_mul_mk, baseChange_mk]
    | hzero => simp
    | hadd y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, hy, mul_smul_comm]
  have h₂ (x y) : f (x * y) = f x * f y := by
    induction x using induction_on with
    | hmk K => exact h₁ K y
    | hzero => simp
    | hadd x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
    | hsmul r x hx => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, hx, smul_mul_assoc]
  refine ⟨{ f with map_one' := baseChange_mk .., map_mul' := h₂, map_zero' := map_zero f },
    fun _ ↦ rfl, baseChange_eval₂_surjective a o P, fun x ↦ ?_⟩
  refine LinearMap.mem_ker.symm.trans ((SetLike.ext_iff.1 (ker_baseChange_eval₂ a o P) x).trans ?_)
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).trans (by simp)

end Skein.MullerSkein
