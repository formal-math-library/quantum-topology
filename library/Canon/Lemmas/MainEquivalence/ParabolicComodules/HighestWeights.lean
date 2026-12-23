import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeGrading

/-!
# The irreducible representations of a cell function

The powers of a cell function `d` are semi-invariants under the attractor, so each of them is a
matrix coefficient of an irreducible representation, whose highest weight is a multiple of the
weight of `d`.

## Main results

* `MainEquivalence.IsCellFunction.isHighestWeight`: the highest weight vectors.
* `MainEquivalence.IsCellFunction.exists_simple_isHighestWeight`: the representations.
-/

universe u

open CategoryTheory HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {l : Λ →+ ℤ} (hH : IsReductive k H) (B : BorelTorus k H Λ)
  (hl : B.IsDominant l) {d : H} {g : GroupLike k (ParabolicFunctions B.torus l)}
  (hd : IsCellFunction B.torus l d g) {μ : Λ} (hμ : B.torus d = AddMonoidAlgebra.single μ 1)

include hH hl hd hμ

/-- The vectors that the attractor multiplies by the power `gⁿ` of the character of a cell function
of weight `μ` are highest weight vectors of weight `n μ`. -/
theorem IsCellFunction.isHighestWeight {n : ℕ} {V : FDComod.{u, u} k H} {v : V} (h₀ : v ≠ 0)
    (hv : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l)) :
    B.IsHighestWeight V (n • μ) := by
  obtain ⟨ω, hω, hωv⟩ := exists_weightHom B.torus l
  have hωg : (ω g).toAdd = μ := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := k))
    ((hω d g hd.mk_eq).symm.trans hμ)
  have e : (ω (g ^ n)).toAdd = n • μ := by rw [map_pow, toAdd_pow, hωg]
  exact ⟨_, isStableLine_of_coact_eq hH B hl h₀ hv,
    (Submodule.span_singleton_le_iff_mem _ _).2 (e ▸ hωv _ V v hv)⟩

/-- **The irreducible representations of a cell function** of weight `μ` and character `g`: the
highest weight is `n μ`, and the attractor multiplies a highest weight vector by `gⁿ`. -/
theorem IsCellFunction.exists_simple_isHighestWeight (n : ℕ) :
    ∃ (V : FDComod.{u, u} k H) (_ : Simple V) (v : V), v ≠ 0 ∧
      (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V
        (V.coact v) = v ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l) ∧
      B.IsHighestWeight V (n • μ) := by
  have := isDomain_of_connectedSpace k H
  have hdn : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor H
      (Coalgebra.comul (d ^ n)) =
        (d ^ n) ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions B.torus l) := by
    refine (lTensor_comul_eq_tmul_iff (π := (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)))).2 fun x p => ?_
    rw [map_pow, (lTensor_comul_eq_tmul_iff (π := (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)))).1 hd.lTensor_comul, mul_pow, map_pow,
      GroupLike.val_pow, map_pow]
  obtain ⟨V, h, v, -, hv, hvχ, -⟩ :=
    exists_simple_of_semiInvariant hH B hl (pow_ne_zero n hd.ne_zero) hdn
  exact ⟨V, h, v, hv, hvχ, hd.isHighestWeight hH B hl hμ hv hvχ⟩

end MainEquivalence
