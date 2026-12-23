import Canon.Lemmas.MainEquivalence.VacuumCharacter.RootCoordinate
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# The coordinates of the simple roots on a Levi subgroup

Let `l` be a dominant cocharacter of a torus of a pinned group and `M` its centraliser. The
coordinates of the simple roots on which `l` vanishes restrict to those of `M`. The other ones are
zero on the Borel subgroup of `M`, as it commutes with `l`.

## Main results

* `LanglandsStatement.IsSimpleRootCoordinate.levi`: the simple roots of `M`.
* `LanglandsStatement.IsSimpleRootCoordinate.levi_eq_zero`: the other simple roots.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace LanglandsStatement.IsSimpleRootCoordinate

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {hH : IsReductive k H} {P : Pinning k H Λ} {l : Λ →+ ℤ}
  {hl : P.IsDominant l} {s : H ⧸ P.borel →ₐc[k] _ ⧸ (leviPinning hH P hl).borel}
  (hs : ∀ x : H, s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x))
  {α : Λ} {ξ a : H ⧸ P.borel} (h : IsSimpleRootCoordinate P α ξ a)

include hs in
/-- The torus of the Levi subgroup. -/
theorem torusRestriction_levi (x : H ⧸ P.borel) :
    (leviPinning hH P hl).torusRestriction (s x) = P.torusRestriction x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hs]
  rfl

include hs h

/-- **The coordinates of the simple roots of a Levi subgroup** are restrictions. -/
theorem levi (hα : l α = 0) : IsSimpleRootCoordinate (leviPinning hH P hl) α (s ξ) (s a) where
  comul_character := by
    rw [← CoalgHomClass.map_comp_comul_apply, h.comul_character]
    rfl
  character_torus := (torusRestriction_levi hs ξ).trans h.character_torus
  comul_coordinate := by
    rw [← CoalgHomClass.map_comp_comul_apply, h.comul_coordinate, map_add, TensorProduct.map_tmul,
      TensorProduct.map_tmul]
    exact congrArg (s ξ ⊗ₜ s a + s a ⊗ₜ ·) (map_one s)
  coordinate_torus := (torusRestriction_levi hs a).trans h.coordinate_torus
  coordinate_rootVector b hb := by
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, hc, hc'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1
      (Ideal.Quotient.eq.1 (hb.trans (hs a')))
    obtain rfl : Ideal.Quotient.mk _ (c + a') = b := by rw [map_add, hc', sub_add_cancel]
    have h₁ := congrArg (PointDerivation.toForm k H · (c + a'))
      (map_rootVector_leviPinning hH P hl hα)
    refine (PointDerivation.toForm_map _ _ _).symm.trans (h₁.trans ?_)
    refine h.coordinate_rootVector _ ?_
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hc, zero_add]

/-- The coordinates of the other simple roots are zero on the Levi subgroup. -/
theorem levi_eq_zero (hα : l α ≠ 0) : s a = 0 := by
  let R : Type u := _ ⧸ (leviPinning hH P hl).borel
  let g : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ (s : H ⧸ P.borel →ₐ[k] R)
  let t : Multiplicative Λ →* LaurentPolynomial R := cocharacterPoint l R
  let i : R →ₐ[k] LaurentPolynomial R := IsScalarTower.toAlgHom k R (LaurentPolynomial R)
  let τ : Points k (H ⧸ P.borel) (LaurentPolynomial R) := Points.ofAlgHom k _
    ((AddMonoidAlgebra.lift k (LaurentPolynomial R) Λ t).comp
      (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ))
  have h₁ := (forall_fixedIdeal_iff (innerAction P.torus) l (subgroupPoints P.borel g)).1
    fun b hb => (hs b).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero])
  have h₂ : subgroupPoints P.borel τ * subgroupPoints P.borel (pointsMap k _ i g) *
      (subgroupPoints P.borel τ)⁻¹ = subgroupPoints P.borel (pointsMap k _ i g) :=
    Units.ext (WithConv.ext (AlgHom.ext h₁))
  have h₃ : τ * pointsMap k _ i g = pointsMap k _ i g * τ := subgroupPoints_injective _ (by
    rw [map_mul, map_mul]
    exact mul_inv_eq_iff_eq_mul.1 h₂)
  have hξ : pointHom τ ξ = t (Multiplicative.ofAdd α) :=
    (congrArg (AddMonoidAlgebra.lift k _ Λ t) h.character_torus).trans (by simp)
  have ha : pointHom τ a = 0 :=
    (congrArg (AddMonoidAlgebra.lift k _ Λ t) h.coordinate_torus).trans (map_zero _)
  have h₄ := congrArg (pointHom · a) h₃
  simp only [h.pointHom_mul, hξ, ha, add_zero, mul_zero, zero_add] at h₄
  have h₅ : LaurentPolynomial.C (s a) * LaurentPolynomial.T (l α) = LaurentPolynomial.C (s a) :=
    (mul_comm _ _).trans h₄
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C] at h₅
  have h₆ := congr(AddMonoidAlgebra.coeff $h₅ (l α))
  rwa [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hα] at h₆

end LanglandsStatement.IsSimpleRootCoordinate

end
