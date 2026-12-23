import Canon.MainEquivalence.ParabolicComodules

/-!
# Weights of the functions on a parabolic subgroup

The functions on the attractor `P` of a one-parameter group `l` have a weight for the translations
by `l` on each side. Conjugation by `l (t)` has a limit at `t = 0` on `P`, so the left weight is at
least the right weight. This is stated in the convolution algebra of the functionals: for `m < n`
the product of the coefficient of `m`, any functional and the coefficient of `n` is zero. So an
element of `P` never lowers the weights of a representation.

## Main results

* `MainEquivalence.weightConv_mul_mul_eq_zero`: the statement for functionals.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory SatakeTheory.Parabolic WithConv
open LaurentPolynomial (T)
open scoped TensorProduct

namespace MainEquivalence

section Functional

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (ψ : A →ₐc[k] AddMonoidAlgebra k ℤ) (R : Type u) [CommRing R] [Algebra k R]

/-- The coefficient of a weight, with values in an algebra. -/
def weightConv (n : ℤ) : WithConv (A →ₗ[k] R) :=
  toConv (Algebra.linearMap k R ∘ₗ FDComod.weightFunctional ψ n)

/-- The universal point of a one-parameter group. -/
def cocharacterConv : Points k A (LaurentPolynomial R) :=
  torusPoint (ψ : A →ₐ[k] AddMonoidAlgebra k ℤ) (Parabolic.cocharacterPoint (.id ℤ) R)

variable {R} in
/-- Points in the convolution algebra of the linear maps. -/
def pointConv : Points k A R →* WithConv (A →ₗ[k] R) where
  toFun p := toConv (pointHom p).toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The coefficient of a weight is an eigenvector for the translations by the one-parameter group
on both sides. -/
theorem weightConv_mul_cocharacterConv (n : ℤ) :
    weightConv ψ _ n * pointConv (cocharacterConv ψ R) =
        (T n : LaurentPolynomial R) • weightConv ψ (LaurentPolynomial R) n ∧
      pointConv (cocharacterConv ψ R) * weightConv ψ _ n =
        (T n : LaurentPolynomial R) • weightConv ψ (LaurentPolynomial R) n := by
  let f : WithConv (AddMonoidAlgebra k ℤ →ₗ[k] LaurentPolynomial R) :=
    toConv (Algebra.linearMap k _ ∘ₗ Finsupp.lapply n ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)
  let g : WithConv (AddMonoidAlgebra k ℤ →ₗ[k] LaurentPolynomial R) :=
    toConv (AddMonoidAlgebra.lift k _ ℤ (Parabolic.cocharacterPoint (.id ℤ) R)).toLinearMap
  have h : f * g = (T n : LaurentPolynomial R) • f := by
    refine WithConv.ext (AddMonoidAlgebra.lhom_ext' fun r => LinearMap.ext_ring ?_)
    have hg : AddMonoidAlgebra.lift k _ ℤ (Parabolic.cocharacterPoint (.id ℤ) R) (.single r 1) =
        T r := by
      rw [AddMonoidAlgebra.lift_single, one_smul]
      rfl
    by_cases hr : r = n
    · subst hr
      simpa [f, g] using hg
    · simp [f, g, hr]
  have h₁ := congrArg (fun e => toConv (e.ofConv ∘ₗ ψ.toCoalgHom.toLinearMap)) h
  have h₂ := congrArg (fun e => toConv (e.ofConv ∘ₗ ψ.toCoalgHom.toLinearMap))
    ((mul_comm g f).trans h)
  simp only [LinearMap.convMul_comp_coalgHom_distrib] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Conjugation by the one-parameter group between two weights. -/
theorem weightConv_mul_conj_mul (p : Points k A (LaurentPolynomial R)) (m n : ℤ) :
    weightConv ψ _ m * pointConv (cocharacterConv ψ R * p * (cocharacterConv ψ R)⁻¹) *
        weightConv ψ _ n =
      (T (m - n) : LaurentPolynomial R) •
        (weightConv ψ _ m * pointConv p * weightConv ψ _ n) := by
  have h : pointConv (cocharacterConv ψ R)⁻¹ * weightConv ψ _ n =
      (T (-n) : LaurentPolynomial R) • weightConv ψ _ n := by
    have h₁ := congrArg (fun e => (T (-n) : LaurentPolynomial R) •
      (pointConv (cocharacterConv ψ R)⁻¹ * e)) (weightConv_mul_cocharacterConv ψ R n).2
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, mul_smul_comm, smul_smul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul] at h₁
    exact h₁.symm
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, (weightConv_mul_cocharacterConv ψ R m).1,
    mul_assoc _ _ (weightConv ψ _ n), h]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sub_eq_add_neg, LaurentPolynomial.T_add]
  rw [mul_comm]

variable {R} in
/-- Linear maps commute with the convolution by functionals. -/
theorem comp_weightConv_mul_mul {R' : Type u} [CommRing R'] [Algebra k R'] (h : R →ₗ[k] R')
    (g : WithConv (A →ₗ[k] R)) (m n : ℤ) :
    toConv (h ∘ₗ (weightConv ψ R m * g * weightConv ψ R n).ofConv) =
      weightConv ψ R' m * toConv (h ∘ₗ g.ofConv) * weightConv ψ R' n := by
  have h₁ : toConv (h ∘ₗ (weightConv ψ R m * g).ofConv) =
      weightConv ψ R' m * toConv (h ∘ₗ g.ofConv) := by
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    change (h ∘ₗ LinearMap.mul' k R ∘ₗ TensorProduct.map _ _) (Coalgebra.comul a) =
      (LinearMap.mul' k R' ∘ₗ TensorProduct.map _ _) (Coalgebra.comul a)
    congr 1
    refine TensorProduct.ext' fun a b => ?_
    simp [weightConv, ← Algebra.smul_def]
  rw [← h₁]
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  change (h ∘ₗ LinearMap.mul' k R ∘ₗ TensorProduct.map _ _) (Coalgebra.comul a) =
    (LinearMap.mul' k R' ∘ₗ TensorProduct.map _ _) (Coalgebra.comul a)
  congr 1
  refine TensorProduct.ext' fun a b => ?_
  simp [weightConv, ← Algebra.smul_def, mul_comm]

end Functional

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- Conjugation by the one-parameter group on its attractor has a limit. -/
theorem pointConv_conj_universalPoint :
    pointConv (cocharacterConv (parabolicCocharacter φ l) (ParabolicFunctions φ l) *
      pointsMap k _ (IsScalarTower.toAlgHom k (ParabolicFunctions φ l) _) (universalPoint k _) *
      (cocharacterConv (parabolicCocharacter φ l) (ParabolicFunctions φ l))⁻¹) =
    toConv (Polynomial.toLaurentAlg.toLinearMap.restrictScalars k ∘ₗ
      (contractionHom (innerAction φ) l).toLinearMap) := by
  let I := attractorIdeal (innerAction φ) l
  have h : subgroupPoints I (cocharacterConv (parabolicCocharacter φ l) (H ⧸ I)) =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (Parabolic.cocharacterPoint l (H ⧸ I)) := by
    have h₁ : (AddMonoidAlgebra.lift k _ ℤ (Parabolic.cocharacterPoint (.id ℤ) (H ⧸ I))).comp
          (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k X →ₐ[k] _) =
        AddMonoidAlgebra.lift k _ X (Parabolic.cocharacterPoint l (H ⧸ I)) :=
      algHom_ext_single fun x => by
        have hx : AddMonoidAlgebra.mapDomainBialgHom k l (.single x 1) = .single (l x) 1 :=
          AddMonoidAlgebra.mapDomain_single ..
        refine (congrArg (AddMonoidAlgebra.lift k _ ℤ _) hx).trans ?_
        rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
        rfl
    exact Units.ext (WithConv.ext
      (congrArg (fun e => e.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) h₁))
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine Eq.trans ?_ (toLaurent_universalOrbit (innerAction φ) l b).symm
  change pointHom (subgroupPoints I (_ * _ * _⁻¹)) b = _
  rw [map_mul, map_mul, map_inv, h]
  rfl

/-- The left weight of a function on the attractor is at least its right weight. -/
theorem weightConv_mul_mul_eq_zero {m n : ℤ} (hmn : m < n)
    (f : WithConv (ParabolicFunctions φ l →ₗ[k] k)) :
    weightConv (parabolicCocharacter φ l) k m * f * weightConv (parabolicCocharacter φ l) k n =
      0 := by
  let A := ParabolicFunctions φ l
  let ψ := parabolicCocharacter φ l
  have h := weightConv_mul_conj_mul ψ A
    (pointsMap k A (IsScalarTower.toAlgHom k A (LaurentPolynomial A)) (universalPoint k A)) m n
  rw [pointConv_conj_universalPoint, show pointConv (pointsMap k A
      (IsScalarTower.toAlgHom k A (LaurentPolynomial A)) (universalPoint k A)) =
    toConv ((IsScalarTower.toAlgHom k A (LaurentPolynomial A)).toLinearMap ∘ₗ .id) from rfl,
    ← comp_weightConv_mul_mul, ← comp_weightConv_mul_mul] at h
  have h₁ : weightConv ψ A m * toConv .id * weightConv ψ A n = 0 := by
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    have h₂ := congrArg (fun e : WithConv (A →ₗ[k] LaurentPolynomial A) =>
      AddMonoidAlgebra.coeff (e a) (m - n)) h
    refine Eq.trans ?_ (h₂.symm.trans ?_)
    · change _ = AddMonoidAlgebra.coeff (T (m - n) * LaurentPolynomial.C _) (m - n)
      rw [mul_comm, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
      rfl
    · change AddMonoidAlgebra.coeff (Polynomial.toLaurent _) (m - n) = 0
      rw [Polynomial.toLaurent_apply, AddMonoidAlgebra.coeff_mapDomain,
        Finsupp.mapDomain_of_notMem_range]
      rintro ⟨r, hr⟩
      omega
  have h₃ := comp_weightConv_mul_mul ψ f.ofConv (toConv .id) m n
  rw [h₁] at h₃
  exact h₃.symm.trans (WithConv.ext (LinearMap.comp_zero _))

end MainEquivalence

end
