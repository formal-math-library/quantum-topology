import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.InducedRoots.LieSplitting
import Canon.Lemmas.MainEquivalence.LeviTwist.OppositeRadical

/-!
# The Lie algebra of a reductive group and of a Levi subgroup, with an invariant form

## Main definitions

* `MainEquivalence.LeviTwist.leviForm`: the restriction of an invariant form to a Levi subgroup.
* `MainEquivalence.LeviTwist.leviSplitting`: the sum of the Lie algebras of a Levi subgroup and of
  two unipotent radicals.

## Main results

* `SatakeTheory.AdjointForm.form_act`, `SatakeTheory.AdjointForm.form_lie`: invariance.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory SatakeTheory.Parabolic WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.AdjointForm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (F : AdjointForm k H)

/-- The coefficients of the adjoint representation keep the form. -/
theorem sum_coeff_mul (i j : Fin F.rank) : ∑ a, ∑ b, F.matrix a b •
    (FDComod.coeff (adjointComodule k H) F.basis a i *
      FDComod.coeff (adjointComodule k H) F.basis b j) = algebraMap k H (F.matrix i j) := by
  have h := congrFun (congrFun F.invariant i) j
  rw [Finset.sum_comm]
  simpa [Matrix.mul_apply, Finset.sum_mul, Algebra.smul_def, mul_assoc, mul_left_comm] using h

/-- The points of the group keep the form. -/
theorem form_act (g : H →ₐ[k] k) (x y : adjointComodule k H) :
    F.form (FDComod.act g.toLinearMap (adjointComodule k H) x)
      (FDComod.act g.toLinearMap (adjointComodule k H) y) = F.form x y := by
  have h : F.form.comp (FDComod.act g.toLinearMap (adjointComodule k H))
      (FDComod.act g.toLinearMap (adjointComodule k H)) = F.form :=
    LinearMap.BilinForm.ext_basis F.basis fun i j => by
      have h := congrArg g (F.sum_coeff_mul i j)
      rw [AlgHom.commutes] at h
      rw [LinearMap.BilinForm.comp_apply, FDComod.act_basis, FDComod.act_basis, form_basis]
      refine Eq.trans ?_ h
      rw [Finset.sum_comm]
      simp [form_basis, Finset.mul_sum, mul_comm, mul_left_comm]
  exact LinearMap.congr_fun₂ h x y

theorem form_act_toForm (ξ : PointDerivation k H) (x y : adjointComodule k H) :
    F.form (FDComod.act (PointDerivation.toForm k H ξ) (adjointComodule k H) x) y +
      F.form x (FDComod.act (PointDerivation.toForm k H ξ) (adjointComodule k H) y) = 0 := by
  let D : H →ₗ[k] k := PointDerivation.toForm k H ξ
  have h : F.form.comp (FDComod.act D (adjointComodule k H)) LinearMap.id +
      F.form.comp LinearMap.id (FDComod.act D (adjointComodule k H)) = 0 :=
    LinearMap.BilinForm.ext_basis F.basis fun i j => by
      have h := congrArg D (F.sum_coeff_mul i j)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero] at h
      refine Eq.trans ?_ h
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.BilinForm.comp_apply,
        LinearMap.BilinForm.comp_apply, FDComod.act_basis, FDComod.act_basis]
      simp only [map_sum, map_smul, D, PointDerivation.toForm_mul, LinearMap.id_apply,
        (FDComod.isComatrix_coeff _ F.basis).2, form_basis, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1 <;> simp [mul_comm]
  exact LinearMap.congr_fun₂ h x y

/-- The Lie algebra keeps the form. -/
theorem form_lie (ξ x y : PointDerivation k H) :
    F.form (⁅ξ, x⁆ : PointDerivation k H) y = -F.form x (⁅ξ, y⁆ : PointDerivation k H) := by
  refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (F.form_act_toForm ξ x y))
  exact congrArg₂ (· + ·) (congrArg (fun z => F.form z y) (lieAction_adjointComodule ξ x).symm)
    (congrArg (F.form x) (lieAction_adjointComodule ξ y).symm)

end SatakeTheory.AdjointForm

namespace MainEquivalence.LeviTwist

variable {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : IsReductive k H) (P : BorelTorus k H Λ) (F : AdjointForm k H) {l : Λ →+ ℤ}
  {π : H →ₐc[k] H'}

include hH in
/-- The unipotent radical of a cocharacter is orthogonal to its attractor. -/
theorem form_eq_zero {ξ η : PointDerivation k H}
    (hξ : ξ ∈ idealLie k (unipotentIdeal (innerAction P.torus) l))
    (hη : η ∈ idealLie k (attractorIdeal (innerAction P.torus) l)) : F.form ξ η = 0 := by
  obtain ⟨ι, _, R, D, -, -⟩ := P.exists_rootDecomposition hH
  exact apply_eq_zero_of_attractor (B := F.form) F.form_lie D hξ hη

include hH in
/-- The Lie algebra of the fixed subgroup is orthogonal to the unipotent radical. -/
theorem form_eq_zero_of_fixed {ξ η : PointDerivation k H}
    (hξ : ξ ∈ idealLie k (unipotentIdeal (innerAction P.torus) l))
    (hη : η ∈ idealLie k (fixedIdeal (innerAction P.torus) l)) : F.form η ξ = 0 :=
  (F.form_comm _ _).trans (form_eq_zero hH P F hξ fun a ha =>
    hη a (attractorIdeal_le_fixedIdeal _ l ha))

include hH in
theorem form_eq_zero_of_fixed_neg {ξ η : PointDerivation k H}
    (hξ : ξ ∈ idealLie k (unipotentIdeal (innerAction P.torus) (-l)))
    (hη : η ∈ idealLie k (fixedIdeal (innerAction P.torus) l)) : F.form η ξ = 0 :=
  form_eq_zero_of_fixed hH P F hξ ((mem_idealLie_fixedIdeal _ _).2 fun x hx =>
    (mem_idealLie_fixedIdeal _ _).1 hη x (by simpa using hx))

include hH in
theorem form_eq_zero_of_unipotent {ξ η : PointDerivation k H}
    (hξ : ξ ∈ idealLie k (unipotentIdeal (innerAction P.torus) l))
    (hη : η ∈ idealLie k (unipotentIdeal (innerAction P.torus) l)) : F.form ξ η = 0 :=
  form_eq_zero hH P F hξ fun a ha => hη a (attractorIdeal_le_unipotentIdeal _ l ha)

variable (hπ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0)
  (hinj : Function.Injective (PointDerivation.map π))
  (hrange : ∀ ξ, ξ ∈ idealLie k (fixedIdeal (innerAction P.torus) l) ↔
    ∃ η, PointDerivation.map π η = ξ)

/-- The form on the Lie algebra of the Levi subgroup. -/
def leviBilin (π : H →ₐc[k] H') : LinearMap.BilinForm k (adjointComodule k H') :=
  F.form.comp (FDComod.Hom.toLinearMap (subgroupInclusion π))
    (FDComod.Hom.toLinearMap (subgroupInclusion π))

include hH hπ hinj hrange in
theorem separatingLeft_leviBilin : (leviBilin F π).SeparatingLeft := by
  intro x hx
  refine hinj (Eq.trans (F.eq_zero_of_form fun y => ?_) (map_zero _).symm)
  obtain ⟨⟨η, ξ, ζ⟩, rfl⟩ := (bijective_sumMap (innerAction P.torus) hπ hinj hrange).2 y
  have h₁ := form_eq_zero_of_fixed hH P F ξ.2 ((hrange _).2 ⟨x, rfl⟩)
  have h₂ := form_eq_zero_of_fixed_neg hH P F ζ.2 ((hrange _).2 ⟨x, rfl⟩)
  exact (map_add (F.form _) _ _).trans ((congrArg₂ (· + ·) (hx η) ((map_add (F.form _) _ _).trans
    ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)))).trans (add_zero 0))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem leviBilin_act (g : H' →ₐ[k] k) (x y : adjointComodule k H') :
    leviBilin F π (FDComod.act g.toLinearMap _ x) (FDComod.act g.toLinearMap _ y) =
      leviBilin F π x y := by
  have h (x : adjointComodule k H') : FDComod.Hom.toLinearMap (subgroupInclusion π)
      (FDComod.act g.toLinearMap (adjointComodule k H') x) =
        FDComod.act (g.comp (π : H →ₐ[k] H')).toLinearMap (adjointComodule k H)
          (FDComod.Hom.toLinearMap (subgroupInclusion π) x) :=
    (LinearMap.congr_fun (FDComod.act_comm g.toLinearMap (subgroupInclusion π)) x).trans
      (act_restrict π (adjointComodule k H) g.toLinearMap _)
  exact (congrArg₂ (fun x y => F.form x y) (h x) (h y)).trans (F.form_act _ _ _)

/-- **The restriction of an invariant form to a Levi subgroup.** -/
def leviForm : AdjointForm k H' where
  rank := Module.finrank k (adjointComodule k H')
  basis := Module.finBasis k (adjointComodule k H')
  matrix := LinearMap.BilinForm.toMatrix (Module.finBasis k (adjointComodule k H')) (leviBilin F π)
  isSymm := Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    exact F.form_comm _ _
  isUnit_det := (Matrix.separatingLeft_iff_det_ne_zero.1
    ((LinearMap.BilinForm.separatingLeft_toMatrix_iff _).2
      (separatingLeft_leviBilin hH P F hπ hinj hrange))).isUnit
  invariant := transpose_coeff_mul_toMatrix_mul_coeff _ _ (leviBilin_act F)

theorem leviForm_form : (leviForm hH P F hπ hinj hrange).form = leviBilin F π :=
  Matrix.toBilin_toMatrix _ _

/-- The inverse of the sum map. -/
def sumIso := FDComod.isoOfBijective _ (bijective_sumMap (innerAction P.torus) hπ hinj hrange)

/-- **The Lie algebra of a reductive group over a Levi subgroup.** -/
def leviSplitting : LieSplitting π (leviForm hH P F hπ hinj hrange) F where
  pos := radicalRep (innerAction P.torus) hπ fun _ h => h
  neg := radicalRep (innerAction P.torus) hπ neg_apply_eq_zero
  levi := subgroupInclusion π
  inl := radicalInclusion _ hπ _
  inr := radicalInclusion _ hπ _
  toLevi := (sumIso P hπ hinj hrange).inv ≫ FDComod.prodFst _ _
  fst := (sumIso P hπ hinj hrange).inv ≫ FDComod.prodSnd _ _ ≫ FDComod.prodFst _ _
  snd := (sumIso P hπ hinj hrange).inv ≫ FDComod.prodSnd _ _ ≫ FDComod.prodSnd _ _
  inl_fst := by
    have h : radicalInclusion (innerAction P.torus) hπ (fun _ h => h) =
        (FDComod.prodInl _ _ ≫ FDComod.prodInr _ _) ≫ (sumIso P hπ hinj hrange).hom :=
      FDComod.hom_ext (LinearMap.ext fun v =>
        ((congrArg₂ (fun x y : PointDerivation k H => x + y) (map_zero (PointDerivation.map π))
          (add_zero v.1)).trans (zero_add v.1)).symm)
    rw [h, Category.assoc, Iso.hom_inv_id_assoc]
    exact FDComod.hom_ext (LinearMap.ext fun v => rfl)
  add_eq_id := by
    refine Eq.trans ?_ (sumIso P hπ hinj hrange).inv_hom_id
    change _ = (sumIso P hπ hinj hrange).inv ≫ (_ ≫ _ + _ ≫ (_ ≫ _ + _ ≫ _))
    simp only [Preadditive.comp_add, Category.assoc]
  form_levi v v' := (LinearMap.congr_fun₂ (leviForm_form hH P F hπ hinj hrange) v v').symm
  form_levi_inl v y := form_eq_zero_of_fixed hH P F y.2 ((hrange _).2 ⟨v, rfl⟩)
  form_levi_inr v y := form_eq_zero_of_fixed_neg hH P F y.2 ((hrange _).2 ⟨v, rfl⟩)
  form_inl y y' := form_eq_zero_of_unipotent hH P F y.2 y'.2
  form_inr y y' := form_eq_zero_of_unipotent hH P F y.2 y'.2

end MainEquivalence.LeviTwist
