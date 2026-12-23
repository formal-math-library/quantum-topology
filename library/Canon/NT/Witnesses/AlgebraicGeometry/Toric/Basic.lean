import Canon.AlgebraicGeometry.Toric.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

open CategoryTheory MonoidalCategory

namespace NT.Witnesses.AlgebraicGeometry.Toric.Basic

open _root_.AlgebraicGeometry

variable (k : Type) [Field k]

/-- `k[M] ≅ k[T, T⁻¹]` for `M = Hom(ℤ, ℤ)`, via `m ↦ m(1)`. -/
noncomputable def charRingEquiv :
    AddMonoidAlgebra k (Module.Dual ℤ ℤ) ≃+* LaurentPolynomial k :=
  AddMonoidAlgebra.mapDomainRingEquiv k (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toAddEquiv

instance : IsDomain (LaurentPolynomial k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors
    (M := Submonoid.powers (Polynomial.X : Polynomial k)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

instance : IsIntegrallyClosed (LaurentPolynomial k) :=
  isIntegrallyClosed_of_isLocalization _ (Submonoid.powers (Polynomial.X : Polynomial k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

instance : IsDomain (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) :=
  (charRingEquiv k).toMulEquiv.isDomain _

instance : IsIntegrallyClosed (AddMonoidAlgebra k (Module.Dual ℤ ℤ)) :=
  IsIntegrallyClosed.of_equiv (charRingEquiv k).symm

instance : AddMonoid.FG (Module.Dual ℤ ℤ) :=
  AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)

/-- Every stalk of `T = Spec k[M]` is an integrally closed domain. -/
theorem splitTorus_isNormal (x : (splitTorus k ℤ).left) :
    IsDomain ((splitTorus k ℤ).left.presheaf.stalk x) ∧
      IsIntegrallyClosed ((splitTorus k ℤ).left.presheaf.stalk x) := by
  let R := CommRingCat.of (AddMonoidAlgebra k (Module.Dual ℤ ℤ))
  let p : PrimeSpectrum R := x
  let S := (Spec R).presheaf.stalk p
  let _ : Algebra R S := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  have hle := p.asIdeal.primeCompl_le_nonZeroDivisors
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors S hle,
    isIntegrallyClosed_of_isLocalization S _ hle⟩

attribute [local instance] ModObj.regular

/-- The orbit map of the unit under the regular action is the identity. -/
theorem orbitMap_one : orbitMap (N := ℤ) (X := splitTorus k ℤ) MonObj.one = 𝟙 _ := by
  change (ρ_ _).inv ≫ (_ ◁ MonObj.one) ≫ MonObj.mul = _
  rw [MonObj.mul_one, Iso.inv_hom_id]

/-- The torus `𝔾_m = T_ℤ = Spec k[M]` over a field `k`, acting on itself by multiplication with
base point `1`: the toric variety `X_{0}` of the fan `{0}` in `ℝ`. -/
noncomputable def gmToricVariety : ToricVariety k ℤ where
  X := splitTorus k ℤ
  action := ModObj.regular _
  isSeparated := by
    show IsSeparated (Spec _ ↘ Spec _)
    infer_instance
  locallyOfFiniteType := by
    show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k _)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    exact AddMonoidAlgebra.finiteType_of_fg k _
  quasiCompact := by
    show QuasiCompact (Spec _ ↘ Spec _)
    infer_instance
  isNormal := splitTorus_isNormal k
  basepoint := MonObj.one
  isOpenImmersion_orbitMap := by rw [orbitMap_one, Over.id_left]; infer_instance
  dense_range_orbitMap := by rw [orbitMap_one]; simp

/-- The torus `𝔾_m` over `ℚ`, acting on itself with base point `1`, as a toric variety with
cocharacter lattice `N = ℤ` (Scholze, *Perfectoid spaces*, §8, Definition 8.1, p. 44; the toric
variety `X_Σ` of the fan `Σ = {0}`). -/
noncomputable def torusGmRat : ToricVariety ℚ ℤ :=
  gmToricVariety ℚ

end NT.Witnesses.AlgebraicGeometry.Toric.Basic
