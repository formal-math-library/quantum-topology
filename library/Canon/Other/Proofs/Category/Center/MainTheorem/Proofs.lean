import Canon.Other.Proofs.Lemmas.Category.Center.Spherical
import Canon.Other.Proofs.Category.Center.Abelian
import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Modular
import Canon.Other.Proofs.Lemmas.Category.Center.SquaredDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

/-!
# Proof of Müger's theorem on the quantum double

Every object of a spherical fusion category has an induced object in the centre, the biproduct
over the simple objects `A` of `(A ⊗ X) ⊗ Aᘁ` with a half-braiding built from dual bases. Through
these objects one counts the dimension of the centre, shows that its transparent objects are sums
of units, and finds the Gauss sum of the inverse twist.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- Müger's main theorem: the centre of a spherical fusion category of nonzero dimension over an
algebraically closed field is modular, of dimension the square of that of the category, and both
its Gauss sums equal the latter.

Route: departs from the published proof, which passes through a Morita equivalence and the tube
algebra, by using induced objects (`DrinfeldCenter.exists_isInduced_rep`,
`DrinfeldCenter.IsInduced.homEquiv`) in place of both. For its cited results: the twist is
`DrinfeldCenter.ribbonCategory`; semisimplicity and finiteness are by the averaging projector
(`DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero`), not by the Morita equivalence; the
dimension is `DrinfeldCenter.globalDim_eq_sq`, by traces on induced objects; the triviality of the
transparent objects is `DrinfeldCenter.hasTrivialMuegerCentre`; its equivalence with an invertible
S-matrix is `isUnit_sMatrix_iff`; the inverse Gauss sum is
`DrinfeldCenter.sum_inv_balancing_mul_qdim_sq`, by traces on induced objects; the product of the two
Gauss sums is `gaussSum_mul_gaussSumInv`. -/
theorem quantumDouble_modular_proved (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategory C] [IsSpherical C]
    [IsFusionCategory k C] (hdim : globalDim k C ≠ 0) :
    IsSpherical (DrinfeldCenter C) ∧
    HasScalarEnd_o k (𝟙_ (DrinfeldCenter C)) ∧
    IsSemisimpleCategory (DrinfeldCenter C) ∧
    Finite (SimpleClass (DrinfeldCenter C)) ∧
    ∃ (_ : IsFusionCategory k (DrinfeldCenter C)) (_ : Finite (SimpleClass (DrinfeldCenter C)))
      (R : RibbonCategory (DrinfeldCenter C)),
      letI := R
      (∀ X : DrinfeldCenter C,
          (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom) ∧
      globalDim k (DrinfeldCenter C) ≠ 0 ∧
      IsModularCategory k (DrinfeldCenter C) ∧
      globalDim k (DrinfeldCenter C) = globalDim k C ^ 2 ∧
      gaussSum k (DrinfeldCenter C) = globalDim k C ∧
      gaussSumInv k (DrinfeldCenter C) = globalDim k C := by
  have hF := DrinfeldCenter.isFusionCategory_of_globalDim_ne_zero hdim
  have hss := IsMultifusionCategory.toIsSemisimpleCategory k (C := DrinfeldCenter C)
  have hfin := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  refine ⟨inferInstance, inferInstance, hss, hfin, hF, hfin,
    DrinfeldCenter.ribbonCategory (isNondegenerateSpherical_of_isFusionCategory k),
    fun X => congrArg (·.f) (DrinfeldCenter.balancing_comp_drinfeldMorphism X), ?_⟩
  let R := DrinfeldCenter.ribbonCategory (isNondegenerateSpherical_of_isFusionCategory k (C := C))
  have hP := DrinfeldCenter.ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory k (C := C))
  have hglobal := DrinfeldCenter.globalDim_eq_sq (k := k) (C := C)
  have hne : globalDim k (DrinfeldCenter C) ≠ 0 := by rw [hglobal]; exact pow_ne_zero 2 hdim
  let P : PivotalCategory (DrinfeldCenter C) := RibbonCategory.pivotalCategory
  have : IsSpherical (DrinfeldCenter C) := RibbonCategory.isSpherical
  have hM : IsModularCategory k (DrinfeldCenter C) :=
    ⟨fun {_} => (isUnit_sMatrix_iff k).2 ⟨by rwa [← globalDim_eq_sum_qdim_sq],
      DrinfeldCenter.hasTrivialMuegerCentre (k := k)⟩⟩
  have hS := hM.isUnit_sMatrix
  have hinv : gaussSumInv k (DrinfeldCenter C) = globalDim k C := by
    rw [← DrinfeldCenter.sum_inv_balancing_mul_qdim_sq (k := k) (C := C)]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [← DrinfeldCenter.qdim_center, hP]
    rfl
  refine ⟨hne, hM, hglobal, mul_right_cancel₀ hdim ?_, hinv⟩
  have := gaussSum_mul_gaussSumInv hS
  rw [hinv, sphericalDim_eq_globalDim, hglobal, sq] at this
  exact this

end Canon
