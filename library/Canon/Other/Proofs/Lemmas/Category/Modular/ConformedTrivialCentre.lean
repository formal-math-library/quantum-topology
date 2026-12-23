import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionTrivialCentre
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.QuantumInvariant.Broda

/-!
# Conformed ribbon categories with trivial Müger centre

Over every field a ribbon fusion category with split simple objects and trivial Müger centre is 3-
and 4-conformed: the product of its Gauss sums and the value of the coloured Hopf link are both
its dimension, which is not zero.

## Main statements

* `Canon.kirbyHopfValue_eq_sphericalDim`: the value of the coloured Hopf link.
* `Canon.isThreeConformed_of_hasTrivialMuegerCentre`,
  `Canon.isFourConformed_of_hasTrivialMuegerCentre`: the two conditions.
* `Canon.gaussSum_div_sq`: the square of the central charge.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  (hC : HasTrivialMuegerCentre C)
include hC

/-- With a trivial Müger centre the coloured Hopf link has the dimension as value. -/
theorem kirbyHopfValue_eq_sphericalDim : kirbyHopfValue k C = sphericalDim k C := by
  classical
  have := simple_unit k (C := C)
  obtain ⟨e⟩ := SimpleClass.rep_mk (𝟙_ C)
  set u := SimpleClass.mk (𝟙_ C)
  have hu : muegerCentre C u.rep :=
    (muegerCentre C).prop_of_iso e.symm (muegerCentre C).prop_unit
  have horth : ∀ i : SimpleClass C, i ≠ u →
      ∑ t : SimpleClass C, qdim k t.rep * sMatrix k C i t = 0 := fun i hi => by
    by_contra h
    obtain ⟨e'⟩ := hasTrivialMuegerCentre_iff_simple.1 hC i.rep inferInstance
      (muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero k i
        (by rwa [Finset.sum_congr rfl fun t _ => by rw [sMatrix_comm i t]] at h))
    exact hi (SimpleClass.eq_of_iso (e' ≪≫ e.symm))
  calc kirbyHopfValue k C
      = ∑ s : SimpleClass C, qdim k s.rep *
          ∑ t : SimpleClass C, qdim k t.rep * sMatrix k C s t := by
        simp only [kirbyHopfValue, Finset.mul_sum, mul_assoc]
    _ = ∑ t : SimpleClass C, qdim k t.rep ^ 2 := by
        rw [Finset.sum_eq_single u (fun i _ hi => by rw [horth i hi, mul_zero]) (by simp)]
        rw [qdim_congr (k := k) e, qdim_tensorUnit, one_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sMatrix_apply_of_muegerCentre k u t hu, qdim_congr (k := k) e, qdim_tensorUnit,
          one_mul, sq]
    _ = _ := by
        unfold sphericalDim
        congr!

/-- With a trivial Müger centre the product of the Gauss sums is the dimension. -/
theorem sphericalDim_eq_gaussSum_mul_gaussSumInv :
    sphericalDim k C = gaussSum k C * gaussSumInv k C :=
  (gaussSum_mul_gaussSumInv (isUnit_sMatrix_of_hasTrivialMuegerCentre k C hC)).symm

/-- With a trivial Müger centre both Gauss sums are non-zero. -/
theorem isThreeConformed_of_hasTrivialMuegerCentre : IsThreeConformed k C := by
  rw [IsThreeConformed, ← mul_ne_zero_iff, ← sphericalDim_eq_gaussSum_mul_gaussSumInv k C hC]
  exact sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hC

/-- With a trivial Müger centre the category is 4-conformed. -/
theorem isFourConformed_of_hasTrivialMuegerCentre : IsFourConformed k C :=
  ⟨by rw [kirbyHopfValue_eq_sphericalDim k C hC]
      exact sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hC,
    sphericalDim_ne_zero_of_hasTrivialMuegerCentre k C hC⟩

/-- With a trivial Müger centre the square of the central charge is the ratio of the Gauss
sums. -/
theorem gaussSum_div_sq (D : k) (hD : D ^ 2 = sphericalDim k C) :
    (gaussSum k C / D) ^ 2 = gaussSum k C / gaussSumInv k C := by
  have h := isThreeConformed_of_hasTrivialMuegerCentre k C hC
  rw [div_pow, hD, sphericalDim_eq_gaussSum_mul_gaussSumInv k C hC, sq]
  field_simp [h.1, h.2]

end Canon
