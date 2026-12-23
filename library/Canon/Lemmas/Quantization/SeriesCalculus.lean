import Canon.Algebra.Lie.Bialgebra.Quantization
import Canon.Lemmas.FormalHom.Basic

/-!
# Calculus of sequences of linear maps

The composition `FormalLinearMap.seriesComp`, the tensor product `FormalLinearMap.seriesTensor`
and the constant sequences `FormalLinearMap.seriesConst` in which the structure maps of a
`QUEAlgebra` are written satisfy the rules of composition and tensor product of maps of formal
power series.

## Main results

* `FormalLinearMap.seriesComp_assoc`: composition is associative.
* `FormalLinearMap.seriesTensor_comp_seriesTensor`: the tensor product respects composition.
* `FormalLinearMap.assoc_seriesTensor`: the reassociation is natural.
-/

noncomputable section

open scoped TensorProduct

namespace FormalLinearMap

variable {k : Type*} [CommRing k] {V W X Y V' W' X' V'' W'' : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
  [AddCommGroup X'] [Module k X'] [AddCommGroup V''] [Module k V''] [AddCommGroup W'']
  [Module k W'']

/-- The composition of sequences is the composition of formal series of linear maps. -/
theorem seriesComp_eq_comp (f : ℕ → W →ₗ[k] X) (g : ℕ → V →ₗ[k] W) :
    seriesComp f g = FormalHom.comp f g := rfl

/-- The sequence of a single linear map is its constant formal series. -/
theorem seriesConst_eq_const (f : V →ₗ[k] W) : seriesConst f = FormalHom.const f := by
  funext n
  rcases n with _ | n <;> simp [seriesConst]

/-- Composition of sequences is associative. -/
theorem seriesComp_assoc (h : ℕ → X →ₗ[k] Y) (g : ℕ → W →ₗ[k] X) (f : ℕ → V →ₗ[k] W) :
    seriesComp (seriesComp h g) f = seriesComp h (seriesComp g f) :=
  FormalHom.comp_assoc h g f

/-- Composing with a single linear map on the left acts on each term. -/
theorem seriesConst_seriesComp (g : W →ₗ[k] X) (f : ℕ → V →ₗ[k] W) :
    seriesComp (seriesConst g) f = fun n => g ∘ₗ f n := by
  rw [seriesConst_eq_const]
  exact FormalHom.const_comp g f

/-- Composing with a single linear map on the right acts on each term. -/
theorem seriesComp_seriesConst (g : ℕ → W →ₗ[k] X) (f : V →ₗ[k] W) :
    seriesComp g (seriesConst f) = fun n => g n ∘ₗ f := by
  rw [seriesConst_eq_const]
  exact FormalHom.comp_const g f

/-- The identity sequence is a left unit. -/
theorem id_seriesComp (f : ℕ → V →ₗ[k] W) : seriesComp (seriesConst LinearMap.id) f = f := by
  rw [seriesConst_seriesComp]
  rfl

/-- The identity sequence is a right unit. -/
theorem seriesComp_id (f : ℕ → V →ₗ[k] W) : seriesComp f (seriesConst LinearMap.id) = f := by
  rw [seriesComp_seriesConst]
  rfl

/-- The composite of two single linear maps. -/
theorem seriesConst_seriesComp_seriesConst (g : W →ₗ[k] X) (f : V →ₗ[k] W) :
    seriesComp (seriesConst g) (seriesConst f) = seriesConst (g ∘ₗ f) := by
  rw [seriesConst_eq_const, seriesConst_eq_const, seriesConst_eq_const]
  exact FormalHom.const_comp_const g f

/-- Composition is additive in the right factor. -/
theorem seriesComp_sub (g : ℕ → W →ₗ[k] X) (f f' : ℕ → V →ₗ[k] W) :
    seriesComp g (f - f') = seriesComp g f - seriesComp g f' := by
  funext n
  simp [seriesComp, LinearMap.comp_sub, Finset.sum_sub_distrib]

/-- Composition is additive in the left factor. -/
theorem sub_seriesComp (g g' : ℕ → W →ₗ[k] X) (f : ℕ → V →ₗ[k] W) :
    seriesComp (g - g') f = seriesComp g f - seriesComp g' f := by
  funext n
  simp [seriesComp, LinearMap.sub_comp, Finset.sum_sub_distrib]

/-- The tensor product of sequences is subtractive in the left factor. -/
theorem sub_seriesTensor (f f' : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') :
    seriesTensor (f - f') g = seriesTensor f g - seriesTensor f' g := by
  funext n
  simp only [seriesTensor, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => TensorProduct.ext' fun v w => ?_
  simp [TensorProduct.sub_tmul]

/-- The tensor product of sequences is subtractive in the right factor. -/
theorem seriesTensor_sub (f : ℕ → V →ₗ[k] W) (g g' : ℕ → V' →ₗ[k] W') :
    seriesTensor f (g - g') = seriesTensor f g - seriesTensor f g' := by
  funext n
  simp only [seriesTensor, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => TensorProduct.ext' fun v w => ?_
  simp [TensorProduct.tmul_sub]

/-- The tensor product of two sequences is a composite of sequences tensored with identities. -/
theorem seriesTensor_eq_comp (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') :
    seriesTensor f g = FormalHom.comp (FormalHom.rTensor W' f) (FormalHom.lTensor V g) := by
  funext n
  rw [FormalHom.comp_apply]
  refine Finset.sum_congr rfl fun p _ => TensorProduct.ext' fun v w => ?_
  simp [FormalHom.rTensor, FormalHom.lTensor]

/-- The tensor product with an identity sequence on the right. -/
theorem seriesTensor_id (f : ℕ → V →ₗ[k] W) :
    seriesTensor f (seriesConst (LinearMap.id : V' →ₗ[k] V')) = FormalHom.rTensor V' f := by
  rw [seriesTensor_eq_comp, seriesConst_eq_const, FormalHom.lTensor_const_id,
    FormalHom.comp_const_id]

/-- The tensor product with an identity sequence on the left. -/
theorem id_seriesTensor (g : ℕ → V' →ₗ[k] W') :
    seriesTensor (seriesConst (LinearMap.id : V →ₗ[k] V)) g = FormalHom.lTensor V g := by
  rw [seriesTensor_eq_comp, seriesConst_eq_const, FormalHom.rTensor_const_id,
    FormalHom.const_id_comp]

/-- The tensor product of two single linear maps. -/
theorem seriesTensor_seriesConst (f : V →ₗ[k] W) (g : V' →ₗ[k] W') :
    seriesTensor (seriesConst f) (seriesConst g) = seriesConst (TensorProduct.map f g) := by
  rw [seriesTensor_eq_comp, seriesConst_eq_const, seriesConst_eq_const, seriesConst_eq_const,
    FormalHom.rTensor_const, FormalHom.lTensor_const, FormalHom.const_comp_const]
  exact congrArg _ (TensorProduct.ext' fun v w => by simp)

/-- The tensor product of sequences respects composition. -/
theorem seriesTensor_comp_seriesTensor (f' : ℕ → W →ₗ[k] X) (f : ℕ → V →ₗ[k] W)
    (g' : ℕ → W' →ₗ[k] X') (g : ℕ → V' →ₗ[k] W') :
    seriesComp (seriesTensor f' g') (seriesTensor f g) =
      seriesTensor (seriesComp f' f) (seriesComp g' g) := by
  simp only [seriesTensor_eq_comp, seriesComp_eq_comp, FormalHom.rTensor_comp,
    FormalHom.lTensor_comp, FormalHom.comp_assoc]
  congr 1
  rw [← FormalHom.comp_assoc, ← FormalHom.rTensor_comp_lTensor, FormalHom.comp_assoc]

/-- The reassociation of three factors is natural. -/
theorem assoc_seriesTensor (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') (h : ℕ → V'' →ₗ[k] W'') :
    seriesComp (seriesConst (TensorProduct.assoc k W W' W'').toLinearMap)
        (seriesTensor (seriesTensor f g) h) =
      seriesComp (seriesTensor f (seriesTensor g h))
        (seriesConst (TensorProduct.assoc k V V' V'').toLinearMap) := by
  simp only [seriesTensor_eq_comp, seriesComp_eq_comp, seriesConst_eq_const,
    FormalHom.rTensor_comp, FormalHom.lTensor_comp]
  simp only [← FormalHom.comp_assoc]
  rw [FormalHom.assoc_rTensor_rTensor]
  simp only [FormalHom.comp_assoc]
  congr 1
  simp only [← FormalHom.comp_assoc]
  rw [FormalHom.assoc_rTensor_lTensor]
  simp only [FormalHom.comp_assoc]
  congr 1
  exact FormalHom.assoc_lTensor h

/-- The left unit identification is natural. -/
theorem lid_seriesTensor (f : ℕ → V →ₗ[k] W) :
    seriesComp (seriesConst (TensorProduct.lid k W).toLinearMap)
        (seriesTensor (seriesConst LinearMap.id) f) =
      seriesComp f (seriesConst (TensorProduct.lid k V).toLinearMap) := by
  rw [id_seriesTensor, seriesConst_eq_const, seriesConst_eq_const]
  exact FormalHom.lid_lTensor f

/-- The right unit identification is natural. -/
theorem rid_seriesTensor (f : ℕ → V →ₗ[k] W) :
    seriesComp (seriesConst (TensorProduct.rid k W).toLinearMap)
        (seriesTensor f (seriesConst LinearMap.id)) =
      seriesComp f (seriesConst (TensorProduct.rid k V).toLinearMap) := by
  rw [seriesTensor_id, seriesConst_eq_const, seriesConst_eq_const]
  exact FormalHom.rid_rTensor f

end FormalLinearMap

end
