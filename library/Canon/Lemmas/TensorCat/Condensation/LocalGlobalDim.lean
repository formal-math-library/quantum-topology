/-
The global dimension of the category of local modules.
-/
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.DeligneGlobalDim
import Canon.Lemmas.TensorCat.FreeMod.GlobalDim
import Canon.Lemmas.TensorCat.GlobalDimCenter

/-!
# The global dimension of the local modules over a condensable algebra

Let `C` be a braided fusion category with trivial Müger centre over an algebraically closed
field of characteristic zero, with a ribbon structure `θ`, and let `A` be a condensable algebra
of `C` with `θ_A = 𝟙`.

* `TensorCat.LocalMod.globalDim_mul_sq_ribbonScalarDim`: the global dimension of the local
  modules times the square of the dimension of `A` is the global dimension of `C`.  The
  Drinfeld centre of the modules is the Deligne product of `C` and the local modules, and its
  global dimension is the square of that of the modules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C]
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Linear k C] [MonoidalLinear k C]
  [IsFusion k C] [RightRigidCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The global dimension of the local modules.**  For a condensable algebra `A` with
`θ_A = 𝟙` of a braided fusion category `C` with trivial Müger centre and a ribbon structure
`θ`, the global dimension of the category of local modules, for any choice of its duals, times
the square of the dimension of `A` is the global dimension of `C`. -/
theorem globalDim_mul_sq_ribbonScalarDim [RightRigidCategory (LocalMod A)] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (hM : HasTrivialMugerCenter C) (hA : IsCondensable k A)
    (hA' : θ.hom.app A = 𝟙 A) :
    globalDim k (LocalMod A) * ribbonScalarDim k θ A ^ 2 = globalDim k C := by
  have hP : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  have hL : IsFusion k (LocalMod A) := isFusion_of_isNondegenerate k hM hA
  obtain ⟨hZ, -⟩ := ProjMod.isFusion_drinfeldCenter k hA
  obtain ⟨hrig⟩ := IsMultitensor.rigid (k := k) (C := DrinfeldCenter (ProjMod A))
  let _ : RightRigidCategory (DrinfeldCenter (ProjMod A)) := hrig.toRightRigidCategory
  have h1 := globalDim_eq_mul_of_isDeligneProduct
    (isDeligneProduct_central_prod_centerLift k hM hA)
  rw [globalDim_drinfeldCenter_eq_sq k (ProjMod A)] at h1
  have h2 := ProjMod.globalDim_mul_ribbonScalarDim hθ hA hA'
  have h0 : globalDim k C ≠ 0 := by
    classical
    have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    simp_rw [fun a : SimpleClass C => squaredNorm_eq_squaredNormOf k a.out
      (nonempty_iso_rightDual_rightDual k a.out).some, squaredNormOf_eq]
    exact sum_endScalar_quantumTrace_mul_ne_zero k fun a =>
      (nonempty_iso_rightDual_rightDual k a.out).some
  refine mul_left_cancel₀ h0 ?_
  rw [← _root_.mul_assoc, ← h1, ← mul_pow, h2, sq]

end LocalMod

end TensorCat
