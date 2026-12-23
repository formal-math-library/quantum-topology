/-
The Cartan involution as a braided functor on the weight modules of the unrolled quantum group.
-/
import Canon.Lemmas.QuantumGroup.UnrolledCartan
import Canon.QuantumGroup.UnrolledBraiding
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The Cartan involution on weight modules of `U_q^H sl(2)`

The Cartan involution of the unrolled quantum group reverses the coproduct. So the twist of weight
modules by the involution carries `Y ⊗ X` to the product of the twists of `X` and `Y`, by the flip,
and it carries the R-matrix to the R-matrix. Composed with the braiding it is a braided functor of
the category of weight modules to itself, the identity on the underlying maps.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.cartanFlip r`: the twist, as a functor from the monoidal
  opposite.
* `QuantumGroup.UnrolledSl2.WeightModuleB.cartan r`: the twist, as a braided functor.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable (r : ℕ) [NeZero r]

/-- The twist of weight modules by the Cartan involution, from the monoidal opposite. -/
def cartanFlip : (WeightModuleB r)ᴹᵒᵖ ⥤ WeightModuleB r :=
  unmopFunctor _ ⋙ cartanSubFunctor (isWeightModule r) cartanTwist_weight_conditions

variable {r}

omit [NeZero r] in
/-- The flip of two tensor factors commutes with the action after a twist. -/
theorem isRepHom_comm_cartan (X Y : WeightModuleB r) :
    Hopf.IsRepHom
      (Hopf.tensorRep (cartanTwist r X.obj).ρ (cartanTwist r Y.obj).ρ)
      ((Hopf.tensorRep Y.obj.ρ X.obj.ρ).comp (cartanInvolution r))
      (TensorProduct.comm ℂ X.obj.V Y.obj.V).toLinearMap := by
  refine isRepHom_of_generators ?_ ?_ ?_ ?_ ?_ <;> refine TensorProduct.ext' fun x y => ?_
  · change _ = Hopf.tensorRep Y.obj.ρ X.obj.ρ (cartanInvolution r E) (y ⊗ₜ x)
    rw [cartanInvolution_E, tensorRep_E, tensorRep_F, cartanTwist_E, cartanTwist_E, cartanTwist_K]
    simp [add_comm]
  · change _ = Hopf.tensorRep Y.obj.ρ X.obj.ρ (cartanInvolution r F) (y ⊗ₜ x)
    rw [cartanInvolution_F, tensorRep_E, tensorRep_F, cartanTwist_F, cartanTwist_F,
      cartanTwist_Kinv]
    simp [add_comm]
  · change _ = Hopf.tensorRep Y.obj.ρ X.obj.ρ (cartanInvolution r K) (y ⊗ₜ x)
    rw [cartanInvolution_K, tensorRep_K, tensorRep_Kinv, cartanTwist_K, cartanTwist_K]
    simp
  · change _ = Hopf.tensorRep Y.obj.ρ X.obj.ρ (cartanInvolution r Kinv) (y ⊗ₜ x)
    rw [cartanInvolution_Kinv, tensorRep_K, tensorRep_Kinv, cartanTwist_Kinv, cartanTwist_Kinv]
    simp
  · change _ = Hopf.tensorRep Y.obj.ρ X.obj.ρ (cartanInvolution r H) (y ⊗ₜ x)
    rw [cartanInvolution_H, map_neg, tensorRep_H, tensorRep_H, cartanTwist_H, cartanTwist_H]
    simp [add_comm, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

omit [NeZero r] in
/-- The trivial module is its own twist. -/
theorem isRepHom_refl_cartan :
    Hopf.IsRepHom (Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r)))
      ((Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r))).comp (cartanInvolution r))
      (LinearEquiv.refl ℂ ℂ).toLinearMap := by
  refine isRepHom_of_generators ?_ ?_ ?_ ?_ ?_ <;> refine LinearMap.ext fun x => ?_
  · change Hopf.trivialRep ℂ _ E x = Hopf.trivialRep ℂ _ (cartanInvolution r E) x
    rw [cartanInvolution_E, trivialRep_E, trivialRep_F]
  · change Hopf.trivialRep ℂ _ F x = Hopf.trivialRep ℂ _ (cartanInvolution r F) x
    rw [cartanInvolution_F, trivialRep_E, trivialRep_F]
  · change Hopf.trivialRep ℂ _ K x = Hopf.trivialRep ℂ _ (cartanInvolution r K) x
    rw [cartanInvolution_K, trivialRep_K, trivialRep_Kinv]
  · change Hopf.trivialRep ℂ _ Kinv x = Hopf.trivialRep ℂ _ (cartanInvolution r Kinv) x
    rw [cartanInvolution_Kinv, trivialRep_K, trivialRep_Kinv]
  · change Hopf.trivialRep ℂ _ H x = Hopf.trivialRep ℂ _ (cartanInvolution r H) x
    rw [cartanInvolution_H, map_neg, trivialRep_H, neg_zero]

instance : (cartanFlip r).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (isWeightModule r).isoMk
        (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl ℂ ℂ) isRepHom_refl_cartan)
      μIso := fun X Y => (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
        (TensorProduct.comm ℂ X.unmop.obj.V Y.unmop.obj.V) (isRepHom_comm_cartan _ _))
      μIso_hom_natural_left := fun f X' => by
        apply ObjectProperty.hom_ext
        apply Hopf.FDRep.hom_ext
        exact TensorProduct.ext' fun _ _ => rfl
      μIso_hom_natural_right := fun X' f => by
        apply ObjectProperty.hom_ext
        apply Hopf.FDRep.hom_ext
        exact TensorProduct.ext' fun _ _ => rfl
      associativity := fun X Y Z => by
        apply ObjectProperty.hom_ext
        apply Hopf.FDRep.hom_ext
        exact TensorProduct.ext_threefold fun _ _ _ => rfl
      left_unitality := fun X => by
        apply ObjectProperty.hom_ext
        apply Hopf.FDRep.hom_ext
        exact TensorProduct.ext' fun _ _ => rfl
      right_unitality := fun X => by
        apply ObjectProperty.hom_ext
        apply Hopf.FDRep.hom_ext
        exact TensorProduct.ext' fun _ _ => rfl }

omit [NeZero r] in
/-- The R-matrix of two twisted modules is the R-matrix of the modules in the opposite order. -/
theorem rMatrix_cartan (X Y : WeightModuleB r) :
    rMatrix ((cartanFlip r).obj ⟨X⟩) ((cartanFlip r).obj ⟨Y⟩) =
      (TensorProduct.comm ℂ Y.obj.V X.obj.V).toLinearMap ∘ₗ rMatrix Y X ∘ₗ
        (TensorProduct.comm ℂ X.obj.V Y.obj.V).toLinearMap := by
  refine Module.End.ext_tmul_of_iSup_eigenspace X.iSup_eigenspace Y.iSup_eigenspace
    fun μ ν x y hx hy => ?_
  have hx' : ((cartanFlip r).obj ⟨X⟩).obj.ρ H x = (-μ) • x := by
    change (cartanTwist r X.obj).ρ H x = _
    rw [cartanTwist_H, LinearMap.neg_apply, hx, neg_smul]
  have hy' : ((cartanFlip r).obj ⟨Y⟩).obj.ρ H y = (-ν) • y := by
    change (cartanTwist r Y.obj).ρ H y = _
    rw [cartanTwist_H, LinearMap.neg_apply, hy, neg_smul]
  refine (rMatrix_apply_tmul hx' hy').trans ?_
  change _ = TensorProduct.comm ℂ Y.obj.V X.obj.V (rMatrix Y X (y ⊗ₜ[ℂ] x))
  rw [rMatrix_apply_tmul hy hx, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, TensorProduct.comm_tmul]
  change _ • (((cartanTwist r X.obj).ρ E ^ n) x ⊗ₜ[ℂ] ((cartanTwist r Y.obj).ρ F ^ n) y) = _
  rw [cartanTwist_E, cartanTwist_F]
  congr 3
  ring

instance : (cartanFlip r).Braided where
  braided X Y := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    refine LinearMap.ext fun z => ?_
    refine Eq.trans (LinearMap.congr_fun (rMatrix_cartan X.unmop Y.unmop) z).symm ?_
    exact ((TensorProduct.comm ℂ X.unmop.obj.V Y.unmop.obj.V).symm_apply_apply _).symm

variable (r) in
/-- The twist of weight modules by the Cartan involution, with the braiding as tensor structure. -/
def cartan : WeightModuleB r ⥤ WeightModuleB r :=
  mopFunctor _ ⋙ cartanFlip r

instance : (cartan r).Braided :=
  inferInstanceAs (mopFunctor _ ⋙ cartanFlip r).Braided

end QuantumGroup.UnrolledSl2.WeightModuleB
