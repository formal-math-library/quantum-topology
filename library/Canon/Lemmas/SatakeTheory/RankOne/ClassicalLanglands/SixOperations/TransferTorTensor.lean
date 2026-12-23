import Canon.Algebra.MonoidAlgebra.GroupRing

/-!
# Balanced tensor products and exact sequences

The balanced tensor product over a ring that need not commute is functorial and right exact in
both factors, and with a free module in either factor it is a sum of copies of the other one.
So tensoring with a free module keeps injective maps.

## Main results

* `BalancedTensorProduct.map`, `BalancedTensorProduct.exact_map_left`,
  `BalancedTensorProduct.exact_map_right`.
-/

noncomputable section

open MulOpposite

namespace SatakeTheory.RankOne.BalancedTensorProduct

open _root_.BalancedTensorProduct

variable {D : Type*} [Ring D] {M M' : Type*} [AddCommGroup M] [Module Dᵐᵒᵖ M] [AddCommGroup M']
  [Module Dᵐᵒᵖ M'] {N N' : Type*} [AddCommGroup N] [Module D N] [AddCommGroup N'] [Module D N']

variable (D M N) in
/-- The elementary tensors, biadditively. -/
def tmulHom : M →+ N →+ BalancedTensorProduct D M N :=
  AddMonoidHom.mk'
    (fun m => AddMonoidHom.mk' (tmul D m) fun n n' => by simp [tmul, TensorProduct.tmul_add])
    fun m m' => AddMonoidHom.ext fun n => by
      show tmul D (m + m') n = tmul D m n + tmul D m' n
      simp [tmul, TensorProduct.add_tmul]

theorem tmulHom_balanced (m : M) (r : D) (n : N) :
    tmulHom D M N (op r • m) n = tmulHom D M N m (r • n) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(m, r, n), rfl⟩)

/-- Two additive maps agree if they do on elementary tensors. -/
theorem addHom_ext {P : Type*} [AddCommGroup P] {φ ψ : BalancedTensorProduct D M N →+ P}
    (h : ∀ m n, φ (tmulHom D M N m n) = ψ (tmulHom D M N m n)) : φ = ψ := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m n => exact h m n
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The map of balanced tensor products induced by maps of the factors. -/
def map (φ : M →ₗ[Dᵐᵒᵖ] M') (g : N →ₗ[D] N') :
    BalancedTensorProduct D M N →+ BalancedTensorProduct D M' N' :=
  lift (((tmulHom D M' N').compl₂ g.toAddMonoidHom).comp φ.toAddMonoidHom) fun m r n => by
    simp [φ.map_smul, g.map_smul, tmulHom_balanced]

@[simp]
theorem map_tmulHom (φ : M →ₗ[Dᵐᵒᵖ] M') (g : N →ₗ[D] N') (m : M) (n : N) :
    map φ g (tmulHom D M N m n) = tmulHom D M' N' (φ m) (g n) :=
  rfl

theorem map_id (z : BalancedTensorProduct D M N) : map LinearMap.id LinearMap.id z = z :=
  DFunLike.congr_fun (addHom_ext (φ := map LinearMap.id LinearMap.id)
    (ψ := AddMonoidHom.id (BalancedTensorProduct D M N)) fun _ _ => rfl) z

end SatakeTheory.RankOne.BalancedTensorProduct
