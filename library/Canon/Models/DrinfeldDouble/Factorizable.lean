import Canon.Models.DrinfeldDouble.RMatrix

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

theorem rid_map_comm_rMatrix_mul_rMatrix_apply (f : Module.Dual k (GroupDouble k G))
    (p : G × G) :
    (TensorProduct.rid k (GroupDouble k G) (TensorProduct.map LinearMap.id f
      (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G)) : G × G → k) p =
      f (single k p.2 (p.2⁻¹ * p.1 * p.2)) := by
  rw [comm_rMatrix_mul_rMatrix]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
    sum_apply', smul_apply, single_apply]
  rw [Finset.sum_eq_single p.2, Finset.sum_eq_single (p.2⁻¹ * p.1 * p.2)]
  · have e : p.2 * (p.2⁻¹ * p.1 * p.2) * p.2⁻¹ = p.1 := by group
    rw [e, if_pos rfl, mul_one]
  · intro h _ hh
    rw [if_neg, mul_zero]
    intro heq
    apply hh
    have h1 : p.1 = p.2 * h * p.2⁻¹ := congrArg Prod.fst heq
    rw [h1]; group
  · simp
  · intro g _ hg
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg, mul_zero]
    intro heq
    exact hg (congrArg Prod.snd heq).symm
  · simp

variable (k) in
/-- The coefficient of `δ_{p.1} p.2`, a functional on `D(G)`. -/
noncomputable def coeff (p : G × G) : Module.Dual k (GroupDouble k G) :=
  LinearMap.proj (R := k) (φ := fun _ : G × G => k) p

theorem coeff_apply (p : G × G) (x : GroupDouble k G) : coeff k p x = (x : G × G → k) p := rfl

/-- The inverse of `f ↦ (id ⊗ f)(R₂₁ R)`: `y ↦ (δ_g h ↦ y(g h g⁻¹, g))`. -/
noncomputable def drinfeldReshetikhinInv (y : GroupDouble k G) :
    Module.Dual k (GroupDouble k G) :=
  ∑ q : G × G, (y : G × G → k) (q.1 * q.2 * q.1⁻¹, q.1) • coeff k q

theorem drinfeldReshetikhinInv_single (y : GroupDouble k G) (a b : G) :
    drinfeldReshetikhinInv y (single k a b) = (y : G × G → k) (a * b * a⁻¹, a) := by
  simp only [drinfeldReshetikhinInv, LinearMap.sum_apply, LinearMap.smul_apply, coeff_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (a, b)]
  · rw [single_apply, if_pos rfl, mul_one]
  · intro q _ hq
    rw [single_apply, if_neg hq, mul_zero]
  · simp

/-- `f ↦ (id ⊗ f)(R₂₁ R)` is a bijection `D(G)* → D(G)`. -/
theorem bijective_rid_map_comm_rMatrix_mul_rMatrix :
    Function.Bijective fun f : Module.Dual k (GroupDouble k G) =>
      TensorProduct.rid k (GroupDouble k G) (TensorProduct.map LinearMap.id f
        (TensorProduct.comm k _ _ (rMatrix k G) * rMatrix k G)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨drinfeldReshetikhinInv, ?_, ?_⟩
  · intro f
    refine linearMap_ext fun a b => ?_
    rw [drinfeldReshetikhinInv_single]
    dsimp only
    rw [rid_map_comm_rMatrix_mul_rMatrix_apply]
    congr 2; dsimp only; group
  · intro y
    funext p
    dsimp only
    rw [rid_map_comm_rMatrix_mul_rMatrix_apply, drinfeldReshetikhinInv_single]
    have e : p.2 * (p.2⁻¹ * p.1 * p.2) * p.2⁻¹ = p.1 := by group
    rw [e]

end HopfAlgebra.GroupDouble
