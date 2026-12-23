import Canon.Lemmas.QuantumGroup.HalfTwist.Operator
import Canon.Lemmas.QuantumGroup.HighestWeight.SignTwist
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.Lemmas.QuantumGroup.KMatrix.Sl2Coproduct
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# The half-twist of a tensor product

Let `V`, `W` be finite-dimensional modules of type 1 of a quantum group of finite type, and let
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`.  Lusztig's operators satisfy `T_i (u ⊗ w) = T_i u ⊗ T_i w` if `E_i`
kills the weight vector `u`.  So the half-twist satisfies `X (v ⊗ w) = q ^ (x, y) (X v ⊗ X w)` for
`w` of weight `y` and `v` of weight `x` killed by every `E_i`.

## Main results

* `QuantumGroup.Uq.lusztigT_tmul_of_E_smul_eq_zero`: Lusztig's operators on a tensor product.
* `QuantumGroup.HalfTwist.operator_tmul`: the half-twist of a tensor product.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IsSl2WeightModule

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  {v : kˣ} {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- A module over quantum `sl₂` with finitely many weights, read on an isomorphic vector space. -/
theorem conj (h : IsSl2WeightModule v E F K K' P) (e : V ≃ₗ[k] V') :
    IsSl2WeightModule v (e.conjAlgEquiv k E) (e.conjAlgEquiv k F) (e.conjAlgEquiv k K)
      (e.conjAlgEquiv k K') fun n => e.conjAlgEquiv k (P n) where
  not_root := h.not_root
  K_mul_K' := by rw [← map_mul, h.K_mul_K', map_one]
  K'_mul_K := by rw [← map_mul, h.K'_mul_K, map_one]
  K_mul_E := by rw [← map_mul, h.K_mul_E, map_smul, map_mul]
  K_mul_F := by rw [← map_mul, h.K_mul_F, map_smul, map_mul]
  E_mul_F := by rw [← map_mul, ← map_mul, ← map_sub, h.E_mul_F, map_smul, map_sub]
  proj_mul m n := by rw [← map_mul, h.proj_mul, apply_ite (e.conjAlgEquiv k), map_zero]
  proj_finite := h.proj_finite.subset fun n hn h0 => hn (by rw [h0, map_zero])
  proj_sum := by
    rw [← map_one (e.conjAlgEquiv k), ← h.proj_sum]
    exact (map_finsum (e.conjAlgEquiv k) h.proj_finite).symm
  K_mul_proj n := by rw [← map_mul, h.K_mul_proj, map_smul]

/-- The braid element, read on an isomorphic vector space. -/
theorem braidElt_conj_apply (h : IsSl2WeightModule v E F K K' P) (e : V ≃ₗ[k] V') (x : V) :
    braidElt v (dividedPowerB v (e.conjAlgEquiv k E)) (dividedPowerB v (e.conjAlgEquiv k F))
        (fun n => e.conjAlgEquiv k (P n)) (e x) =
      e (braidElt v (dividedPowerB v E) (dividedPowerB v F) P x) := by
  have hF : ∀ n x, dividedPowerB v (e.conjAlgEquiv k F) n (e x) = e (dividedPowerB v F n x) := by
    intro n x
    refine (LinearMap.congr_fun (map_dividedPower v F
      (e.conjAlgEquiv k).toAlgHom n).symm (e x)).trans ?_
    exact congrArg (fun y => e (dividedPowerB v F n y)) (e.symm_apply_apply x)
  refine LinearMap.congr_fun (h.linearMap_ext_string (A := _ ∘ₗ e.toLinearMap)
    (B := e.toLinearMap ∘ₗ _) fun N η hη hEη j hj => ?_) x
  have hη' : e.conjAlgEquiv k K (e η) = (v : k) ^ (N : ℤ) • e η := by simp [hη]
  have hEη' : e.conjAlgEquiv k E (e η) = 0 := by simp [hEη]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hF, (h.conj e).braidElt_apply_string hη' hEη' hj, h.braidElt_apply_string hη hEη hj,
    map_smul, hF]

end IsSl2WeightModule

namespace Uq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
  [Module (Uq k q (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W]
  [FiniteDimensional k V] [FiniteDimensional k W]

/-- **Lusztig's operator on a tensor product**: `T_i (u ⊗ w) = T_i u ⊗ T_i w` for the weight vectors
`u` that `E_i` kills, where `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem lusztigT_tmul_of_E_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hV : IsTypeOne q (RootDatum.rootLattice C) V) (hW : IsTypeOne q (RootDatum.rootLattice C) W)
    (i : I) {x : I → ℤ} {u : V}
    (hu : u ∈ weightSpace q (RootDatum.rootLattice C) V (C.weight x))
    (hE : E k q (RootDatum.rootLattice C) i • u = 0) (w : W) :
    lusztigT q (RootDatum.rootLattice C) (RepModule (Hopf.tensorRep
        (A := Uq k q (RootDatum.rootLattice C)) (Algebra.lsmul k k V) (Algebra.lsmul k k W))) i
        (RepModule.of _ (u ⊗ₜ w)) =
      RepModule.of _ (lusztigT q (RootDatum.rootLattice C) V i u ⊗ₜ
        lusztigT q (RootDatum.rootLattice C) W i w) := by
  have hV' := iSup_weightSpace_eq_top_of_isTypeOne hV
  have hW' := iSup_weightSpace_eq_top_of_isTypeOne hW
  have hM := iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_tensorRep hq hV hW)
  have : FiniteDimensional k (RepModule (Hopf.tensorRep (A := Uq k q (RootDatum.rootLattice C))
      (Algebra.lsmul k k V) (Algebra.lsmul k k W))) :=
    inferInstanceAs (FiniteDimensional k (V ⊗[k] W))
  obtain ⟨P₁, h₁⟩ := exists_isSl2WeightModule hq hV' i
  obtain ⟨P₂, h₂⟩ := exists_isSl2WeightModule hq hW' i
  obtain ⟨P, h⟩ := exists_isSl2WeightModule hq hM i
  let e := (RepModule.of (Hopf.tensorRep (A := Uq k q (RootDatum.rootLattice C))
    (Algebra.lsmul k k V) (Algebra.lsmul k k W))).symm ≪≫ₗ TensorProduct.comm k V W
  refine e.injective ?_
  rw [lusztigT_eq_braidElt hq hM i h, lusztigT_eq_braidElt hq hV' i h₁,
    lusztigT_eq_braidElt hq hW' i h₂, ← h.braidElt_conj_apply e]
  have hK : Algebra.lsmul k k V (K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) u =
      ((q ^ C.d i : kˣ) : k) ^ x i • u := by
    have h0 := hu (Finsupp.single i 1)
    rw [CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val]
      at h0
    exact h0
  rcases h₁.eq_zero_or_exists_nat hK hE with rfl | ⟨b, hb⟩
  · simp
  rw [hb] at hK
  refine (h₂.braidElt_tmul_of_primitive h₁ hK hE (h.conj e) (fun w v => ?_) (fun w v => ?_)
    (fun w v => ?_) w).trans ?_
  · refine (congrArg (TensorProduct.comm k V W) (tensorRep_E_tmul _ _ i v w)).trans ?_
    rw [map_add, add_comm]
    rfl
  · refine (congrArg (TensorProduct.comm k V W) (tensorRep_F_tmul _ _ i v w)).trans ?_
    rw [map_add, add_comm, Finsupp.single_neg]
    rfl
  · exact congrArg (TensorProduct.comm k V W) (tensorRep_K_tmul _ v w)
  · rfl

end Uq

namespace HalfTwist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {t : kˣ} {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) W]

/-- `(x + y, x + y + 2 ρ) = 2 (x, y) + (x, x + 2 ρ) + (y, y + 2 ρ)`. -/
theorem exponent_add (x y : I → ℤ) :
    exponent C (x + y) = 2 * C.scaledWeightForm x y + (exponent C x + exponent C y) := by
  simp only [exponent, C.scaledWeightForm_add_left, C.scaledWeightForm_add_right,
    C.scaledWeightForm_comm y x]
  ring

/-- **The half-twist of a tensor product** at the tensors `v ⊗ w` with a weight vector `v` that
every `E_i` kills: `X (v ⊗ w) = q ^ (x, y) (X v ⊗ X w)` for `v` of weight `x` and `w` of weight
`y`. -/
theorem operator_tmul [FiniteDimensional k V] [FiniteDimensional k W] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → ((t ^ 2) ^ C.index) ^ n ≠ 1)
    (hV : IsTypeOne ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) V)
    (hW : IsTypeOne ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) W) {b : List I}
    (hb : C.IsReducedWord b) {x y : I → ℤ} {v : V} {w : W}
    (hv : v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) V (C.weight x))
    (hE : ∀ i, Uq.E k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) i • v = 0)
    (hw : w ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) W (C.weight y)) :
    operator C t (RepModule (Hopf.tensorRep
        (A := Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)) (Algebra.lsmul k k V)
        (Algebra.lsmul k k W))) b (RepModule.of _ (v ⊗ₜ w)) =
      (((t ^ 2) ^ C.scaledWeightForm x y : kˣ) : k) •
        RepModule.of _ (operator C t V b v ⊗ₜ operator C t W b w) := by
  have hV' := Uq.iSup_weightSpace_eq_top_of_isTypeOne hV
  have hW' := Uq.iSup_weightSpace_eq_top_of_isTypeOne hW
  have hT : (b.map (Uq.lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (RepModule
      (Hopf.tensorRep (A := Uq k ((t ^ 2) ^ C.index) (RootDatum.rootLattice C))
        (Algebra.lsmul k k V) (Algebra.lsmul k k W))))).prod (RepModule.of _ (v ⊗ₜ w)) =
      RepModule.of _ (_ ⊗ₜ _) :=
    Uq.prod_map_tmul_of_forall_E_smul hC hq hV' (fun i _ _ hu w hE =>
      Uq.lusztigT_tmul_of_E_smul_eq_zero hq hV hW i hu hE w) hv hE hb w
  have hm := tmul_mem_weightSpace_tensorRep (Uq.prod_lusztigT_mem_weightSpace hC hq hV' b hv)
    (Uq.prod_lusztigT_mem_weightSpace hC hq hW' b hw)
  rw [← CartanDatum.weight_add] at hm
  rw [operator, Module.End.mul_apply, hT, diagonal_apply hq
    (Uq.iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_tensorRep hq hV hW)) hm,
    operator_apply hq hV' hC b hv, operator_apply hq hW' hC b hw, exponent_add,
    C.scaledWeightForm_weightWord, TensorProduct.smul_tmul_smul, map_smul, smul_smul, zpow_add,
    zpow_add, zpow_mul, Units.val_mul, Units.val_mul]
  rfl

end HalfTwist

end QuantumGroup
