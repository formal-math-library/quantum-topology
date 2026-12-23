/-
The triangular decomposition of the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Sorted
import Canon.Lemmas.QuantumGroup.GabberKac.Main

/-!
# The triangular decomposition of `U̇`

The algebra `f` acts on `U̇ 1_lam` through the `E_i` and through the `F_i`.  This gives a linear map
`f ⊗ f → U̇ 1_lam`, `x ⊗ y ↦ x⁺ y⁻ 1_lam`.

## Main definitions and results

* `QuantumGroup.Udot.sideHom`: the two actions.
* `QuantumGroup.Udot.fromTensor`: the map `x ⊗ y ↦ x⁺ y⁻ 1_lam`.
* `QuantumGroup.Udot.toTensor_fromTensor_sub_mem`: `x⁺ y⁻ (1 ⊗ 1)` is `x ⊗ y` modulo tensors of
  lower weights.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

open UdotOver TensorRep LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (lam : X)

/-- The quantum Serre elements in the `E_i` and in the `F_i` act by zero on `U̇ 1_lam`. -/
theorem qSerre_smul_eq_zero (e : ℤˣ) {i j : I} (hij : i ≠ j)
    (u : From C α h (RatFunc ℚ) indeterminate lam) :
    qSerre (RatFunc ℚ) (indeterminate ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι (RatFunc ℚ) (e, i))
      (FreeAlgebra.ι (RatFunc ℚ) (e, j)) • u = 0 := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam u
  induction a using LusztigFree.induction_word with
  | hw w =>
    rw [smul_mkFrom, mkFrom_eq_zero_iff]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨e, i, j, w, hij, rfl⟩))
  | hadd x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
  | hsmul c x hx => rw [mkFrom_smul, smul_comm, hx, smul_zero]

/-- The algebra `f` acts on `U̇ 1_lam` through the `E_i` (for the sign `1`) and through the `F_i`
(for the sign `-1`). -/
noncomputable def sideHom (e : ℤˣ) :
    LusztigAlgebraB C →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (From C α h (RatFunc ℚ) indeterminate lam) :=
  (existsUnique_algHom_of_qSerre C
    (fun i => Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (From C α h (RatFunc ℚ) indeterminate lam)
      (FreeAlgebra.ι (RatFunc ℚ) (e, i)))
    fun i j hij => by
      rw [← map_qSerre]
      exact LinearMap.ext fun u => qSerre_smul_eq_zero C α h lam e hij u).choose

theorem sideHom_theta (e : ℤˣ) (i : I) (u : From C α h (RatFunc ℚ) indeterminate lam) :
    sideHom C α h lam e (theta C i) u = FreeAlgebra.ι (RatFunc ℚ) (e, i) • u := by
  have h1 := (existsUnique_algHom_of_qSerre C
    (fun i => Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (From C α h (RatFunc ℚ) indeterminate lam)
      (FreeAlgebra.ι (RatFunc ℚ) (e, i)))
    fun i j hij => by
      rw [← map_qSerre]
      exact LinearMap.ext fun u => qSerre_smul_eq_zero C α h lam e hij u).choose_spec.1 i
  exact LinearMap.congr_fun h1 u

/-- The class in `f` of a noncommutative polynomial acts as the polynomial in the `E_i` or the
`F_i`. -/
theorem sideHom_mk (e : ℤˣ) (x : FreeAlgebra (RatFunc ℚ) I)
    (u : From C α h (RatFunc ℚ) indeterminate lam) :
    sideHom C α h lam e (mk C x) u = side e x • u := by
  induction x using FreeAlgebra.induction generalizing u with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      algebraMap_smul]
  | grade1 i => rw [mk_ι, sideHom_theta, side, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_smul]
  | add a b ha hb => rw [map_add, map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]

/-- The map `f ⊗ f → U̇ 1_lam`, `x ⊗ y ↦ x⁺ y⁻ 1_lam`. -/
noncomputable def fromTensor :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ]
      From C α h (RatFunc ℚ) indeterminate lam :=
  TensorProduct.lift (LinearMap.mk₂ (RatFunc ℚ)
    (fun x y => sideHom C α h lam 1 x (sideHom C α h lam (-1) y
      (mkFrom C α h (RatFunc ℚ) indeterminate lam 1)))
    (fun x x' y => by rw [map_add, LinearMap.add_apply])
    (fun c x y => by rw [map_smul, LinearMap.smul_apply])
    (fun x y y' => by rw [map_add, LinearMap.add_apply, map_add])
    (fun c x y => by rw [map_smul, LinearMap.smul_apply, map_smul]))

theorem fromTensor_tmul (x y : LusztigAlgebraB C) :
    fromTensor C α h lam (x ⊗ₜ[RatFunc ℚ] y) =
      sideHom C α h lam 1 x (sideHom C α h lam (-1) y
        (mkFrom C α h (RatFunc ℚ) indeterminate lam 1)) :=
  rfl

/-- The map sends the classes of `x` and `y` to `x⁺ y⁻ 1_lam`. -/
theorem fromTensor_mk_tmul_mk (x y : FreeAlgebra (RatFunc ℚ) I) :
    fromTensor C α h lam (mk C x ⊗ₜ[RatFunc ℚ] mk C y) = plusMinus C α h lam x y := by
  rw [fromTensor_tmul, sideHom_mk, sideHom_mk, smul_mkFrom, smul_mkFrom, mul_one]
  rfl

/-- The tensors of weights `(ν - κ, ν' - κ)` with `κ ≠ 0`: their span. -/
noncomputable def lowerTensors (ν ν' : I →₀ ℕ) :
    Submodule (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  Submodule.span (RatFunc ℚ) {t | ∃ κ ρ ρ' : I →₀ ℕ, κ ≠ 0 ∧ ρ + κ = ν ∧ ρ' + κ = ν' ∧
    ∃ a ∈ LusztigAlgebraB.weightSpace C ρ, ∃ b ∈ LusztigAlgebraB.weightSpace C ρ',
      t = a ⊗ₜ[RatFunc ℚ] b}

/-- `E_i` maps `a ⊗ b` to `θ_i a ⊗ b` modulo tensors of lower weights. -/
theorem eOp_tmul_sub_mem_lowerTensors (i : I) {ν ν' : I →₀ ℕ} {a b : LusztigAlgebraB C}
    (ha : a ∈ LusztigAlgebraB.weightSpace C ν) (hb : b ∈ LusztigAlgebraB.weightSpace C ν') :
    eOp C h lam i (a ⊗ₜ[RatFunc ℚ] b) - (theta C i * a) ⊗ₜ[RatFunc ℚ] b ∈
      lowerTensors C (ν + Finsupp.single i 1) ν' := by
  rw [eOp_tmul, add_sub_cancel_left]
  refine Submodule.smul_mem _ _ ?_
  rw [derTw_apply]
  by_cases hν : ν' i = 0
  · rw [der_eq_zero_of_mem_weightSpace C i (twistInv_mem_weightSpace C i hb) hν,
      TensorProduct.tmul_zero]
    exact zero_mem _
  · obtain ⟨ρ, rfl⟩ : ∃ ρ, ν' = ρ + Finsupp.single i 1 :=
      ⟨ν' - Finsupp.single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
    exact Submodule.subset_span ⟨Finsupp.single i 1, ν, ρ,
      Finsupp.single_ne_zero.2 one_ne_zero, rfl, rfl, _,
      LusztigAlgebraB.twist_mem_weightSpace C i ha, _,
      der_mem_weightSpace C i (twistInv_mem_weightSpace C i hb), rfl⟩

/-- `E_i` maps tensors of lower weights to tensors of lower weights. -/
theorem eOp_mem_lowerTensors (i : I) {ν ν' : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C} (ht : t ∈ lowerTensors C ν ν') :
    eOp C h lam i t ∈ lowerTensors C (ν + Finsupp.single i 1) ν' := by
  unfold lowerTensors at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨κ, ρ, ρ', hκ, rfl, rfl, a, ha, b, hb, rfl⟩ := ht
    have h1 : lowerTensors C (ρ + Finsupp.single i 1) ρ' ≤
        lowerTensors C (ρ + κ + Finsupp.single i 1) (ρ' + κ) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨κ', σ, σ', hκ', h1, rfl, a, ha, b, hb, rfl⟩
      refine ⟨κ' + κ, σ, σ', fun h0 => hκ (add_eq_zero.1 h0).2, ?_, (add_assoc _ _ _).symm, a, ha,
        b, hb, rfl⟩
      rw [← add_assoc, h1, add_right_comm]
    have h2 := h1 (eOp_tmul_sub_mem_lowerTensors C h lam i ha hb)
    have h3 : (theta C i * a) ⊗ₜ[RatFunc ℚ] b ∈
        lowerTensors C (ρ + κ + Finsupp.single i 1) (ρ' + κ) := by
      refine Submodule.subset_span ⟨κ, Finsupp.single i 1 + ρ, ρ', hκ, ?_, rfl, _,
        mul_mem_weightSpace C (theta_mem_weightSpace C i) ha, b, hb, rfl⟩
      rw [add_assoc, add_comm]
    have h4 := add_mem h2 h3
    rwa [sub_add_cancel] at h4
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

variable (hα : ∀ i j, h i (α j) = C.cartan i j)

/-- `y⁻ (1 ⊗ 1)` is `1 ⊗ y`. -/
theorem toTensor_fromTensor_one_tmul (y : LusztigAlgebraB C) :
    toTensor C α h hα lam (fromTensor C α h lam (1 ⊗ₜ[RatFunc ℚ] y)) = 1 ⊗ₜ[RatFunc ℚ] y := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 := fromTensor_mk_tmul_mk C α h lam 1 y
  rw [map_one, plusMinus, map_one, one_mul] at h1
  exact (congrArg (toTensor C α h hα lam) h1).trans (rep_lift_neg_vac C h lam y)

/-- **Triangularity**: `x⁺ y⁻ (1 ⊗ 1)` is `x ⊗ y` modulo tensors of lower weights. -/
theorem toTensor_fromTensor_sub_mem {ν ν' : I →₀ ℕ} {x y : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) (hy : y ∈ LusztigAlgebraB.weightSpace C ν') :
    toTensor C α h hα lam (fromTensor C α h lam (x ⊗ₜ[RatFunc ℚ] y)) - x ⊗ₜ[RatFunc ℚ] y ∈
      lowerTensors C ν ν' := by
  refine LusztigAlgebraB.weightSpace_induction C
    (P := fun x => toTensor C α h hα lam (fromTensor C α h lam (x ⊗ₜ[RatFunc ℚ] y)) -
      x ⊗ₜ[RatFunc ℚ] y ∈ lowerTensors C ν ν') (fun w hw => ?_) ?_ ?_ ?_ hx
  · clear hx
    induction w generalizing ν with
    | nil =>
      rw [LusztigFree.word_nil, map_one, toTensor_fromTensor_one_tmul, sub_self]
      exact zero_mem _
    | cons i w ih =>
      rw [LusztigFree.weight_cons, add_comm] at hw
      subst hw
      have h1 := ih rfl
      have h2 := eOp_mem_lowerTensors C h lam i h1
      have h3 := eOp_tmul_sub_mem_lowerTensors C h lam i (mk_word_mem_weightSpace C w) hy
      have h4 : toTensor C α h hα lam (fromTensor C α h lam
          (mk C (LusztigFree.word (i :: w)) ⊗ₜ[RatFunc ℚ] y)) =
          eOp C h lam i (toTensor C α h hα lam (fromTensor C α h lam
            (mk C (LusztigFree.word w) ⊗ₜ[RatFunc ℚ] y))) := by
        rw [← rep_ι_one, ← toTensor_smul, LusztigFree.word_cons, map_mul, mk_ι, fromTensor_tmul,
          fromTensor_tmul, map_mul, Module.End.mul_apply, sideHom_theta]
      have h5 := add_mem h2 h3
      rw [map_sub, ← h4, sub_add_sub_cancel, ← mk_ι, ← map_mul, ← LusztigFree.word_cons] at h5
      exact h5
  · rw [TensorProduct.zero_tmul, map_zero, map_zero, sub_zero]
    exact zero_mem _
  · intro a b ha hb
    rw [TensorProduct.add_tmul, map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  · intro c a ha
    rw [← TensorProduct.smul_tmul', map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c ha

end Udot

end QuantumGroup
