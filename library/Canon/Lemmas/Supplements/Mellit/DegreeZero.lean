import Canon.Lemmas.Supplements.Mellit.AlternatingMaps
import Canon.Lemmas.Soergel.FreeModuleMaps
import Canon.Lemmas.Soergel.SumTensor

/-!
# Mellit's Hochschild cohomology in degree zero

Let `A = R ⊗ R` be the tensor product over `k[x_1 + … + x_n]`. The complex with terms `Λ^p V ⊗ A`
has the homology `R` in degree zero: the image of its last differential is the kernel of the
multiplication of `A`. So Mellit's Hochschild cohomology of degree zero of a bimodule is its centre.

## Main results

* `Supplements.Mellit.multiplication_eq_zero_iff`: the image of the last differential.
* `Supplements.Mellit.nonempty_linearEquiv_center`: the Hochschild cohomology of degree zero is
  the centre.
-/

open TensorProduct Soergel Soergel.BimoduleComplex

noncomputable section

namespace Supplements.Mellit

variable {k : Type} [CommRing k] {n : ℕ}

variable (k n) in
/-- The multiplication `f ⊗ g ↦ f g` of `A`. -/
def multiplication : MellitRing k n →ₐ[k] MvPolynomial (Fin n) k :=
  { SumTensor.multiplication k n with
    commutes' := fun c => mul_one (MvPolynomial.C c) }

/-- The multiplication of a tensor. -/
theorem multiplication_tmul (f g : MvPolynomial (Fin n) k) :
    multiplication k n (.tmul f g) = f * g :=
  rfl

/-- The elements by which `V` acts have the product zero. -/
theorem multiplication_difference (v : mellitSpace k n) :
    multiplication k n (difference k n v) = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | _ c => simp [difference_mk, multiplication_tmul]

/-- The differential of the class of `e_i`. -/
theorem koszulD_vectorClass (i : Fin n) :
    koszulD k n 0 (1 ⊗ₜ exteriorPower.ιMulti k 1 fun _ => vectorClass k i) =
      (.tmul (.X i) 1 - .tmul 1 (.X i) : MellitRing k n) ⊗ₜ
        exteriorPower.ιMulti k 0 Fin.elim0 := by
  rw [koszulD_tmul_ιMulti, Fin.sum_univ_one, difference_vectorClass, one_mul]
  refine (one_zsmul _).trans ?_
  exact congrArg (fun u => _ ⊗ₜ exteriorPower.ιMulti k 0 u) (Subsingleton.elim _ _)

/-- The elements of `A` in the image of the last differential. -/
def boundaryIdeal (k : Type) [CommRing k] (n : ℕ) : Ideal (MellitRing k n) where
  carrier := {s | ∃ t, koszulD k n 0 t = s ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0}
  add_mem' := by
    rintro _ _ ⟨t, ht⟩ ⟨u, hu⟩
    exact ⟨t + u, by rw [map_add, ht, hu, TensorProduct.add_tmul]⟩
  zero_mem' := ⟨0, by rw [map_zero, TensorProduct.zero_tmul]⟩
  smul_mem' := by
    rintro c _ ⟨t, ht⟩
    exact ⟨c • t, by rw [map_smul, ht, TensorProduct.smul_tmul']⟩

/-- The difference of the two copies of a polynomial lies in the image of the last differential. -/
theorem tmul_one_sub_one_tmul_mem_boundaryIdeal (f : MvPolynomial (Fin n) k) :
    (.tmul f 1 - .tmul 1 f : MellitRing k n) ∈ boundaryIdeal k n := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : (.tmul (.C c) 1 : MellitRing k n) = .tmul 1 (.C c) :=
      tmul_one_eq (Subalgebra.algebraMap_mem _ c)
    rw [h, sub_self]
    exact zero_mem _
  | add f g hf hg =>
    rw [add_tmul, tmul_add, add_sub_add_comm]
    exact add_mem hf hg
  | mul_X f i hf =>
    have h : (.tmul (f * .X i) 1 - .tmul 1 (f * .X i) : MellitRing k n) =
        .tmul f 1 * (.tmul (.X i) 1 - .tmul 1 (.X i)) +
          .tmul 1 (.X i) * (.tmul f 1 - .tmul 1 f) := by
      rw [mul_sub, mul_sub]
      simp only [tmul_mul_tmul, mul_one, one_mul]
      rw [mul_comm (.X i) f, sub_add_sub_cancel]
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _ ⟨_, koszulD_vectorClass i⟩) (Ideal.mul_mem_left _ _ hf)

/-- The image of the last differential is the kernel of the multiplication. -/
theorem multiplication_eq_zero_iff (s : MellitRing k n) :
    multiplication k n s = 0 ↔
      ∃ t, koszulD k n 0 t = s ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0 := by
  constructor
  · intro hs
    have h (s) : .tmul (multiplication k n s) 1 - s ∈ boundaryIdeal k n := by
      induction s using MellitRing.induction_on with
      | add s t hs ht =>
        rw [map_add, add_tmul, add_sub_add_comm]
        exact add_mem hs ht
      | tmul f g =>
        have h : (.tmul (f * g) 1 - .tmul f g : MellitRing k n) =
            .tmul f 1 * (.tmul g 1 - .tmul 1 g) := by
          rw [mul_sub]
          simp only [tmul_mul_tmul, mul_one, one_mul]
        rw [multiplication_tmul, h]
        exact Ideal.mul_mem_left _ _ (tmul_one_sub_one_tmul_mem_boundaryIdeal g)
    have h0 : (.tmul 0 1 : MellitRing k n) = 0 := TensorProduct.zero_tmul _ _
    have := h s
    rw [hs, h0, zero_sub] at this
    exact neg_mem_iff.1 this
  · rintro ⟨t, ht⟩
    let ε : Koszul k n 0 →ₗ[k] MvPolynomial (Fin n) k :=
      FreeModule.ofForm (multiplication k n).toLinearMap
        (exteriorPower.zeroEquiv k (mellitSpace k n)).toLinearMap
    have hε (s : MellitRing k n) (u : Fin 0 → mellitSpace k n) :
        ε (s ⊗ₜ exteriorPower.ιMulti k 0 u) = multiplication k n s := by
      refine (FreeModule.ofForm_tmul _ _ _ _).trans ?_
      rw [LinearEquiv.coe_coe, exteriorPower.zeroEquiv_ιMulti, one_smul]
      rfl
    have h : ε ∘ₗ (koszulD k n 0).restrictScalars k = 0 := by
      ext x v : 4
      change ε (koszulD k n 0 (x ⊗ₜ exteriorPower.ιMulti k 1 v)) = 0
      rw [koszulD_tmul_ιMulti, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul, hε, map_mul, multiplication_difference, mul_zero, smul_zero]
    rw [← hε s Fin.elim0, ← ht]
    exact LinearMap.congr_fun h t

variable {M : BimoduleComplex k n} {a j b : ℤ}

/-- A bimodule map from `Λ^p V ⊗ R ⊗_{R^S} R` that vanishes on `Λ^p V` is zero. -/
theorem apply_eq_zero {φ : Cochains M} (hφ : φ ∈ cochain M a j b) {p : ℕ}
    (h : ∀ ω, φ p (1 ⊗ₜ (1 ⊗ₜ ω)) = 0) : φ p = 0 := by
  obtain ⟨ψ, -, rfl⟩ := (map_mellitCochain M a j b).ge hφ
  refine bimoduleKoszul_ext fun a v => ?_
  let := balancedModule M
  have h0 : ψ p v = 0 := Subtype.ext ((ofAlternating_one_tmul_ιMulti M ψ v).symm.trans (h _))
  rw [ofAlternating_tmul_ιMulti, h0, smul_zero]
  rfl

/-- There are no coboundaries of degree zero. -/
theorem coboundary_zero_submoduleOf (M : BimoduleComplex k n) (a b : ℤ) :
    (coboundary M a 0 b).submoduleOf (cocycle M a 0 b) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro x ⟨ψ, hψ, hx⟩
  have h0 : ψ = 0 := funext fun p => (hψ p).2.2 (by omega)
  exact Subtype.ext (hx.symm.trans (by rw [h0, map_zero]; rfl))

/-- A bimodule map turns the multiplication by `x_i - x'_i` into the operator
`m ↦ x_i m - m x_i`. -/
theorem apply_difference_smul {φ : Cochains M} (hφ : φ ∈ cochain M a j b) {p : ℕ} (i : Fin n)
    (t : BimoduleKoszul k n p) :
    φ p ((.tmul (.X i) 1 - .tmul 1 (.X i) : MellitRing k n) • t) = M.theta i (φ p t) := by
  refine (congrArg (φ p) (sub_smul _ _ t)).trans ?_
  rw [map_sub, ((hφ p).1 i t).1, ((hφ p).1 i t).2]
  rfl

/-- The value of a cocycle of degree zero at one, a central element. -/
def valueAtOne (M : BimoduleComplex k n) (a b : ℤ) : cocycle M a 0 b →ₗ[k] M.center a b :=
  LinearMap.codRestrict _
    (LinearMap.applyₗ (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0)) ∘ₗ LinearMap.proj 0 ∘ₗ
      (cocycle M a 0 b).subtype) fun φ => by
    refine (mem_center M).2 ⟨?_, fun i => ?_⟩
    · have := (φ.2.1 0).2.1 (exteriorPower.ιMulti k 0 Fin.elim0)
      rwa [mul_zero, add_zero] at this
    · have h := LinearMap.congr_fun (congrFun (LinearMap.mem_ker.1 φ.2.2) 1)
        (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k 1 fun _ => vectorClass k i))
      change φ.1 0 ((koszulD k n 0).baseChange (BimoduleRing k n) _) = 0 at h
      have hs (s : MellitRing k n) (ω : ⋀[k]^0 (mellitSpace k n)) :
          s ⊗ₜ[k] ω = s • ((1 : MellitRing k n) ⊗ₜ[k] ω) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, koszulD_vectorClass, hs, TensorProduct.tmul_smul,
        apply_difference_smul φ.2.1] at h
      exact sub_eq_zero.1 h

/-- A cocycle of degree zero is determined by its value at one. -/
theorem valueAtOne_injective (M : BimoduleComplex k n) (a b : ℤ) :
    Function.Injective (valueAtOne M a b) := by
  refine (injective_iff_map_eq_zero _).2 fun φ h => Subtype.ext (funext fun p => ?_)
  have h0 : φ.1 0 (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0)) = 0 := congrArg Subtype.val h
  by_cases hp : p = 0
  · subst hp
    refine apply_eq_zero φ.2.1 fun ω => ?_
    rw [← (exteriorPower.zeroEquiv k (mellitSpace k n)).symm_apply_apply ω,
      exteriorPower.zeroEquiv_symm_apply, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      map_smul]
    refine (congrArg (_ • ·) (Eq.trans ?_ h0)).trans (smul_zero _)
    exact congrArg (fun u => φ.1 0 (1 ⊗ₜ (1 ⊗ₜ exteriorPower.ιMulti k 0 u))) (Subsingleton.elim _ _)
  · exact (φ.2.1 p).2.2 (by exact_mod_cast hp)

/-- Every polynomial acts on a central element in the same way from both sides. -/
theorem lact_eq_ract_of_mem_center {m : M.carrier} (hm : m ∈ M.center a b)
    (f : MvPolynomial (Fin n) k) : lact M f m = ract M f m := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [lact_C, ract_C]
  | add f g hf hg => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hf, hg]
  | mul_X f i hf =>
    rw [lact_mul_X, ract_mul_X, ((mem_center M).1 hm).2 i,
      ← comp_lact M M (M.xr i) fun l m => (M.xl_xr_comm_apply l i m).symm, hf,
      ← comp_ract M M (M.xr i) (M.xr_comm_apply i)]

/-- The space `V` acts on a central element by zero. -/
theorem mellitTheta_eq_zero {m : M.balancedPart} (hm : (m : M.carrier) ∈ M.center a b)
    (v : mellitSpace k n) : M.mellitTheta v m = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | _ c =>
    refine Subtype.ext ((M.coe_mellitTheta_mk c m).trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [theta, LinearMap.sub_apply, ((mem_center M).1 hm).2 i, sub_self, smul_zero]

/-- The alternating maps that are given by a central element in degree zero. -/
def ofCentral (m : M.center a b) : M.MellitCochains :=
  Pi.single 0 (AlternatingMap.constOfIsEmpty k _ _
    ⟨m, fun f _ => lact_eq_ract_of_mem_center m.2 f⟩)

/-- The alternating maps that are given by a central element are a cocycle. -/
theorem ofCentral_mem_mellitCocycle (m : M.center a b) : ofCentral m ∈ M.mellitCocycle a 0 b := by
  have h0 {p : ℕ} (hp : p ≠ 0) : ofCentral m p = 0 := Pi.single_eq_of_ne hp _
  refine ⟨fun p => ⟨fun v => ?_, fun hp => h0 (by exact_mod_cast hp)⟩, LinearMap.mem_ker.2 ?_⟩
  · rw [mul_zero, add_zero]
    cases p with
    | zero => exact ((mem_center M).1 m.2).1
    | succ p =>
      rw [h0 p.succ_ne_zero]
      exact zero_mem _
  · funext p
    cases p with
    | zero => rfl
    | succ p =>
      refine AlternatingMap.ext fun v => ?_
      change ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (ofCentral m p _) = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      cases p with
      | zero => exact (congrArg _ (mellitTheta_eq_zero m.2 (v i))).trans (smul_zero _)
      | succ p => rw [h0 p.succ_ne_zero, AlternatingMap.zero_apply, map_zero, smul_zero]

/-- Mellit's Hochschild cohomology of degree zero is the centre. -/
theorem nonempty_linearEquiv_center (M : BimoduleComplex k n) (a b : ℤ) :
    Nonempty (hochschildCohomology M a 0 b ≃ₗ[k] M.center a b) :=
  ⟨(Submodule.quotEquivOfEqBot _ (coboundary_zero_submoduleOf M a b)).trans
    (LinearEquiv.ofBijective (valueAtOne M a b) ⟨valueAtOne_injective M a b, fun m =>
      ⟨⟨ofAlternating M (ofCentral m), (map_mellitCocycle M a 0 b).le
        ⟨_, ofCentral_mem_mellitCocycle m, rfl⟩⟩,
        Subtype.ext (ofAlternating_one_tmul_ιMulti M (ofCentral m) Fin.elim0)⟩⟩)⟩

end Supplements.Mellit

end
