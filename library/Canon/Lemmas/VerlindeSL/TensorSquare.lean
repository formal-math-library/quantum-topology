/-
The tensor square of the vector comodule of `O_q(SL_2)`: its invariant vector and invariant
form, and the fusion rule `V ⊗ V ≅ 𝟙` of the Verlinde category at level one.
-/
import Canon.Lemmas.VerlindeSL.Braiding
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The tensor square of the vector comodule of `O_q(SL_2)`

Let `V` be the vector comodule of `O_q(SL_2)` over `ℂ`, with basis `e₀`, `e₁`.

* `VerlindeSL.cup`, `VerlindeSL.cap`: the coevaluation `𝟙 ⟶ V ⊗ V`, which sends `1` to the
  invariant vector `e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀`, and the evaluation `V ⊗ V ⟶ 𝟙`, the invariant form
  `v ⊗ w ↦ v₀ w₁ - q⁻¹ v₁ w₀`; their composite `𝟙 ⟶ 𝟙` is the scalar `1 + q ^ (-2)`
  (`VerlindeSL.cup_comp_cap`).
* `VerlindeSL.symProj`: the projection of `V ⊗ V` onto the kernel of the evaluation along the
  invariant vector.
* `VerlindeSL.quantumTrace_symProj_comp`: for every endomorphism `h` of `V ⊗ V` the quantum
  trace of `symProj ≫ h` is `q ^ 2 + 1 + q ^ (-2)` times the coefficient of `h (e₀ ⊗ e₀)` at
  `e₀ ⊗ e₀`. The proof uses that `h` commutes with the raising operator, the action of the
  matrix coefficient `φ_10` of the vector representation.
* `VerlindeSL.Ver.nonempty_vector_tensor_vector_iso_unit`: when `q ^ 4 + q ^ 2 + 1 = 0`, that
  is at level one, the tensor square of the vector object of the Verlinde category of `SL_2`
  is isomorphic to the unit object.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

section CupCap

variable {q : ℂˣ}

/-- The coaction on a tensor product of two basis vectors of the vector comodule. -/
theorem coact_single_tmul_single {n : ℕ} (a b : Fin n) :
    (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n).coact
        ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) =
      ∑ i, ∑ k, ((Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single k 1 : Fin n → ℂ)) ⊗ₜ[ℂ]
        (OqSL.x i a * OqSL.x k b : (OqSL ℂ q n).1) := by
  change FDComod.tensorCoact (OqSL.vectorComodule q n) (OqSL.vectorComodule q n) _ = _
  rw [FDComod.tensorCoact_tmul]
  change FDComod.mulTensor ℂ _ _ _ (OqSL.vectorCoact q n (Pi.single a 1) ⊗ₜ[ℂ]
    OqSL.vectorCoact q n (Pi.single b 1)) = _
  rw [OqSL.vectorCoact_single, OqSL.vectorCoact_single, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FDComod.mulTensor_tmul]

/-- The relations of `O_q(SL_2)` between its four generators. -/
theorem oqsl_two_rel (q : ℂˣ) :
    (OqSL.x 0 1 * OqSL.x 0 0 : (OqSL ℂ q 2).1) = (q : ℂ) • (OqSL.x 0 0 * OqSL.x 0 1) ∧
    (OqSL.x 1 1 * OqSL.x 1 0 : (OqSL ℂ q 2).1) = (q : ℂ) • (OqSL.x 1 0 * OqSL.x 1 1) ∧
    (OqSL.x 1 0 * OqSL.x 0 0 : (OqSL ℂ q 2).1) = (q : ℂ) • (OqSL.x 0 0 * OqSL.x 1 0) ∧
    (OqSL.x 1 1 * OqSL.x 0 1 : (OqSL ℂ q 2).1) = (q : ℂ) • (OqSL.x 0 1 * OqSL.x 1 1) ∧
    (OqSL.x 0 1 * OqSL.x 1 0 : (OqSL ℂ q 2).1) = OqSL.x 1 0 * OqSL.x 0 1 ∧
    (OqSL.x 0 0 * OqSL.x 1 1 : (OqSL ℂ q 2).1) =
      1 + (↑q⁻¹ : ℂ) • (OqSL.x 1 0 * OqSL.x 0 1) ∧
    (OqSL.x 1 1 * OqSL.x 0 0 : (OqSL ℂ q 2).1) = 1 + (q : ℂ) • (OqSL.x 1 0 * OqSL.x 0 1) := by
  have h := OqSL.isQMatrix_x (R := ℂ) (q := q) (n := 2)
  have h01 : (0 : Fin 2) < 1 := by decide
  have hdet : (OqSL.x 0 0 * OqSL.x 1 1 : (OqSL ℂ q 2).1) -
      (↑q⁻¹ : ℂ) • (OqSL.x 1 0 * OqSL.x 0 1) = 1 := by
    have hd := OqSL.qdet_x (R := ℂ) (q := q) (n := 2)
    have h1 : inversions ((1 : Equiv.Perm (Fin 2)) : Fin 2 → Fin 2) = 0 := by decide
    have h2 : inversions (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) = 1 := by decide
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [qdet, hu, Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2] at hd
    simpa [sub_eq_add_neg] using hd
  have hdiag := h.diag h01 h01
  have hanti := h.anti h01 h01
  refine ⟨h.row 0 h01, h.row 1 h01, h.col h01 0, h.col h01 1, hanti, ?_, ?_⟩
  · rw [← hdet]
    abel
  · have e : (OqSL.x 1 1 * OqSL.x 0 0 : (OqSL ℂ q 2).1) = OqSL.x 0 0 * OqSL.x 1 1 -
        ((↑q⁻¹ : ℂ) - (q : ℂ)) • (OqSL.x 0 1 * OqSL.x 1 0) := by
      rw [hdiag]
      abel
    rw [e, hanti, ← hdet, sub_smul]
    abel

/-- The invariant vector `e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀` of the tensor square of the vector comodule of
`O_q(SL_2)`. -/
noncomputable def cupVec (q : ℂˣ) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) :=
  (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ) -
    (↑q⁻¹ : ℂ) • ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))

/-- The vector `cupVec` is invariant under the coaction. -/
theorem coact_cupVec (q : ℂˣ) :
    (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2).coact (cupVec q) =
      cupVec q ⊗ₜ[ℂ] (1 : (OqSL ℂ q 2).1) := by
  obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := oqsl_two_rel q
  have hq : (↑q⁻¹ : ℂ) * (q : ℂ) = 1 := by simp
  rw [cupVec, map_sub, map_smul, coact_single_tmul_single, coact_single_tmul_single]
  simp only [Fin.sum_univ_two, h1, h2, h6, h7, h5, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    TensorProduct.sub_tmul, TensorProduct.smul_tmul', smul_add, smul_smul, hq, one_smul]
  abel

/-- The coevaluation `𝟙 ⟶ V ⊗ V` of the vector comodule of `O_q(SL_2)`: it sends `1` to
`e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀`. -/
noncomputable def cup (q : ℂˣ) :
    𝟙_ (FDComod ℂ (OqSL ℂ q 2).1) ⟶ OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2 :=
  FDComod.ofHom (LinearMap.toSpanSingleton ℂ _ (cupVec q)) (by
    apply LinearMap.ext_ring
    change (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2).coact ((1 : ℂ) • cupVec q) =
      (LinearMap.toSpanSingleton ℂ _ (cupVec q)).rTensor (OqSL ℂ q 2).1
        ((1 : ℂ) ⊗ₜ[ℂ] (1 : (OqSL ℂ q 2).1))
    rw [one_smul, coact_cupVec, LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul])

/-- The invariant form `v ⊗ w ↦ v₀ w₁ - q⁻¹ v₁ w₀` on the tensor square of the vector comodule
of `O_q(SL_2)`. -/
noncomputable def capLin (q : ℂˣ) : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1) -
    (↑q⁻¹ : ℂ) • (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0))

/-- The invariant form on a pure tensor. -/
theorem capLin_tmul (q : ℂˣ) (v w : Fin 2 → ℂ) :
    capLin q (v ⊗ₜ[ℂ] w) = v 0 * w 1 - (↑q⁻¹ : ℂ) * (v 1 * w 0) := by
  simp [capLin]

/-- Maps out of the tensor square of `ℂ ^ n` agree when they agree on the tensors of basis
vectors. -/
theorem tensor_pi_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] M}
    (h : ∀ a b, f ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ)) =
      g ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ))) : f = g := by
  refine ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n))).ext ?_
  rintro ⟨a, b⟩
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  exact h a b

/-- The evaluation `V ⊗ V ⟶ 𝟙` of the vector comodule of `O_q(SL_2)`: it sends `e₀ ⊗ e₁` to
`1`, `e₁ ⊗ e₀` to `-q⁻¹` and `e₀ ⊗ e₀`, `e₁ ⊗ e₁` to `0`. -/
noncomputable def cap (q : ℂˣ) :
    OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2 ⟶ 𝟙_ (FDComod ℂ (OqSL ℂ q 2).1) :=
  FDComod.ofHom (capLin q) (by
    obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := oqsl_two_rel q
    apply tensor_pi_ext
    intro a b
    apply (TensorProduct.lid ℂ (OqSL ℂ q 2).1).injective
    change TensorProduct.lid ℂ (OqSL ℂ q 2).1 (capLin q _ ⊗ₜ[ℂ] (1 : (OqSL ℂ q 2).1)) =
      TensorProduct.lid ℂ (OqSL ℂ q 2).1 ((capLin q).rTensor (OqSL ℂ q 2).1
        ((OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2).coact _))
    rw [coact_single_tmul_single]
    simp only [Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, capLin_tmul,
      TensorProduct.lid_tmul]
    fin_cases a <;> fin_cases b <;>
      simp [h3, h4, h5, h6, h7, smul_smul, sub_eq_add_neg, smul_add])

/-- The invariant form takes the value `1 + q ^ (-2)` on the invariant vector. -/
theorem capLin_cupVec (q : ℂˣ) : capLin q (cupVec q) = 1 + (↑q⁻¹ : ℂ) ^ 2 := by
  rw [cupVec, map_sub, map_smul, capLin_tmul, capLin_tmul]
  simp
  ring

end CupCap

section Act

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The matrix coefficient `φ_ij` of the vector representation acts on a tensor product of
comodules by `∑ k, φ_ik ⊗ φ_kj`. -/
theorem act_rCoeff_tensor (M N : FDComod ℂ (OqSL ℂ q n).1) (i j : Fin n) (m : M) (y : N) :
    FDComod.act (OqSL.rCoeff q hc i j) (M ⊗ N) (m ⊗ₜ[ℂ] y) =
      ∑ k, FDComod.act (OqSL.rCoeff q hc i k) M m ⊗ₜ[ℂ] FDComod.act (OqSL.rCoeff q hc k j) N y := by
  have key : ∀ (u : M ⊗[ℂ] (OqSL ℂ q n).1) (v : N ⊗[ℂ] (OqSL ℂ q n).1),
      TensorProduct.rid ℂ (M ⊗[ℂ] N) ((OqSL.rCoeff q hc i j).lTensor (M ⊗[ℂ] N)
        (FDComod.mulTensor ℂ M N (OqSL ℂ q n).1 (u ⊗ₜ[ℂ] v))) =
      ∑ k, TensorProduct.rid ℂ M ((OqSL.rCoeff q hc i k).lTensor M u) ⊗ₜ[ℂ]
        TensorProduct.rid ℂ N ((OqSL.rCoeff q hc k j).lTensor N v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul y b =>
        simp only [FDComod.mulTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          OqSL.rCoeff_apply, map_mul, Matrix.mul_apply, Finset.sum_smul,
          TensorProduct.smul_tmul_smul]
      | add v₁ v₂ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, map_add, h₁, h₂, Finset.sum_add_distrib]
    | add u₁ u₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, h₁, h₂, Finset.sum_add_distrib]
  exact key (M.coact m) (N.coact y)

/-- The diagonal matrix coefficient `φ_jj` multiplies the `l`-th basis vector of the vector
comodule by `c q` if `l = j` and by `c` otherwise. -/
theorem act_rCoeff_diag_vectorComodule_single (j l : Fin n) :
    FDComod.act (OqSL.rCoeff q hc j j) (OqSL.vectorComodule q n) (Pi.single l 1) =
      (c * (if j = l then (q : ℂ) else 1)) • (Pi.single l 1 : Fin n → ℂ) := by
  change TensorProduct.rid ℂ (Fin n → ℂ) ((OqSL.rCoeff q hc j j).lTensor (Fin n → ℂ)
    (OqSL.vectorCoact q n (Pi.single l 1))) = _
  rw [OqSL.vectorCoact_single, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← OqSL.rChar_toLinearMap,
    AlgHom.toLinearMap_apply, OqSL.rChar_x]
  rw [Finset.sum_eq_single l]
  · rw [if_pos rfl]
  · intro i _ hil
    rw [if_neg hil, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ l) h

end Act

section Coord

variable {n : ℕ}

/-- The coordinate `v ⊗ w ↦ v a * w b` on the tensor square of `ℂ ^ n`. -/
noncomputable def tensorCoord (a b : Fin n) : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj a) (LinearMap.proj b)

@[simp]
theorem tensorCoord_tmul (a b : Fin n) (v w : Fin n → ℂ) :
    tensorCoord a b (v ⊗ₜ[ℂ] w) = v a * w b := by
  simp [tensorCoord]

/-- The trace of an endomorphism of the tensor square of `ℂ ^ n` is the sum of its diagonal
coordinates. -/
theorem trace_tensor_pi (L : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    LinearMap.trace ℂ _ L = ∑ a, ∑ b, tensorCoord a b
      (L ((Pi.single a 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin n → ℂ))) := by
  have hrepr : ∀ (a b : Fin n) (s : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)),
      ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n))).repr s (a, b) =
        tensorCoord a b s := by
    intro a b s
    have h : ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n))).coord (a, b) =
        tensorCoord a b := by
      apply tensor_pi_ext
      intro x y
      rw [Module.Basis.coord_apply, ← Pi.basisFun_apply, ← Pi.basisFun_apply,
        ← Module.Basis.tensorProduct_apply, Module.Basis.repr_self,
        Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply, tensorCoord_tmul,
        Finsupp.single_apply]
      by_cases hx : x = a
      · by_cases hy : y = b
        · subst hx hy
          simp
        · have : ¬ ((x, y) = (a, b)) := fun hh => hy (Prod.ext_iff.1 hh).2
          simp [this, Pi.single_eq_of_ne (Ne.symm hy)]
      · have : ¬ ((x, y) = (a, b)) := fun hh => hx (Prod.ext_iff.1 hh).1
        simp [this, Pi.single_eq_of_ne (Ne.symm hx)]
    exact LinearMap.congr_fun h s
  rw [LinearMap.trace_eq_matrix_trace ℂ
    ((Pi.basisFun ℂ (Fin n)).tensorProduct (Pi.basisFun ℂ (Fin n))), Matrix.trace,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, Module.Basis.tensorProduct_apply,
    Pi.basisFun_apply, Pi.basisFun_apply]

end Coord

section Square

variable {q : ℂˣ} {c : ℂ} (hc : c ^ 2 * (q : ℂ) = 1)

/-- The coefficient `φ_10` acts on the tensors of basis vectors of the tensor square of the
vector comodule of `O_q(SL_2)` as a raising operator. -/
theorem act_rCoeff_one_zero_tmul (a b : Fin 2) :
    FDComod.act (OqSL.rCoeff q hc 1 0) (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2)
        ((Pi.single a 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin 2 → ℂ)) =
      (c * ((q : ℂ) - (↑q⁻¹ : ℂ)) * (Pi.single a 1 : Fin 2 → ℂ) 1 *
          (c * (if 0 = b then (q : ℂ) else 1))) •
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : Fin 2 → ℂ)) +
      (c * (if 1 = a then (q : ℂ) else 1) *
          (c * ((q : ℂ) - (↑q⁻¹ : ℂ)) * (Pi.single b 1 : Fin 2 → ℂ) 1)) •
        ((Pi.single a 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) := by
  rw [act_rCoeff_tensor, Fin.sum_univ_two,
    act_rCoeff_vectorComodule_apply hc (show (0 : Fin 2) < 1 by decide),
    act_rCoeff_vectorComodule_apply hc (show (0 : Fin 2) < 1 by decide),
    act_rCoeff_diag_vectorComodule_single, act_rCoeff_diag_vectorComodule_single,
    TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul]

/-- The coordinates of the image of the raising operator `φ_10` on the tensor square of the
vector comodule of `O_q(SL_2)`. -/
theorem tensorCoord_act_rCoeff_one_zero (s : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    tensorCoord 0 0 (FDComod.act (OqSL.rCoeff q hc 1 0)
        (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) s) =
      c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ)) * (tensorCoord 0 1 s + (q : ℂ) * tensorCoord 1 0 s) ∧
    tensorCoord 0 1 (FDComod.act (OqSL.rCoeff q hc 1 0)
        (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) s) =
      c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ)) * tensorCoord 1 1 s ∧
    tensorCoord 1 0 (FDComod.act (OqSL.rCoeff q hc 1 0)
        (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) s) =
      c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ)) * ((q : ℂ) * tensorCoord 1 1 s) := by
  have h1 : tensorCoord 0 0 ∘ₗ FDComod.act (OqSL.rCoeff q hc 1 0)
        (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) =
      (c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ))) • (tensorCoord 0 1 + (q : ℂ) • tensorCoord 1 0) := by
    apply tensor_pi_ext
    intro a b
    rw [LinearMap.comp_apply, act_rCoeff_one_zero_tmul]
    fin_cases a <;> fin_cases b <;> simp
    all_goals ring
  have h2 : tensorCoord 0 1 ∘ₗ FDComod.act (OqSL.rCoeff q hc 1 0)
        (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) =
      (c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ))) • tensorCoord 1 1 := by
    apply tensor_pi_ext
    intro a b
    rw [LinearMap.comp_apply, act_rCoeff_one_zero_tmul]
    fin_cases a <;> fin_cases b <;> simp
    ring
  have h3 : tensorCoord 1 0 ∘ₗ FDComod.act (OqSL.rCoeff q hc 1 0)
        (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) =
      (c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ))) • ((q : ℂ) • tensorCoord 1 1) := by
    apply tensor_pi_ext
    intro a b
    rw [LinearMap.comp_apply, act_rCoeff_one_zero_tmul]
    fin_cases a <;> fin_cases b <;> simp
    ring
  exact ⟨LinearMap.congr_fun h1 s, LinearMap.congr_fun h2 s, LinearMap.congr_fun h3 s⟩

end Square

section SymProj

variable {q : ℂˣ}

/-- The coordinates of the image of the pivot on the tensor square of the vector comodule. -/
theorem tensorCoord_pivotMap {n : ℕ} (a b : Fin n) (s : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) :
    tensorCoord a b (pivotMap (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n) s) =
      pivotWeight q n a * pivotWeight q n b * tensorCoord a b s := by
  have h : tensorCoord a b ∘ₗ pivotMap (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n) =
      (pivotWeight q n a * pivotWeight q n b) • tensorCoord a b := by
    apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply, pivotMap_tensor]
    change tensorCoord a b (pivotMap (OqSL.vectorComodule q n) v ⊗ₜ[ℂ]
      pivotMap (OqSL.vectorComodule q n) w) = _
    rw [tensorCoord_tmul, pivotMap_vectorComodule_apply, pivotMap_vectorComodule_apply,
      LinearMap.smul_apply, tensorCoord_tmul, smul_eq_mul]
    ring
  exact LinearMap.congr_fun h s

/-- The projection of the tensor square of the vector comodule of `O_q(SL_2)` onto the kernel of
the evaluation, along the invariant vector. -/
noncomputable def symProj (q : ℂˣ) :
    OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2 ⟶
      OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2 :=
  𝟙 _ - (1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ • (cap q ≫ cup q)

/-- The projection `symProj` subtracts the multiple of the invariant vector given by the
invariant form. -/
theorem toLinearMap_symProj_apply (q : ℂˣ) (s : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    FDComod.Hom.toLinearMap (symProj q) s =
      s - ((1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ * capLin q s) • cupVec q := by
  change s - (1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ • (capLin q s • cupVec q) = _
  rw [smul_smul]

/-- The quantum trace of an endomorphism of the tensor square of the vector comodule of
`O_q(SL_2)` composed with the projection `symProj` is `q ^ 2 + 1 + q ^ (-2)` times its
coefficient at `e₀ ⊗ e₀`. -/
theorem quantumTrace_symProj_comp (hq1 : (q : ℂ) ^ 2 ≠ 1) (hq2 : (q : ℂ) ^ 2 ≠ -1)
    (h : OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2 ⟶
      OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) :
    quantumTraceB (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) (symProj q ≫ h) =
      tensorCoord 0 0 (FDComod.Hom.toLinearMap h
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) *
        ((q : ℂ) ^ 2 + 1 + (↑q⁻¹ : ℂ) ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 * (q : ℂ) = 1 := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) (show 0 < 2 by norm_num)
    exact ⟨c, by rw [hc, inv_mul_cancel₀ q.ne_zero]⟩
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hqi : (↑q⁻¹ : ℂ) = (q : ℂ)⁻¹ := by simp
  have hc0 : c ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc
    exact zero_ne_one hc
  have hκ : c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ)) ≠ 0 := by
    refine mul_ne_zero hc0 ?_
    rw [hqi]
    intro h0
    apply hq1
    field_simp at h0
    linear_combination h0
  have hpw : pivotWeight q 2 0 = (q : ℂ) ∧ pivotWeight q 2 1 = (q : ℂ)⁻¹ := by
    simp [pivotWeight]
  -- the raising operator on the tensors of basis vectors
  have hF11 : FDComod.act (OqSL.rCoeff q hc 1 0)
      (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2)
      ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) =
      (c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ))) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
        (Pi.single 1 1 : Fin 2 → ℂ) + (q : ℂ) • ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
        (Pi.single 0 1 : Fin 2 → ℂ))) := by
    rw [act_rCoeff_one_zero_tmul]
    simp only [Pi.single_eq_same, if_true, smul_add, smul_smul]
    simp
    ring_nf
  have hF01 : FDComod.act (OqSL.rCoeff q hc 1 0)
      (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2)
      ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) =
      (c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ))) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
        (Pi.single 0 1 : Fin 2 → ℂ)) := by
    rw [act_rCoeff_one_zero_tmul]
    simp
    ring_nf
  have hF10 : FDComod.act (OqSL.rCoeff q hc 1 0)
      (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2)
      ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      (c ^ 2 * ((q : ℂ) - (↑q⁻¹ : ℂ)) * (q : ℂ)) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
        (Pi.single 0 1 : Fin 2 → ℂ)) := by
    rw [act_rCoeff_one_zero_tmul]
    simp
    ring_nf
  -- the raising operator commutes with `h`
  have hF := fun s => LinearMap.congr_fun (FDComod.act_comm (OqSL.rCoeff q hc 1 0) h) s
  simp only [LinearMap.comp_apply] at hF
  have hco := tensorCoord_act_rCoeff_one_zero (q := q) hc
  -- the four relations between the coordinates of `h`
  have r1 := congrArg (tensorCoord 0 1) (hF ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
    (Pi.single 1 1 : Fin 2 → ℂ)))
  have r2 := congrArg (tensorCoord 1 0) (hF ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
    (Pi.single 1 1 : Fin 2 → ℂ)))
  have r3 := congrArg (tensorCoord 0 0) (hF ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
    (Pi.single 1 1 : Fin 2 → ℂ)))
  have r4 := congrArg (tensorCoord 0 0) (hF ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
    (Pi.single 0 1 : Fin 2 → ℂ)))
  rw [hF11, map_smul, map_add, map_smul, map_smul, map_add, map_smul, (hco _).2.1,
    smul_eq_mul, smul_eq_mul] at r1
  rw [hF11, map_smul, map_add, map_smul, map_smul, map_add, map_smul, (hco _).2.2,
    smul_eq_mul, smul_eq_mul] at r2
  rw [hF01, map_smul, map_smul, (hco _).1, smul_eq_mul] at r3
  rw [hF10, map_smul, map_smul, (hco _).1, smul_eq_mul] at r4
  rw [quantumTrace_apply, FDComod.toLinearMap_comp]
  refine (trace_tensor_pi (n := 2) _).trans ?_
  simp only [LinearMap.comp_apply, tensorCoord_pivotMap, Fin.sum_univ_two, hpw.1, hpw.2]
  rw [toLinearMap_symProj_apply, toLinearMap_symProj_apply, toLinearMap_symProj_apply,
    toLinearMap_symProj_apply]
  simp only [capLin_tmul, cupVec, map_sub, map_smul, smul_eq_mul]
  simp only [Fin.isValue, Units.val_inv_eq_inv_val, inv_pow, Pi.single_eq_same, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, mul_zero, mul_one, sub_self, zero_mul, sub_zero,
    Units.ne_zero, mul_inv_cancel₀, zero_ne_one, one_mul, inv_mul_cancel₀, zero_sub, mul_neg,
    neg_mul, sub_neg_eq_add]
  generalize tensorCoord 0 0 (FDComod.Hom.toLinearMap h
    ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) = α at r3 r4 ⊢
  generalize tensorCoord 1 1 (FDComod.Hom.toLinearMap h
    ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ))) = δ at r1 r2 ⊢
  generalize tensorCoord 0 1 (FDComod.Hom.toLinearMap h
    ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ))) = a at r1 r3 ⊢
  generalize tensorCoord 0 1 (FDComod.Hom.toLinearMap h
    ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) = b at r1 r4 ⊢
  generalize tensorCoord 1 0 (FDComod.Hom.toLinearMap h
    ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ))) = c' at r2 r3 ⊢
  generalize tensorCoord 1 0 (FDComod.Hom.toLinearMap h
    ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) = d at r2 r4 ⊢
  have e1 : a + (q : ℂ) * b = δ := mul_left_cancel₀ hκ r1
  have e2 : c' + (q : ℂ) * d = (q : ℂ) * δ := mul_left_cancel₀ hκ r2
  have e3 : α = a + (q : ℂ) * c' := mul_left_cancel₀ hκ r3
  have e4 : (q : ℂ) * α = b + (q : ℂ) * d := by
    rw [mul_assoc] at r4
    exact mul_left_cancel₀ hκ r4
  have hq2' : 1 + (q : ℂ) ^ 2 ≠ 0 := fun h0 => hq2 (by linear_combination h0)
  have hδ : δ = α := by
    have h0 : (δ - α) * (1 + (q : ℂ) ^ 2) = 0 := by
      linear_combination (-1 : ℂ) * e1 - (q : ℂ) * e2 - e3 - (q : ℂ) * e4
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 hq2'
  subst hδ
  have hb : b = c' := by
    have h0 : (q : ℂ) * (b - c') = 0 := by linear_combination e1 + e3
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hq0
    · exact sub_eq_zero.1 h1
  subst hb
  have ha : a = δ - (q : ℂ) * b := by linear_combination e1
  have hd : d = δ - b / (q : ℂ) := by
    field_simp
    linear_combination e2
  have hq2'' : (q : ℂ) ^ 2 + 1 ≠ 0 := by rwa [add_comm]
  rw [ha, hd]
  field_simp
  ring

end SymProj

section LevelOne

variable {q : ℂˣ}

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the quantum trace of an endomorphism of the tensor square of
the vector comodule of `O_q(SL_2)` composed with the projection `symProj` vanishes. -/
theorem quantumTrace_symProj_comp_eq_zero (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (h : OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2 ⟶
      OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) :
    quantumTraceB (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) (symProj q ≫ h) = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hq1 : (q : ℂ) ^ 2 ≠ 1 := by
    intro h1
    have h4 : (q : ℂ) ^ 4 = 1 := by
      calc (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h1, one_pow]
    rw [h4, h1] at hq
    norm_num at hq
  have hq2 : (q : ℂ) ^ 2 ≠ -1 := by
    intro h1
    have h4 : (q : ℂ) ^ 4 = 1 := by
      calc (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    rw [h4, h1] at hq
    norm_num at hq
  rw [quantumTrace_symProj_comp hq1 hq2]
  have e : (q : ℂ) ^ 2 + 1 + (↑q⁻¹ : ℂ) ^ 2 = 0 := by
    have hqi : (↑q⁻¹ : ℂ) = (q : ℂ)⁻¹ := by simp
    rw [hqi]
    field_simp
    linear_combination hq
  rw [e, mul_zero]

/-- The coevaluation followed by the evaluation is the scalar `1 + q ^ (-2)`. -/
theorem cup_comp_cap (q : ℂˣ) :
    cup q ≫ cap q = (1 + (↑q⁻¹ : ℂ) ^ 2) • 𝟙 (𝟙_ (FDComod ℂ (OqSL ℂ q 2).1)) := by
  apply FDComod.hom_ext
  apply LinearMap.ext_ring
  change capLin q ((1 : ℂ) • cupVec q) = (1 + (↑q⁻¹ : ℂ) ^ 2) • (1 : ℂ)
  rw [one_smul, capLin_cupVec, smul_eq_mul, mul_one]

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the class of the tensor square of the vector comodule of
`O_q(SL_2)` modulo negligible morphisms is isomorphic to the class of the unit comodule. -/
theorem nonempty_quotient_vector_tensor_vector_iso_unit
    (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    Nonempty ((negligibleIdeal q 2).quotientFunctor.obj
        ((⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ : (tilting q 2).FullSubcategory) ⊗
          ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩) ≅
      (negligibleIdeal q 2).quotientFunctor.obj (𝟙_ (tilting q 2).FullSubcategory)) := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hc : (1 + (↑q⁻¹ : ℂ) ^ 2) ≠ 0 := by
    have hqi : (↑q⁻¹ : ℂ) = (q : ℂ)⁻¹ := by simp
    rw [hqi]
    intro h0
    have h1 : (q : ℂ) ^ 2 = -1 := by
      field_simp at h0
      linear_combination h0
    have h4 : (q : ℂ) ^ 4 = 1 := by
      calc (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    rw [h4, h1] at hq
    norm_num at hq
  set tV : (tilting q 2).FullSubcategory :=
    ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ with htV
  let ev : tV ⊗ tV ⟶ 𝟙_ (tilting q 2).FullSubcategory := ObjectProperty.homMk (cap q)
  let coev : 𝟙_ (tilting q 2).FullSubcategory ⟶ tV ⊗ tV := ObjectProperty.homMk (cup q)
  have h1 : 𝟙 (tV ⊗ tV) - (1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ • (ev ≫ coev) ∈
      (negligibleIdeal q 2).hom _ _ := by
    rw [mem_negligibleIdeal_iff_forall_comp]
    intro g
    exact quantumTrace_symProj_comp_eq_zero hq g.hom
  have h2 : coev ≫ ev = (1 + (↑q⁻¹ : ℂ) ^ 2) • 𝟙 (𝟙_ (tilting q 2).FullSubcategory) := by
    ext
    exact cup_comp_cap q
  refine ⟨⟨(negligibleIdeal q 2).quotientFunctor.map ev,
    (1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ • (negligibleIdeal q 2).quotientFunctor.map coev, ?_, ?_⟩⟩
  · rw [Linear.comp_smul, ← Functor.map_comp]
    have h3 := (Ver.quotientFunctor_map_eq_iff _ _).2 h1
    rw [(negligibleIdeal q 2).quotientFunctor.map_smul, CategoryTheory.Functor.map_id] at h3
    exact h3.symm
  · rw [Linear.smul_comp, ← Functor.map_comp, h2,
      (negligibleIdeal q 2).quotientFunctor.map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      CategoryTheory.Functor.map_id]

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the tensor square of the vector object of the Verlinde
category of `SL_2` is isomorphic to the unit object. -/
theorem Ver.nonempty_vector_tensor_vector_iso_unit (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    Nonempty ((negligibleIdeal q 2).quotientFunctor.obj
        ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ⊗
      (negligibleIdeal q 2).quotientFunctor.obj
        ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ≅ 𝟙_ (Ver q 2).1) :=
  nonempty_quotient_vector_tensor_vector_iso_unit hq

end LevelOne

end VerlindeSL
