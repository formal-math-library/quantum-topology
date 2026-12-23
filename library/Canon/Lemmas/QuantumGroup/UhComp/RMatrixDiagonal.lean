/-
The universal R-matrix of the h-adic quantum group with a parameter for each component:
conjugation by the R-matrix on the image of a class map, and the diagonal part.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixRankOne

/-!
# The universal R-matrix of `UhComp.ofSeries` and the class maps

The universal R-matrix of `UhComp.ofSeries k C t` is the product over the components `κ` of the
Dynkin diagram of the images of the R-matrices `D Θ⁻¹` of the algebras `UhB k C (t κ)`, and the
images of different components commute.  Hence a relation `R_κ x = y R_κ` in the completed tensor
square of `UhB k C (t κ)` passes to `UhComp.ofSeries k C t`.  Along the empty word this gives
formula (70) of Habiro and Lê for the diagonal part `D`, with the element `K_i` of the component of
`i`.

## Main results

* `QuantumGroup.UhComp.ofSeries.rMatrixOp_mul_completedTensorMap_classMap`: a relation
  `R_κ x = y R_κ` of one component gives `R (ι_κ ⊗̂ ι_κ) x = (ι_κ ⊗̂ ι_κ) y R`.
* `QuantumGroup.UhB.rMatrixOp_nil_mul_tmul_E_one`, `QuantumGroup.UhB.rMatrixOp_nil_mul_tmul_F_one`:
  `D (E_l ⊗̂ 1) = (E_l ⊗̂ K_l) D` and `D (F_l ⊗̂ 1) = (F_l ⊗̂ K_l⁻¹) D` in `UhB`.
* `QuantumGroup.UhComp.ofSeries.rMatrixOp_nil_mul_tmul_E_one`,
  `QuantumGroup.UhComp.ofSeries.rMatrixOp_nil_mul_tmul_F_one`: the same in `UhComp.ofSeries k C t`.
* `QuantumGroup.UhComp.ofSeries.completedTensorComm_rMatrixOp_nil`: the diagonal part is symmetric.
-/

namespace QuantumGroup

open PowerSeries

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- Formula (70) of Habiro and Lê for `x = E_l`, `y = 1`: the diagonal part `D`, the R-matrix
`D Θ⁻¹` along the empty word, satisfies `D (E_l ⊗̂ 1) = (E_l ⊗̂ K_l) D`. -/
theorem rMatrixOp_nil_mul_tmul_E_one (hC : C.IsFiniteType) (l : I) :
    rMatrixOp k C t hC [] * Hadic.tmul k (E k C t l) 1 =
      Hadic.tmul k (E k C t l) (K k C t l : UhB k C t) * rMatrixOp k C t hC [] := by
  have h := cartan_mul_tmul_one_of_weight k t hC.isUnit_det_pairing t (a := E k C t l) (ε := 1)
    (l := l) fun i => by rw [one_mul, H_mul_E_sub]
  have hK : Hadic.exp k ((X * t : k⟦X⟧) • (((1 : ℤ) * C.d l : ℤ) • H k C t l)) =
      (K k C t l : UhB k C t) := by
    rw [K_eq_exp, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
    congr 2
    push_cast
    rw [nsmul_eq_mul]
    ring
  rw [rMatrixOp_nil]
  rwa [hK] at h

/-- Formula (70) of Habiro and Lê for `x = F_l`, `y = 1`: `D (F_l ⊗̂ 1) = (F_l ⊗̂ K_l⁻¹) D`. -/
theorem rMatrixOp_nil_mul_tmul_F_one (hC : C.IsFiniteType) (l : I) :
    rMatrixOp k C t hC [] * Hadic.tmul k (F k C t l) 1 =
      Hadic.tmul k (F k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
        rMatrixOp k C t hC [] := by
  have h := cartan_mul_tmul_one_of_weight k t hC.isUnit_det_pairing t (a := F k C t l) (ε := -1)
    (l := l) fun i => by rw [neg_one_mul, neg_smul, H_mul_F_sub]
  have hK : Hadic.exp k ((X * t : k⟦X⟧) • (((-1 : ℤ) * C.d l : ℤ) • H k C t l)) =
      (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
    rw [K_inv_eq_exp, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
    congr 2
    push_cast
    rw [nsmul_eq_mul]
    ring
  rw [rMatrixOp_nil]
  rwa [hK] at h

end UhB

namespace UhComp.ofSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- **A relation of one component passes to `UhComp.ofSeries`.**  If the R-matrix `R_κ` of the
algebra `UhB k C (t κ)` of a component `κ` satisfies `R_κ x = y R_κ`, then the universal R-matrix
`R` of `UhComp.ofSeries k C t` satisfies `R (ι_κ ⊗̂ ι_κ) x = (ι_κ ⊗̂ ι_κ) y R` for the class map
`ι_κ`: the factors of `R` of the other components commute with the image of `ι_κ ⊗̂ ι_κ`. -/
theorem rMatrixOp_mul_completedTensorMap_classMap (hC : C.IsFiniteType) (w : List I)
    (κ : C.Component) {x y : Hadic.completedTensor k (UhB k C (t κ)) (UhB k C (t κ))}
    (h : UhB.rMatrixOp k C (t κ) hC w * x = y * UhB.rMatrixOp k C (t κ) hC w) :
    rMatrixOp.ofSeries k C t hC w *
        Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ) x =
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ) y *
        rMatrixOp.ofSeries k C t hC w := by
  classical
  have : Fintype C.Component := Fintype.ofFinite _
  have hP : ∀ z : Hadic.completedTensor k (UhB k C (t κ)) (UhB k C (t κ)),
      Commute
        (((Finset.univ.erase κ).toList.map fun κ' =>
          Hadic.completedTensorMap k (classMap k C t κ') (classMap k C t κ')
            (UhB.rMatrixOp k C (t κ') hC w)).prod)
        (Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ) z) := fun z =>
    Commute.list_prod_left _ _ fun m hm => by
      obtain ⟨κ', hκ', rfl⟩ := List.mem_map.1 hm
      have hne : κ' ≠ κ := (Finset.mem_erase.1 (Finset.mem_toList.1 hκ')).1
      exact Hadic.commute_completedTensorMap k _ _ _ _ (commute_classMap hne)
        (commute_classMap hne) _ _
  rw [rMatrixOp_eq_list_prod k C t hC w (κ :: (Finset.univ.erase κ).toList)
      (List.nodup_cons.2 ⟨fun hκ => (Finset.mem_erase.1 (Finset.mem_toList.1 hκ)).1 rfl,
        Finset.nodup_toList _⟩)
      fun κ' => by
        by_cases hκ' : κ' = κ
        · exact hκ' ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _
            (Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hκ', Finset.mem_univ κ'⟩)),
    List.map_cons, List.prod_cons, mul_assoc, (hP x).eq, ← mul_assoc, ← map_mul, h, map_mul,
    mul_assoc]

/-- Formula (70) of Habiro and Lê in `UhComp.ofSeries k C t`, for `x = E_i`, `y = 1`: the diagonal
part `D`, the universal R-matrix along the empty word, satisfies `D (E_i ⊗̂ 1) = (E_i ⊗̂ K_i) D`,
with the element `K_i = e^{d_i t_i h H_i}` at the parameter of the component of `i`. -/
theorem rMatrixOp_nil_mul_tmul_E_one (hC : C.IsFiniteType) (i : I) :
    rMatrixOp.ofSeries k C t hC [] * Hadic.tmul k (E k C t i) 1 =
      Hadic.tmul k (E k C t i) (K k C t i : ofSeries k C t) * rMatrixOp.ofSeries k C t hC [] := by
  have h := rMatrixOp_mul_completedTensorMap_classMap k C t hC [] (C.component i)
    (UhB.rMatrixOp_nil_mul_tmul_E_one k C (t (C.component i)) hC i)
  rwa [Hadic.completedTensorMap_tmul, Hadic.completedTensorMap_tmul, classMap_E_of_mem rfl,
    classMap_K_of_mem rfl, map_one] at h

/-- Formula (70) of Habiro and Lê in `UhComp.ofSeries k C t`, for `x = F_i`, `y = 1`:
`D (F_i ⊗̂ 1) = (F_i ⊗̂ K_i⁻¹) D`. -/
theorem rMatrixOp_nil_mul_tmul_F_one (hC : C.IsFiniteType) (i : I) :
    rMatrixOp.ofSeries k C t hC [] * Hadic.tmul k (F k C t i) 1 =
      Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) *
        rMatrixOp.ofSeries k C t hC [] := by
  have h := rMatrixOp_mul_completedTensorMap_classMap k C t hC [] (C.component i)
    (UhB.rMatrixOp_nil_mul_tmul_F_one k C (t (C.component i)) hC i)
  rwa [Hadic.completedTensorMap_tmul, Hadic.completedTensorMap_tmul, classMap_F_of_mem rfl,
    classMap_K_inv_of_mem rfl, map_one] at h

/-- **The diagonal part is symmetric**, `D₂₁ = D`: the flip of the two tensor factors fixes
the universal R-matrix of `UhComp.ofSeries k C t` along the empty word. -/
theorem completedTensorComm_rMatrixOp_nil (hC : C.IsFiniteType) :
    Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t) (rMatrixOp.ofSeries k C t hC []) =
      rMatrixOp.ofSeries k C t hC [] := by
  classical
  have : Fintype C.Component := Fintype.ofFinite _
  rw [rMatrixOp_eq_list_prod k C t hC [] Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ), map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun κ _ => ?_)
  have h := AlgHom.congr_fun (Hadic.completedTensorComm_comp_completedTensorMap (k := k)
    (classMap k C t κ) (classMap k C t κ)) (UhB.rMatrixOp k C (t κ) hC [])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, UhB.rMatrixOp_nil,
    UhB.completedTensorComm_cartan] at h
  rw [Function.comp_apply, UhB.rMatrixOp_nil]
  exact h

end UhComp.ofSeries

end QuantumGroup
