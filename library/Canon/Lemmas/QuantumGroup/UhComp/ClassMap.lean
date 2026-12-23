/-
The algebras of the components inside the h-adic quantum group with a parameter for each
component.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Hopf

/-!
# The class maps of `UhComp.ofSeries`

For a component `κ` of the Dynkin diagram of a Cartan datum `C` there is an algebra map
`QuantumGroup.UhComp.ofSeries.classMap k C t κ : UhB k C (t κ) → UhComp.ofSeries k C t` that sends
the generators of the nodes of `κ` to themselves and those of the other nodes to `0`.  The maps of
different components have commuting images, they are compatible with the coproducts, and together
their images generate `UhComp.ofSeries k C t` topologically.  This is how the theory of
`QuantumGroup.UhB`, which has one parameter, is carried over to `QuantumGroup.UhComp.ofSeries`.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.classMap`: the map of the component `κ`.
* `QuantumGroup.UhComp.ofSeries.classLift`: the algebra map out of `UhComp.ofSeries k C t` made of
  algebra maps out of the algebras `UhB k C (t κ)` with commuting images.

## Main statements

* `QuantumGroup.UhComp.ofSeries.classMap_E`, `classMap_F`, `classMap_H`, `classMap_K`,
  `classMap_K_inv`: the values on the generators.
* `QuantumGroup.UhComp.ofSeries.commute_classMap`: the images of different components commute.
* `QuantumGroup.UhComp.ofSeries.comul_classMap`: compatibility with the coproducts.
* `QuantumGroup.UhComp.ofSeries.hom_ext_classMap`: algebra maps that agree on all the images are
  equal.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

section QSerre

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The quantum Serre element of `0` and `y` vanishes when the exponent is positive. -/
theorem qSerre_zero_left (v : kˣ) {n : ℕ} (hn : n ≠ 0) (y : A) : qSerre k v n 0 y = 0 := by
  rw [qSerre]
  refine Finset.sum_eq_zero fun l hl => ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [Nat.sub_zero, zero_pow hn, zero_mul, zero_mul, smul_zero]
  · rw [zero_pow hl0.ne', mul_zero, smul_zero]

/-- The quantum Serre element of `x` and `0` vanishes. -/
theorem qSerre_zero_right (v : kˣ) (n : ℕ) (x : A) : qSerre k v n x 0 = 0 := by
  simp [qSerre]

/-- The quantum Serre element with exponent `1` is the commutator. -/
theorem qSerre_exponent_one (v : kˣ) (x y : A) : qSerre k v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, sub_eq_add_neg]

end QSerre

variable {I : Type*}

namespace UhB

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- An element of a separated algebra that commutes with the images of the generators under an
algebra map from `U_h(𝔤)` commutes with the whole image. -/
theorem commute_map_of_generators {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : UhB k C t →ₐ[k⟦X⟧] B) {b : B}
    (hE : ∀ i, Commute b (φ (E k C t i))) (hF : ∀ i, Commute b (φ (F k C t i)))
    (hH : ∀ i, Commute b (φ (H k C t i))) (x : UhB k C t) : Commute b (φ x) := by
  have key : (LinearMap.mulLeft k⟦X⟧ b - LinearMap.mulRight k⟦X⟧ b) ∘ₗ φ.toLinearMap = 0 := by
    refine linearMap_eq_zero_of_mul_right _ ?_ ?_ ?_ ?_
    · simp
    all_goals
      intro x i hx
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, sub_eq_zero, map_mul] at hx ⊢
      first
        | rw [← mul_assoc, hx, mul_assoc, (hE i).eq, mul_assoc]
        | rw [← mul_assoc, hx, mul_assoc, (hF i).eq, mul_assoc]
        | rw [← mul_assoc, hx, mul_assoc, (hH i).eq, mul_assoc]
  have h := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply, sub_eq_zero] at h
  exact h

end UhB

namespace UhComp.ofSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : C.Component → k⟦X⟧)

section Def

open Classical in
/-- The value of the class map of `κ` on `E_i`: the generator `E_i` for a node `i` of `κ`, and
`0` for the other nodes. -/
noncomputable def classE (κ : C.Component) (i : I) : ofSeries k C t :=
  if C.component i = κ then E k C t i else 0

open Classical in
/-- The value of the class map of `κ` on `F_i`: the generator `F_i` for a node `i` of `κ`, and
`0` for the other nodes. -/
noncomputable def classF (κ : C.Component) (i : I) : ofSeries k C t :=
  if C.component i = κ then F k C t i else 0

open Classical in
/-- The value of the class map of `κ` on `H_i`: the generator `H_i` for a node `i` of `κ`, and
`0` for the other nodes. -/
noncomputable def classH (κ : C.Component) (i : I) : ofSeries k C t :=
  if C.component i = κ then H k C t i else 0

variable {k C t}

theorem classE_of_mem {κ : C.Component} {i : I} (h : C.component i = κ) :
    classE k C t κ i = E k C t i :=
  if_pos h

theorem classE_of_not_mem {κ : C.Component} {i : I} (h : C.component i ≠ κ) :
    classE k C t κ i = 0 :=
  if_neg h

theorem classF_of_mem {κ : C.Component} {i : I} (h : C.component i = κ) :
    classF k C t κ i = F k C t i :=
  if_pos h

theorem classF_of_not_mem {κ : C.Component} {i : I} (h : C.component i ≠ κ) :
    classF k C t κ i = 0 :=
  if_neg h

theorem classH_of_mem {κ : C.Component} {i : I} (h : C.component i = κ) :
    classH k C t κ i = H k C t i :=
  if_pos h

theorem classH_of_not_mem {κ : C.Component} {i : I} (h : C.component i ≠ κ) :
    classH k C t κ i = 0 :=
  if_neg h

variable (k C t)

/-- The generators of the nodes of a component `κ`, with `0` at the other nodes, satisfy the
defining relations of `UhB k C (t κ)`. -/
theorem classMap_relations (κ : C.Component) :
    ∀ r ∈ UhB.relators k (t κ) C,
      UhB.preEval k (classE k C t κ) (classF k C t κ) (classH k C t κ) r = 0 := by
  refine UhB.preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
  · by_cases hi : C.component i = κ
    · by_cases hj : C.component j = κ
      · rw [classH_of_mem hi, classH_of_mem hj, H_mul_H]
      · rw [classH_of_not_mem hj, mul_zero, zero_mul]
    · rw [classH_of_not_mem hi, mul_zero, zero_mul]
  · by_cases hj : C.component j = κ
    · by_cases hi : C.component i = κ
      · rw [classH_of_mem hi, classE_of_mem hj, H_mul_E_sub]
      · rw [classH_of_not_mem hi, zero_mul, mul_zero, sub_zero,
          CartanDatum.cartan_eq_zero_of_component_ne (hj ▸ hi), zero_smul]
    · rw [classE_of_not_mem hj, mul_zero, zero_mul, sub_zero, smul_zero]
  · by_cases hj : C.component j = κ
    · by_cases hi : C.component i = κ
      · rw [classH_of_mem hi, classF_of_mem hj, H_mul_F_sub]
      · rw [classH_of_not_mem hi, zero_mul, mul_zero, sub_zero,
          CartanDatum.cartan_eq_zero_of_component_ne (hj ▸ hi), zero_smul, neg_zero]
    · rw [classF_of_not_mem hj, mul_zero, zero_mul, sub_zero, smul_zero, neg_zero]
  · by_cases hi : C.component i = κ
    · rw [classE_of_mem hi, classF_of_mem hi, classH_of_mem hi, E_mul_F_sub,
        cartan_eq_cartanEval, hi]
    · rw [classE_of_not_mem hi, classH_of_not_mem hi, zero_mul, mul_zero, sub_zero,
        UhB.cartanEval_zero_cartanSeries]
  · by_cases hi : C.component i = κ
    · by_cases hj : C.component j = κ
      · rw [classE_of_mem hi, classF_of_mem hj, E_mul_F_of_ne k C t hij]
      · rw [classF_of_not_mem hj, mul_zero, zero_mul]
    · rw [classE_of_not_mem hi, mul_zero, zero_mul]
  · obtain ⟨m, hm, -⟩ := UhB.serreExp_eq_succ C hij
    by_cases hi : C.component i = κ
    · by_cases hj : C.component j = κ
      · rw [classE_of_mem hi, classE_of_mem hj, ← hi]
        exact qSerre_E k C t hij
      · rw [classE_of_not_mem hj, qSerre_zero_right]
    · rw [classE_of_not_mem hi, hm, qSerre_zero_left _ (Nat.succ_ne_zero m)]
  · obtain ⟨m, hm, -⟩ := UhB.serreExp_eq_succ C hij
    by_cases hi : C.component i = κ
    · by_cases hj : C.component j = κ
      · rw [classF_of_mem hi, classF_of_mem hj, ← hi]
        exact qSerre_F k C t hij
      · rw [classF_of_not_mem hj, qSerre_zero_right]
    · rw [classF_of_not_mem hi, hm, qSerre_zero_left _ (Nat.succ_ne_zero m)]

/-- The **class map** of a component `κ` of the Dynkin diagram: the algebra map from the
quantum group `UhB k C (t κ)` with the single parameter `t κ` to `UhComp.ofSeries k C t` that sends
the generators `E_i`, `F_i`, `H_i` of the nodes `i` of `κ` to themselves and those of the other
nodes to `0`. -/
noncomputable def classMap (κ : C.Component) : UhB k C (t κ) →ₐ[k⟦X⟧] ofSeries k C t :=
  UhB.lift k C (t κ) (classE k C t κ) (classF k C t κ) (classH k C t κ)
    (classMap_relations k C t κ)

end Def

variable {k C t}

section Values

variable {κ : C.Component} {i : I}

theorem classMap_E_of_mem (h : C.component i = κ) :
    classMap k C t κ (UhB.E k C (t κ) i) = E k C t i := by
  rw [classMap, UhB.lift_E, classE_of_mem h]

theorem classMap_E_of_not_mem (h : C.component i ≠ κ) :
    classMap k C t κ (UhB.E k C (t κ) i) = 0 := by
  rw [classMap, UhB.lift_E, classE_of_not_mem h]

theorem classMap_F_of_mem (h : C.component i = κ) :
    classMap k C t κ (UhB.F k C (t κ) i) = F k C t i := by
  rw [classMap, UhB.lift_F, classF_of_mem h]

theorem classMap_F_of_not_mem (h : C.component i ≠ κ) :
    classMap k C t κ (UhB.F k C (t κ) i) = 0 := by
  rw [classMap, UhB.lift_F, classF_of_not_mem h]

theorem classMap_H_of_mem (h : C.component i = κ) :
    classMap k C t κ (UhB.H k C (t κ) i) = H k C t i := by
  rw [classMap, UhB.lift_H, classH_of_mem h]

theorem classMap_H_of_not_mem (h : C.component i ≠ κ) :
    classMap k C t κ (UhB.H k C (t κ) i) = 0 := by
  rw [classMap, UhB.lift_H, classH_of_not_mem h]

theorem classMap_K_of_mem (h : C.component i = κ) :
    classMap k C t κ (UhB.K k C (t κ) i : UhB k C (t κ)) = (K k C t i : ofSeries k C t) := by
  rw [UhB.K_eq_cartanEval, UhB.map_cartanEval, classMap_H_of_mem h, K_eq_cartanEval, h]

theorem classMap_K_of_not_mem (h : C.component i ≠ κ) :
    classMap k C t κ (UhB.K k C (t κ) i : UhB k C (t κ)) = 1 := by
  rw [UhB.K_eq_cartanEval, UhB.map_cartanEval, classMap_H_of_not_mem h, UhB.cartanEval_zero_exp]

theorem classMap_K_inv_of_mem (h : C.component i = κ) :
    classMap k C t κ (((UhB.K k C (t κ) i)⁻¹ : (UhB k C (t κ))ˣ) : UhB k C (t κ)) =
      (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) := by
  rw [UhB.K_inv_eq_cartanEval, UhB.map_cartanEval, classMap_H_of_mem h, K_inv_eq_cartanEval, h]

theorem classMap_K_inv_of_not_mem (h : C.component i ≠ κ) :
    classMap k C t κ (((UhB.K k C (t κ) i)⁻¹ : (UhB k C (t κ))ˣ) : UhB k C (t κ)) = 1 := by
  have h1 : classMap k C t κ (((UhB.K k C (t κ) i)⁻¹ : (UhB k C (t κ))ˣ) : UhB k C (t κ)) *
      classMap k C t κ (UhB.K k C (t κ) i : UhB k C (t κ)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rwa [classMap_K_of_not_mem h, mul_one] at h1

variable (κ i)

/-- The class map of `κ` sends `E_i` to `E_i` for a node `i` of `κ`, and to `0` otherwise. -/
theorem classMap_E [Decidable (C.component i = κ)] :
    classMap k C t κ (UhB.E k C (t κ) i) = if C.component i = κ then E k C t i else 0 := by
  split_ifs with h
  · exact classMap_E_of_mem h
  · exact classMap_E_of_not_mem h

/-- The class map of `κ` sends `F_i` to `F_i` for a node `i` of `κ`, and to `0` otherwise. -/
theorem classMap_F [Decidable (C.component i = κ)] :
    classMap k C t κ (UhB.F k C (t κ) i) = if C.component i = κ then F k C t i else 0 := by
  split_ifs with h
  · exact classMap_F_of_mem h
  · exact classMap_F_of_not_mem h

/-- The class map of `κ` sends `H_i` to `H_i` for a node `i` of `κ`, and to `0` otherwise. -/
theorem classMap_H [Decidable (C.component i = κ)] :
    classMap k C t κ (UhB.H k C (t κ) i) = if C.component i = κ then H k C t i else 0 := by
  split_ifs with h
  · exact classMap_H_of_mem h
  · exact classMap_H_of_not_mem h

/-- The class map of `κ` sends `K_i` to `K_i` for a node `i` of `κ`, and to `1` otherwise. -/
theorem classMap_K [Decidable (C.component i = κ)] :
    classMap k C t κ (UhB.K k C (t κ) i : UhB k C (t κ)) =
      if C.component i = κ then (K k C t i : ofSeries k C t) else 1 := by
  split_ifs with h
  · exact classMap_K_of_mem h
  · exact classMap_K_of_not_mem h

/-- The class map of `κ` sends `K_i⁻¹` to `K_i⁻¹` for a node `i` of `κ`, and to `1`
otherwise. -/
theorem classMap_K_inv [Decidable (C.component i = κ)] :
    classMap k C t κ (((UhB.K k C (t κ) i)⁻¹ : (UhB k C (t κ))ˣ) : UhB k C (t κ)) =
      if C.component i = κ then (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) else 1 := by
  split_ifs with h
  · exact classMap_K_inv_of_mem h
  · exact classMap_K_inv_of_not_mem h

end Values

section Commute

/-- The exponent of the quantum Serre relation of two nodes of different components is `1`. -/
theorem serreExp_of_component_ne {i j : I} (h : C.component i ≠ C.component j) :
    C.serreExp i j = 1 := by
  rw [CartanDatum.serreExp, CartanDatum.cartan_eq_zero_of_component_ne h]
  rfl

variable (k t) in
/-- `E_i` and `E_j` commute for nodes of different components. -/
theorem E_commute_E {i j : I} (h : C.component i ≠ C.component j) :
    Commute (E k C t i) (E k C t j) := by
  have hij : i ≠ j := fun e => h (congrArg C.component e)
  have hS := qSerre_E k C t hij
  rwa [serreExp_of_component_ne h, qSerre_exponent_one, sub_eq_zero] at hS

variable (k t) in
/-- `F_i` and `F_j` commute for nodes of different components. -/
theorem F_commute_F {i j : I} (h : C.component i ≠ C.component j) :
    Commute (F k C t i) (F k C t j) := by
  have hij : i ≠ j := fun e => h (congrArg C.component e)
  have hS := qSerre_F k C t hij
  rwa [serreExp_of_component_ne h, qSerre_exponent_one, sub_eq_zero] at hS

variable (k t) in
/-- `H_i` and `E_j` commute for nodes of different components. -/
theorem H_commute_E {i j : I} (h : C.component i ≠ C.component j) :
    Commute (H k C t i) (E k C t j) := by
  have hS := H_mul_E_sub k C t i j
  rwa [CartanDatum.cartan_eq_zero_of_component_ne h, zero_smul, sub_eq_zero] at hS

variable (k t) in
/-- `H_i` and `F_j` commute for nodes of different components. -/
theorem H_commute_F {i j : I} (h : C.component i ≠ C.component j) :
    Commute (H k C t i) (F k C t j) := by
  have hS := H_mul_F_sub k C t i j
  rwa [CartanDatum.cartan_eq_zero_of_component_ne h, zero_smul, neg_zero, sub_eq_zero] at hS

/-- The generators of a node outside a component `κ` commute with the image of the class map
of `κ`. -/
theorem generators_commute_classMap {κ : C.Component} {j : I} (hj : C.component j ≠ κ)
    (x : UhB k C (t κ)) :
    Commute (E k C t j) (classMap k C t κ x) ∧ Commute (F k C t j) (classMap k C t κ x) ∧
      Commute (H k C t j) (classMap k C t κ x) := by
  classical
  have hne : ∀ i, C.component i = κ → C.component j ≠ C.component i := fun i hi => hi ▸ hj
  refine ⟨UhB.commute_map_of_generators _ (fun i => ?_) (fun i => ?_) (fun i => ?_) x,
    UhB.commute_map_of_generators _ (fun i => ?_) (fun i => ?_) (fun i => ?_) x,
    UhB.commute_map_of_generators _ (fun i => ?_) (fun i => ?_) (fun i => ?_) x⟩
  · rw [classMap_E]
    split_ifs with hi
    · exact E_commute_E k t (hne i hi)
    · exact Commute.zero_right _
  · rw [classMap_F]
    split_ifs with hi
    · exact E_mul_F_of_ne k C t fun e => hne i hi (congrArg C.component e)
    · exact Commute.zero_right _
  · rw [classMap_H]
    split_ifs with hi
    · exact (H_commute_E k t (hne i hi).symm).symm
    · exact Commute.zero_right _
  · rw [classMap_E]
    split_ifs with hi
    · exact (E_mul_F_of_ne k C t fun e => hne i hi (congrArg C.component e.symm)).symm
    · exact Commute.zero_right _
  · rw [classMap_F]
    split_ifs with hi
    · exact F_commute_F k t (hne i hi)
    · exact Commute.zero_right _
  · rw [classMap_H]
    split_ifs with hi
    · exact (H_commute_F k t (hne i hi).symm).symm
    · exact Commute.zero_right _
  · rw [classMap_E]
    split_ifs with hi
    · exact H_commute_E k t (hne i hi)
    · exact Commute.zero_right _
  · rw [classMap_F]
    split_ifs with hi
    · exact H_commute_F k t (hne i hi)
    · exact Commute.zero_right _
  · rw [classMap_H]
    split_ifs with hi
    · exact H_mul_H k C t j i
    · exact Commute.zero_right _

/-- **The images of the class maps of different components commute.** -/
theorem commute_classMap {κ κ' : C.Component} (h : κ ≠ κ') (x : UhB k C (t κ))
    (y : UhB k C (t κ')) : Commute (classMap k C t κ x) (classMap k C t κ' y) := by
  classical
  refine UhB.commute_map_of_generators _ (fun j => ?_) (fun j => ?_) (fun j => ?_) y
  · rw [classMap_E]
    split_ifs with hj
    · exact (generators_commute_classMap (fun e => h (e.symm.trans hj)) x).1.symm
    · exact Commute.zero_right _
  · rw [classMap_F]
    split_ifs with hj
    · exact (generators_commute_classMap (fun e => h (e.symm.trans hj)) x).2.1.symm
    · exact Commute.zero_right _
  · rw [classMap_H]
    split_ifs with hj
    · exact (generators_commute_classMap (fun e => h (e.symm.trans hj)) x).2.2.symm
    · exact Commute.zero_right _

end Commute

section Hopf

variable (k C t)

/-- **The class maps are compatible with the coproducts**:
`Δ ∘ ι_κ = (ι_κ ⊗̂ ι_κ) ∘ Δ_κ`. -/
theorem comul_comp_classMap (κ : C.Component) :
    (comul k C t).comp (classMap k C t κ) =
      (Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)).comp
        (UhB.comul k C (t κ)) := by
  classical
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, UhB.comul_E, map_add,
      Hadic.completedTensorMap_tmul, Hadic.completedTensorMap_tmul, map_one, classMap_E,
      classMap_K]
    split_ifs with hi
    · rw [comul_E]
    · rw [map_zero, Hadic.zero_tmul, Hadic.tmul_zero, add_zero]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, UhB.comul_F, map_add,
      Hadic.completedTensorMap_tmul, Hadic.completedTensorMap_tmul, map_one, classMap_F,
      classMap_K_inv]
    split_ifs with hi
    · rw [comul_F]
    · rw [map_zero, Hadic.zero_tmul, Hadic.tmul_zero, add_zero]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, UhB.comul_H, map_add,
      Hadic.completedTensorMap_tmul, Hadic.completedTensorMap_tmul, map_one, classMap_H]
    split_ifs with hi
    · rw [comul_H]
    · rw [map_zero, Hadic.zero_tmul, Hadic.tmul_zero, add_zero]

/-- `Δ (ι_κ x) = (ι_κ ⊗̂ ι_κ) (Δ_κ x)`. -/
theorem comul_classMap (κ : C.Component) (x : UhB k C (t κ)) :
    comul k C t (classMap k C t κ x) =
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ) (UhB.comul k C (t κ) x) :=
  AlgHom.congr_fun (comul_comp_classMap k C t κ) x

end Hopf

section Generation

variable (k C t) in
/-- Every generator `E_i` is in the image of the class map of its component. -/
theorem classMap_component_E (i : I) :
    classMap k C t (C.component i) (UhB.E k C (t (C.component i)) i) = E k C t i :=
  classMap_E_of_mem rfl

variable (k C t) in
/-- Every generator `F_i` is in the image of the class map of its component. -/
theorem classMap_component_F (i : I) :
    classMap k C t (C.component i) (UhB.F k C (t (C.component i)) i) = F k C t i :=
  classMap_F_of_mem rfl

variable (k C t) in
/-- Every generator `H_i` is in the image of the class map of its component. -/
theorem classMap_component_H (i : I) :
    classMap k C t (C.component i) (UhB.H k C (t (C.component i)) i) = H k C t i :=
  classMap_H_of_mem rfl

/-- Two algebra maps from `UhComp.ofSeries k C t` to a separated algebra that agree on the images of
all the class maps are equal. -/
theorem hom_ext_classMap {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {φ ψ : ofSeries k C t →ₐ[k⟦X⟧] B}
    (h : ∀ κ, φ.comp (classMap k C t κ) = ψ.comp (classMap k C t κ)) : φ = ψ := by
  refine hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · have h1 := AlgHom.congr_fun (h (C.component i)) (UhB.E k C (t (C.component i)) i)
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, classMap_component_E] at h1
  · have h1 := AlgHom.congr_fun (h (C.component i)) (UhB.F k C (t (C.component i)) i)
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, classMap_component_F] at h1
  · have h1 := AlgHom.congr_fun (h (C.component i)) (UhB.H k C (t (C.component i)) i)
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, classMap_component_H] at h1

end Generation

section ClassLift

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
  (φ : ∀ κ : C.Component, UhB k C (t κ) →ₐ[k⟦X⟧] B)

/-- Algebra maps out of the algebras `UhB k C (t κ)` of the components whose images commute
send the generators of the nodes, each taken in the algebra of its component, to elements that
satisfy the defining relations of `UhComp.ofSeries k C t`. -/
theorem classLift_relations
    (hφ : ∀ κ κ', κ ≠ κ' → ∀ x y, Commute (φ κ x) (φ κ' y)) :
    ∀ r ∈ relators k C t, UhB.preEval k
      (fun i => φ (C.component i) (UhB.E k C (t (C.component i)) i))
      (fun i => φ (C.component i) (UhB.F k C (t (C.component i)) i))
      (fun i => φ (C.component i) (UhB.H k C (t (C.component i)) i)) r = 0 := by
  -- the relations between two nodes, for components given as variables
  have hHH : ∀ (κ κ' : C.Component) (i j : I),
      φ κ (UhB.H k C (t κ) i) * φ κ' (UhB.H k C (t κ') j) =
        φ κ' (UhB.H k C (t κ') j) * φ κ (UhB.H k C (t κ) i) := by
    intro κ κ' i j
    by_cases h : κ = κ'
    · subst h
      rw [← map_mul, ← map_mul, UhB.H_mul_H]
    · exact hφ κ κ' h _ _
  have hHE : ∀ (κ κ' : C.Component) (i j : I), (κ ≠ κ' → C.cartan i j = 0) →
      φ κ (UhB.H k C (t κ) i) * φ κ' (UhB.E k C (t κ') j) -
          φ κ' (UhB.E k C (t κ') j) * φ κ (UhB.H k C (t κ) i) =
        C.cartan i j • φ κ' (UhB.E k C (t κ') j) := by
    intro κ κ' i j h0
    by_cases h : κ = κ'
    · subst h
      rw [← map_mul, ← map_mul, ← map_sub, UhB.H_mul_E_sub, map_zsmul]
    · rw [h0 h, zero_smul, sub_eq_zero]
      exact hφ κ κ' h _ _
  have hHF : ∀ (κ κ' : C.Component) (i j : I), (κ ≠ κ' → C.cartan i j = 0) →
      φ κ (UhB.H k C (t κ) i) * φ κ' (UhB.F k C (t κ') j) -
          φ κ' (UhB.F k C (t κ') j) * φ κ (UhB.H k C (t κ) i) =
        -(C.cartan i j • φ κ' (UhB.F k C (t κ') j)) := by
    intro κ κ' i j h0
    by_cases h : κ = κ'
    · subst h
      rw [← map_mul, ← map_mul, ← map_sub, UhB.H_mul_F_sub, map_neg, map_zsmul]
    · rw [h0 h, zero_smul, neg_zero, sub_eq_zero]
      exact hφ κ κ' h _ _
  have hEF : ∀ (κ κ' : C.Component) (i j : I), i ≠ j →
      φ κ (UhB.E k C (t κ) i) * φ κ' (UhB.F k C (t κ') j) =
        φ κ' (UhB.F k C (t κ') j) * φ κ (UhB.E k C (t κ) i) := by
    intro κ κ' i j hij
    by_cases h : κ = κ'
    · subst h
      rw [← map_mul, ← map_mul, UhB.E_mul_F_of_ne k C (t κ) hij]
    · exact hφ κ κ' h _ _
  have hSE : ∀ (κ κ' : C.Component) (i j : I), i ≠ j → (κ ≠ κ' → C.serreExp i j = 1) →
      qSerre k⟦X⟧ (UhB.q k (t κ) ^ C.d i) (C.serreExp i j) (φ κ (UhB.E k C (t κ) i))
        (φ κ' (UhB.E k C (t κ') j)) = 0 := by
    intro κ κ' i j hij h1
    by_cases h : κ = κ'
    · subst h
      rw [← map_qSerre, UhB.qSerre_E k C (t κ) hij, map_zero]
    · rw [h1 h, qSerre_exponent_one, sub_eq_zero]
      exact hφ κ κ' h _ _
  have hSF : ∀ (κ κ' : C.Component) (i j : I), i ≠ j → (κ ≠ κ' → C.serreExp i j = 1) →
      qSerre k⟦X⟧ (UhB.q k (t κ) ^ C.d i) (C.serreExp i j) (φ κ (UhB.F k C (t κ) i))
        (φ κ' (UhB.F k C (t κ') j)) = 0 := by
    intro κ κ' i j hij h1
    by_cases h : κ = κ'
    · subst h
      rw [← map_qSerre, UhB.qSerre_F k C (t κ) hij, map_zero]
    · rw [h1 h, qSerre_exponent_one, sub_eq_zero]
      exact hφ κ κ' h _ _
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => hHH _ _ i j)
    (fun i j => hHE _ _ i j CartanDatum.cartan_eq_zero_of_component_ne)
    (fun i j => hHF _ _ i j CartanDatum.cartan_eq_zero_of_component_ne) (fun i => ?_)
    (fun i j hij => hEF _ _ i j hij)
    (fun i j hij => hSE _ _ i j hij serreExp_of_component_ne)
    (fun i j hij => hSF _ _ i j hij serreExp_of_component_ne)
  rw [← map_mul, ← map_mul, ← map_sub, UhB.E_mul_F_sub, UhB.map_cartan]

/-- **The algebra map out of `UhComp.ofSeries k C t` made of algebra maps out of the algebras of the
components**: for algebra maps `φ κ : UhB k C (t κ) → B` to a separated and complete algebra
whose images commute for different components, the algebra map `UhComp.ofSeries k C t → B` that
sends the generators of a node `i` to the images under `φ κ` of the generators of `i`, for the
component `κ` of `i`. -/
noncomputable def classLift (hφ : ∀ κ κ', κ ≠ κ' → ∀ x y, Commute (φ κ x) (φ κ' y)) :
    ofSeries k C t →ₐ[k⟦X⟧] B :=
  lift k C t _ _ _ (classLift_relations φ hφ)

variable (hφ : ∀ κ κ', κ ≠ κ' → ∀ x y, Commute (φ κ x) (φ κ' y))

@[simp]
theorem classLift_E (i : I) :
    classLift φ hφ (E k C t i) = φ (C.component i) (UhB.E k C (t (C.component i)) i) :=
  lift_E _ _ _ _ i

@[simp]
theorem classLift_F (i : I) :
    classLift φ hφ (F k C t i) = φ (C.component i) (UhB.F k C (t (C.component i)) i) :=
  lift_F _ _ _ _ i

@[simp]
theorem classLift_H (i : I) :
    classLift φ hφ (H k C t i) = φ (C.component i) (UhB.H k C (t (C.component i)) i) :=
  lift_H _ _ _ _ i

/-- The map made of the `φ κ` restricts to `φ κ` along the class map of `κ`, when `φ κ` kills
the generators of the nodes outside `κ`. -/
theorem classLift_comp_classMap (κ : C.Component)
    (hE : ∀ i, C.component i ≠ κ → φ κ (UhB.E k C (t κ) i) = 0)
    (hF : ∀ i, C.component i ≠ κ → φ κ (UhB.F k C (t κ) i) = 0)
    (hH : ∀ i, C.component i ≠ κ → φ κ (UhB.H k C (t κ) i) = 0) :
    (classLift φ hφ).comp (classMap k C t κ) = φ κ := by
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · by_cases hi : C.component i = κ
    · subst hi
      rw [AlgHom.comp_apply, classMap_component_E, classLift_E]
    · rw [AlgHom.comp_apply, classMap_E_of_not_mem hi, map_zero, hE i hi]
  · by_cases hi : C.component i = κ
    · subst hi
      rw [AlgHom.comp_apply, classMap_component_F, classLift_F]
    · rw [AlgHom.comp_apply, classMap_F_of_not_mem hi, map_zero, hF i hi]
  · by_cases hi : C.component i = κ
    · subst hi
      rw [AlgHom.comp_apply, classMap_component_H, classLift_H]
    · rw [AlgHom.comp_apply, classMap_H_of_not_mem hi, map_zero, hH i hi]

end ClassLift

end UhComp.ofSeries

end QuantumGroup
