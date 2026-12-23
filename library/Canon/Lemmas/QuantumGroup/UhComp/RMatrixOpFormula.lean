/-
The R-matrix `D Θ⁻¹` of the h-adic quantum group with a parameter for each component: the product
over the components in closed form.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixCartan
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixFormula
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.Hadic.Transport

/-!
# The product over the components of the R-matrices `D Θ⁻¹`

For the `h`-adic quantum group `UhComp.ofSeries k C t` with a parameter `t κ` for each component `κ`
of the Dynkin diagram, the product over the components of the images under the class maps of the
R-matrices `D Θ⁻¹` of the algebras `UhB k C (t κ)` along a word `w` is `D · τ(ν(R̃))`, where
`D = exp (h • ∑_{i,j} t_i d_i c_ij d_j • H_i ⊗̂ H_j)`, every node at the parameter `t_i` of its
component, `R̃` is the root part of the algebra at the parameters `-t`, `ν` is the algebra map from
`UhComp.ofSeries k C (-t)` to `UhComp.ofSeries k C t` that fixes the generators and `τ` is the flip.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.negHomSymm k C t`: the algebra map `ν`.

## Main results

* `QuantumGroup.UhComp.ofSeries.list_prod_map_classMap_rMatrixOp`: the product in closed form.
* `QuantumGroup.UhComp.ofSeries.list_prod_map_classMap_rMatrixOp_const`: for a constant family the
  product is `UhB.rMatrixOp`.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

open PowerSeries

section NegHom

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The images of the algebras of two different components at the opposite parameters, under
the maps of `UhB` that fix the generators followed by the class maps, commute. -/
theorem commute_classMap_comp_negHomSymm {κ κ' : C.Component} (h : κ ≠ κ')
    (x : UhB k C (-t κ)) (y : UhB k C (-t κ')) :
    Commute (((classMap k C t κ).comp (UhB.negHomSymm k C (t κ))) x)
      (((classMap k C t κ').comp (UhB.negHomSymm k C (t κ'))) y) :=
  commute_classMap h (UhB.negHomSymm k C (t κ) x) (UhB.negHomSymm k C (t κ') y)

/-- The algebra map from `UhComp.ofSeries k C (-t)`, the algebra at the opposite parameters, to
`UhComp.ofSeries k C t` that sends the generators `E_i`, `F_i`, `H_i` to the generators of the same
name. -/
noncomputable def negHomSymm : ofSeries k C (fun κ => -t κ) →ₐ[k⟦X⟧] ofSeries k C t :=
  classLift (k := k) (C := C) (t := fun κ => -t κ) (B := ofSeries k C t)
    (fun κ => (classMap k C t κ).comp (UhB.negHomSymm k C (t κ)))
    fun _ _ h x y => commute_classMap_comp_negHomSymm k C t h x y

@[simp]
theorem negHomSymm_E (i : I) : negHomSymm k C t (E k C (fun κ => -t κ) i) = E k C t i := by
  rw [negHomSymm, classLift_E, AlgHom.comp_apply, UhB.negHomSymm_E, classMap_component_E]

@[simp]
theorem negHomSymm_F (i : I) : negHomSymm k C t (F k C (fun κ => -t κ) i) = F k C t i := by
  rw [negHomSymm, classLift_F, AlgHom.comp_apply, UhB.negHomSymm_F, classMap_component_F]

@[simp]
theorem negHomSymm_H (i : I) : negHomSymm k C t (H k C (fun κ => -t κ) i) = H k C t i := by
  rw [negHomSymm, classLift_H, AlgHom.comp_apply, UhB.negHomSymm_H, classMap_component_H]

/-- The map that fixes the generators is compatible with the class maps: on the algebra of a
component at the opposite parameter it is the map of `UhB` that fixes the generators, followed
by the class map. -/
theorem negHomSymm_comp_classMap (κ : C.Component) :
    (negHomSymm k C t).comp (classMap k C (fun κ => -t κ) κ) =
      (classMap k C t κ).comp (UhB.negHomSymm k C (t κ)) :=
  classLift_comp_classMap _ _ κ
    (fun i hi => by rw [AlgHom.comp_apply, UhB.negHomSymm_E, classMap_E_of_not_mem hi])
    (fun i hi => by rw [AlgHom.comp_apply, UhB.negHomSymm_F, classMap_F_of_not_mem hi])
    fun i hi => by rw [AlgHom.comp_apply, UhB.negHomSymm_H, classMap_H_of_not_mem hi]

/-- For a constant family of parameters the map from `UhComp.ofSeries k C (-t)` that fixes the
generators is the map of `UhB` that fixes the generators. -/
theorem negHomSymm_const (τ : k⟦X⟧) :
    negHomSymm k C (fun _ => τ) = UhB.negHomSymm k C τ :=
  UhB.hom_ext (fun i => (negHomSymm_E k C (fun _ => τ) i).trans (UhB.negHomSymm_E k C τ i).symm)
    (fun i => (negHomSymm_F k C (fun _ => τ) i).trans (UhB.negHomSymm_F k C τ i).symm)
    fun i => (negHomSymm_H k C (fun _ => τ) i).trans (UhB.negHomSymm_H k C τ i).symm

end NegHom

section Product

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- **The product over the components of the R-matrices `D Θ⁻¹`.**  The product over a list of
all components `κ` of the Dynkin diagram without repetitions of the images under the class
maps of the elements `D Θ⁻¹` of the algebras `UhB k C (t κ)` along a word `w` is `D · τ(ν(R̃))`:
the Cartan part `D = cartanPart k C t t` times the flip of the image, under the map from
`UhComp.ofSeries k C (-t)` that fixes the generators, of the root part `R̃ = rootPart k C (-t) w`.
-/
theorem list_prod_map_classMap_rMatrixOp (hC : C.IsFiniteType) (w : List I)
    (l : List C.Component) (hl : l.Nodup) (hall : ∀ κ, κ ∈ l) :
    (l.map fun κ => Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrixOp k C (t κ) hC w)).prod =
      cartanPart k C t t *
        Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)
          (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
            (rootPart k C (fun κ => -t κ) w)) := by
  -- the flip and the maps that fix the generators pass through the class maps
  have hnat : ∀ κ,
      (Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)).comp
          ((Hadic.completedTensorComm k (UhB k C (t κ)) (UhB k C (t κ))).comp
            (Hadic.completedTensorMap k (UhB.negHomSymm k C (t κ)) (UhB.negHomSymm k C (t κ)))) =
        ((Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)).comp
          (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t))).comp
            (Hadic.completedTensorMap k (classMap k C (fun κ => -t κ) κ)
              (classMap k C (fun κ => -t κ) κ)) := fun κ => by
    rw [← AlgHom.comp_assoc, ← Hadic.completedTensorComm_comp_completedTensorMap,
      AlgHom.comp_assoc, AlgHom.comp_assoc, ← Hadic.completedTensorMap_comp,
      ← Hadic.completedTensorMap_comp, negHomSymm_comp_classMap]
  have hfac : ∀ κ, Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrixOp k C (t κ) hC w) =
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
          (UhB.rMatrix.cartan k C (t κ) (t κ)) *
        Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
          (Hadic.completedTensorComm k (UhB k C (t κ)) (UhB k C (t κ))
            (Hadic.completedTensorMap k (UhB.negHomSymm k C (t κ)) (UhB.negHomSymm k C (t κ))
              (UhB.rMatrix.quasi k C (-(t κ)) w))) := fun κ => by
    rw [UhB.rMatrixOp_eq_mul_completedTensorComm_map_quasi, map_mul]
  rw [List.map_congr_left fun κ _ => hfac κ,
    Hadic.list_prod_map_mul_of_commute _ _ l hl fun κ _ κ' _ h =>
      Hadic.commute_completedTensorMap k _ _ _ _ (commute_classMap h) (commute_classMap h) _ _,
    list_prod_map_classMap_cartan k C t t l hl hall]
  refine congrArg (cartanPart k C t t * ·) ?_
  have hnat' : ∀ κ, Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (Hadic.completedTensorComm k (UhB k C (t κ)) (UhB k C (t κ))
          (Hadic.completedTensorMap k (UhB.negHomSymm k C (t κ)) (UhB.negHomSymm k C (t κ))
            (UhB.rMatrix.quasi k C (-(t κ)) w))) =
      ((Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)).comp
          (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)))
        (Hadic.completedTensorMap k (classMap k C (fun κ => -t κ) κ)
          (classMap k C (fun κ => -t κ) κ) (UhB.rMatrix.quasi k C (-(t κ)) w)) := fun κ =>
    AlgHom.congr_fun (hnat κ) (UhB.rMatrix.quasi k C (-(t κ)) w)
  rw [List.map_congr_left fun κ _ => hnat' κ]
  refine (Hadic.map_list_map_prod ((Hadic.completedTensorComm k (ofSeries k C t)
      (ofSeries k C t)).comp (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)))
    (fun κ => Hadic.completedTensorMap k (classMap k C (fun κ => -t κ) κ)
      (classMap k C (fun κ => -t κ) κ) (UhB.rMatrix.quasi k C (-(t κ)) w)) l).symm.trans ?_
  rw [AlgHom.comp_apply]
  exact congrArg (fun y => Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)
      (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t) y))
    (list_prod_map_classMap_quasi k C (fun κ => -t κ) w l hl hall)

/-- **One parameter.**  For a constant family of parameters, the product over a list of all
components of the Dynkin diagram without repetitions of the images under the class maps of the
element `D Θ⁻¹` of `UhB k C τ` along a word is that element: the R-matrix of `UhB k C τ` is the
product of its parts on the components. -/
theorem list_prod_map_classMap_rMatrixOp_const (τ : k⟦X⟧) (hC : C.IsFiniteType) (w : List I)
    (l : List C.Component) (hl : l.Nodup) (hall : ∀ κ, κ ∈ l) :
    (l.map fun κ => Hadic.completedTensorMap k (classMap k C (fun _ => τ) κ)
        (classMap k C (fun _ => τ) κ) (UhB.rMatrixOp k C τ hC w)).prod =
      UhB.rMatrixOp k C τ hC w := by
  refine (list_prod_map_classMap_rMatrixOp k C (fun _ => τ) hC w l hl hall).trans
    ((congrArg₂ (· * ·) (cartanPart_const k C τ τ) ?_).trans
      (UhB.rMatrixOp_eq_mul_completedTensorComm_map_quasi k C τ hC w).symm)
  rw [negHomSymm_const]
  rfl

end Product

end UhComp.ofSeries

end QuantumGroup
