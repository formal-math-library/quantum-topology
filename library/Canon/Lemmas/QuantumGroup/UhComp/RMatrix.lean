/-
The universal R-matrix of the h-adic quantum group with a parameter for each component: product
over the components, universality.
-/
import Canon.QuantumGroup.UhCompRMatrix
import Canon.Lemmas.QuantumGroup.UhComp.OneComponent
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixOpFormula

/-!
# The universal R-matrix of `UhComp.ofSeries`

The element `QuantumGroup.UhComp.rMatrixOp.ofSeries k C t hC w` of the completed tensor square of
`UhComp.ofSeries k C t` is the product over the components `κ` of the Dynkin diagram of the images
under the class maps of the R-matrices `D Θ⁻¹` of the algebras `UhB k C (t κ)`.

## Main results

* `QuantumGroup.UhComp.ofSeries.rMatrixOp_eq_list_prod`: the product along a list of the components.
* `QuantumGroup.UhComp.ofSeries.rMatrixOp_eq_cartanPart_mul`: the product formula.
* `QuantumGroup.UhComp.ofSeries.rMatrixOp_const`: for a constant family it is `UhB.rMatrixOp`.
* `QuantumGroup.UhComp.ofSeries.isUniversalRMatrix_rMatrixOp`: it is a universal R-matrix when the
  R-matrices of the components are.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

open PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- **The product over the components.**  The universal R-matrix of `UhComp.ofSeries k C t` along a
word `w` is the product, along any list of all components `κ` of the Dynkin diagram without
repetitions, of the images under the class maps of the R-matrices `D Θ⁻¹` of the algebras
`UhB k C (t κ)` along `w`. -/
theorem rMatrixOp_eq_list_prod (hC : C.IsFiniteType) (w : List I) (l : List C.Component)
    (hl : l.Nodup) (hall : ∀ κ, κ ∈ l) :
    rMatrixOp.ofSeries k C t hC w =
      (l.map fun κ => Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrixOp k C (t κ) hC w)).prod :=
  @Finset.noncommProd_univ_eq_list_prod _ _ (Fintype.ofFinite _) _ _ _ l hl hall

/-- **The universal R-matrix of `UhComp.ofSeries`.**  If, for every component `κ` of the Dynkin
diagram, the element `UhB.rMatrixOp k C (t κ) hC w` is a universal R-matrix of `UhB k C (t κ)`, then
`rMatrixOp.ofSeries k C t hC w` is a universal R-matrix of `UhComp.ofSeries k C t`. -/
theorem isUniversalRMatrix_rMatrixOp (hC : C.IsFiniteType) (w : List I)
    (h : ∀ κ, Hadic.IsUniversalRMatrix k (UhB.comul k C (t κ)) (UhB.rMatrixOp k C (t κ) hC w)) :
    Hadic.IsUniversalRMatrix k (comul k C t) (rMatrixOp.ofSeries k C t hC w) := by
  classical
  have : Fintype C.Component := Fintype.ofFinite _
  rw [rMatrixOp_eq_list_prod k C t hC w Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)]
  exact Hadic.IsUniversalRMatrix.list_prod k (comul k C t) (fun κ => UhB.comul k C (t κ))
    (classMap k C t) (comul_classMap k C t) (fun _ _ h x y => commute_classMap h x y) _ h _
    (Finset.nodup_toList _) fun f g hfg => hom_ext_classMap fun κ =>
      AlgHom.ext fun x => hfg κ (Finset.mem_toList.2 (Finset.mem_univ κ)) x

/-- **The product formula.**  The universal R-matrix of `UhComp.ofSeries k C t` along a word `w` is
`D · τ(ν(R̃))`: the Cartan part `D = cartanPart k C t t =
exp (h • ∑_{i,j} t_i d_i c_ij d_j • H_i ⊗̂ H_j)`, every node at the parameter of its component,
times the flip of the image, under the map from `UhComp.ofSeries k C (-t)` that fixes the
generators, of the root part `R̃ = rootPart k C (-t) w` of the algebra at the opposite parameters.
-/
theorem rMatrixOp_eq_cartanPart_mul (hC : C.IsFiniteType) (w : List I) :
    rMatrixOp.ofSeries k C t hC w =
      cartanPart k C t t *
        Hadic.completedTensorComm k (ofSeries k C t) (ofSeries k C t)
          (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t)
            (rootPart k C (fun κ => -t κ) w)) := by
  classical
  have : Fintype C.Component := Fintype.ofFinite _
  rw [rMatrixOp_eq_list_prod k C t hC w Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)]
  exact list_prod_map_classMap_rMatrixOp k C t hC w _ (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)

/-- **One parameter.**  For a constant family of parameters the universal R-matrix of
`UhComp.ofSeries k C t` is the R-matrix `D Θ⁻¹` of `UhB`. -/
theorem rMatrixOp_const (τ : k⟦X⟧) (hC : C.IsFiniteType) (w : List I) :
    rMatrixOp.ofSeries k C (fun _ => τ) hC w = UhB.rMatrixOp k C τ hC w := by
  classical
  have : Fintype C.Component := Fintype.ofFinite _
  rw [rMatrixOp_eq_list_prod k C (fun _ => τ) hC w Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)]
  exact list_prod_map_classMap_rMatrixOp_const k C τ hC w _ (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)

end UhComp.ofSeries

end QuantumGroup
