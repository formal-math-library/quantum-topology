/-
The root part and the Cartan part of the universal R-matrix of the h-adic quantum group with a
parameter for each component.
-/
import Canon.QuantumGroup.UhComp
import Canon.QuantumGroup.RootVector
import Canon.QuantumGroup.UhRMatrix

/-!
# The root part and the Cartan part of the universal R-matrix of `UhComp.ofSeries`

For the `h`-adic quantum group `UhComp.ofSeries k C t` with a parameter `t κ` for each component `κ`
of the Dynkin diagram, write `t_i` for the parameter of the component of the node `i`.  This file
defines the two elements in which the universal R-matrix `QuantumGroup.UhComp.rMatrixOp.ofSeries`
along a word `w` is computed: the root part and the Cartan part of `QuantumGroup.UhB`, with every
node taken at the parameter of its component.

## Main definitions

* `QuantumGroup.UhComp.ofSeries.rootPartE k C t w r`,
  `QuantumGroup.UhComp.ofSeries.rootPartF k C t w r`: the root vectors `E_r`, `F_r` at a position
  `r` of `w`.
* `QuantumGroup.UhComp.ofSeries.rootPart k C t w`: the root part
  `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)`, with `p_r = e^{-d_i t_i h}` for the letter
  `i` at `r`.
* `QuantumGroup.UhComp.ofSeries.cartanPart k C t s`: the element
  `exp (h • ∑_{i,j} s_i d_i c_ij d_j • H_i ⊗̂ H_j)`, for a family `s` indexed by the components;
  the diagonal part `D` of the universal R-matrix is its value at `s = t`.

## Main results

* `QuantumGroup.UhComp.ofSeries.cartanPart_const`: for constant families it is the Cartan part of
  `QuantumGroup.UhB`.
-/

namespace QuantumGroup

open PowerSeries

namespace UhComp.ofSeries

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The root vector `E_r` of `UhComp.ofSeries k C t` at a position `r` of a word `w`: the value at
the generators `E_j`, `F_j`, `K_j⁻¹`, `K_j` of the symbol of `E` at the letter of `r` after the
braid substitutions of the letters before `r`, taken at the parameter `e^{-t_κ h}` of the component
`κ` of the letter at `r`.  Letters of the other components do not act. -/
noncomputable def rootPartE (w : List I) (r : Fin w.length) : ofSeries k C t :=
  rootVectorE (UhB.q k (-(t (C.component (w.get r))))) C (E k C t) (F k C t)
    (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))
    (fun i => (K k C t i : ofSeries k C t)) w r

/-- The root vector `F_r` of `UhComp.ofSeries k C t` at a position `r` of a word `w`: the value at
the generators `E_j`, `F_j`, `K_j⁻¹`, `K_j` of the symbol of `F` at the letter of `r` after the
braid substitutions of the letters before `r`, taken at the parameter `e^{-t_κ h}` of the component
`κ` of the letter at `r`.  Letters of the other components do not act. -/
noncomputable def rootPartF (w : List I) (r : Fin w.length) : ofSeries k C t :=
  rootVectorF (UhB.q k (-(t (C.component (w.get r))))) C (E k C t) (F k C t)
    (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))
    (fun i => (K k C t i : ofSeries k C t)) w r

/-- The root part `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` of `UhComp.ofSeries k C t`
along a word `w`: the product over the positions `r` of `w`, from the first to the last, of the
`q`-exponentials at the base `p_r⁻²`, where `p_r = e^{-d_i t_i h}` for the letter `i` at `r` and
`E_r`, `F_r` are the root vectors `rootPartE k C t w r`, `rootPartF k C t w r`. -/
noncomputable def rootPart (w : List I) :
    Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  (List.ofFn fun r : Fin w.length =>
    Hadic.qExp k
      (((UhB.q k (-(t (C.component (w.get r)))) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
      ((((UhB.q k (-(t (C.component (w.get r)))) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((UhB.q k (-(t (C.component (w.get r)))) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        Hadic.tmul k (rootPartE k C t w r) (rootPartF k C t w r))).prod

/-- The element `exp (h • ∑_{i,j} s_i d_i c_ij d_j • H_i ⊗̂ H_j)` of the completed tensor square
of `UhComp.ofSeries k C t`, for a family `s` of power series indexed by the components, `s_i` being
the member of the component of `i` and `(c_ij)` the inverse of the matrix `(d_i a_ij)`.  The
diagonal part `D` of the universal R-matrix is its value at `s = t`. -/
noncomputable def cartanPart [Fintype I] (s : C.Component → k⟦X⟧) :
    Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  Hadic.exp k ((X : k⟦X⟧) • ∑ i, ∑ j,
    (s (C.component i) *
        PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j))) •
      Hadic.tmul k (H k C t i) (H k C t j))

variable (τ : k⟦X⟧)

/-- For constant families `t` and `s` the element `cartanPart` is the Cartan part of `UhB`. -/
theorem cartanPart_const [Fintype I] (s : k⟦X⟧) :
    cartanPart k C (fun _ => τ) (fun _ => s) = UhB.rMatrix.cartan k C τ s := by
  rw [cartanPart, UhB.rMatrix.cartan, mul_smul]
  refine congrArg (fun y => Hadic.exp k ((X : k⟦X⟧) • y)) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  rfl

end UhComp.ofSeries

end QuantumGroup
