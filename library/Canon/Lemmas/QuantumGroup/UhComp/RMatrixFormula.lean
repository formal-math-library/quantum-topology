/-
The root part of the universal R-matrix of the h-adic quantum group with a parameter for each
component, as the product of the root parts of the components.
-/
import Canon.Lemmas.QuantumGroup.UhComp.ClassMap
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixExplicit
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixQuasi

/-!
# The root part of the universal R-matrix of `UhComp.ofSeries`

The product over the components `κ` of the Dynkin diagram of the images under the class maps of
the root parts `R̃_κ` of the algebras `UhB k C (t κ)` along a word is the root part
`QuantumGroup.UhComp.ofSeries.rootPart k C t w` of `UhComp.ofSeries k C t`, in which every letter is
taken at the parameter of its component.  Indeed the root vectors of the nodes outside `κ` die under
the class map of `κ`, and factors of different components commute.

## Main results

* `QuantumGroup.UhComp.ofSeries.completedTensorMap_classMap_quasiFactor`: the image of a factor of
  the root part of one component.
* `QuantumGroup.UhComp.ofSeries.list_prod_map_classMap_quasi`: the product of the images of the root
  parts of all components is the root part `R̃` of `UhComp.ofSeries k C t`.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

open PowerSeries

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The class map of a component `κ` carries the factor of the root part of the universal
R-matrix of `UhB k C (t κ)` at a position `r` of a word to the same expression in the root
vectors of `UhComp.ofSeries k C t` when the letter at `r` is a node of `κ`, and to `1` otherwise. -/
theorem completedTensorMap_classMap_quasiFactor [DecidableEq C.Component] (κ : C.Component)
    (w : List I) (r : Fin w.length) :
    Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (Hadic.qExp k (((UhB.q k (-(t κ)) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (-(t κ)) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (-(t κ)) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (UhB.posRootVectorInv k C (t κ) w r)
              (UhB.negRootVectorInv k C (t κ) w r))) =
      if C.component (w.get r) = κ then
        Hadic.qExp k (((UhB.q k (-(t κ)) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (-(t κ)) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (-(t κ)) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k
              (rootVectorE (UhB.q k (-(t κ))) C (E k C t) (F k C t)
                (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))
                (fun i => (K k C t i : ofSeries k C t)) w r)
              (rootVectorF (UhB.q k (-(t κ))) C (E k C t) (F k C t)
                (fun i => (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t))
                (fun i => (K k C t i : ofSeries k C t)) w r))
      else 1 :=
  UhB.completedTensorMap_quasiFactor_of_kill (P := fun j => C.component j = κ)
    (fun _ _ hi hj => CartanDatum.cartan_eq_zero_of_component_ne fun h => hj (h ▸ hi))
    (classMap k C t κ) (fun j => classMap_E κ j) (fun j => classMap_F κ j)
    (fun j => classMap_K_inv κ j) (fun j => classMap_K κ j) w r

/-- **The root part of the universal R-matrix of `UhComp.ofSeries`.**  The product, over a list of
all components of the Dynkin diagram without repetitions, of the images under the class maps of the
root parts of the universal R-matrices of the algebras `UhB k C (t κ)` along a word `w` is the root
part `rootPart k C t w` of `UhComp.ofSeries k C t`: the ordered product over the positions `r` of
`w` of the `q`-exponentials `exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)`, where `p_r = p ^ d_i` for
the letter `i` at `r` and `p = e^{-t_κ h}` at the parameter of the component `κ` of `i`, and `E_r`,
`F_r` are the root vectors of `w` at `r` formed in `UhComp.ofSeries k C t` with the braid operators
at `p` and with `K_j⁻¹` in the place of `K_j`. -/
theorem list_prod_map_classMap_quasi (w : List I) (l : List C.Component) (hl : l.Nodup)
    (hall : ∀ κ, κ ∈ l) :
    (l.map fun κ => Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.rMatrix.quasi k C (t κ) w)).prod = rootPart k C t w := by
  classical
  -- the image under the class map of `κ` of the factor at `r` of the root part of `κ`
  have hfac := completedTensorMap_classMap_quasiFactor k C t
  have hy : ∀ (κ : C.Component) (r : Fin w.length), C.component (w.get r) ≠ κ →
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (Hadic.qExp k (((UhB.q k (-(t κ)) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (-(t κ)) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (-(t κ)) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (UhB.posRootVectorInv k C (t κ) w r)
              (UhB.negRootVectorInv k C (t κ) w r))) = 1 := fun κ r h => by
    rw [hfac, if_neg h]
  have key := List.prod_map_prod_of_commute
    (fun (κ : C.Component) (r : Fin w.length) =>
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (Hadic.qExp k (((UhB.q k (-(t κ)) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
          ((((UhB.q k (-(t κ)) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((UhB.q k (-(t κ)) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
            Hadic.tmul k (UhB.posRootVectorInv k C (t κ) w r)
              (UhB.negRootVectorInv k C (t κ) w r))))
    (fun r => C.component (w.get r)) hy
    (fun κ κ' h r r' => Hadic.commute_completedTensorMap k _ _ _ _ (commute_classMap h)
      (commute_classMap h) _ _)
    l hl (List.finRange w.length) fun r _ => hall _
  have hq : ∀ κ, Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
      (UhB.rMatrix.quasi k C (t κ) w) =
      ((List.finRange w.length).map fun r =>
        Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
          (Hadic.qExp k (((UhB.q k (-(t κ)) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
            ((((UhB.q k (-(t κ)) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
                (((UhB.q k (-(t κ)) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
              Hadic.tmul k (UhB.posRootVectorInv k C (t κ) w r)
                (UhB.negRootVectorInv k C (t κ) w r)))).prod := fun κ => by
    rw [UhB.rMatrix.quasi, map_list_prod, List.ofFn_eq_map, List.map_map]
    rfl
  rw [List.map_congr_left fun κ _ => hq κ, key, rootPart, List.ofFn_eq_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  rw [hfac, if_pos rfl]
  rfl

end UhComp.ofSeries

end QuantumGroup
