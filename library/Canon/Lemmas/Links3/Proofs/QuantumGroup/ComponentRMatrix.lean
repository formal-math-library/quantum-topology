/-
The root vectors and the Cartan part of the h-adic quantum group with a parameter for each
component, through those of the algebras with one parameter.
-/
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixCartan
import Canon.Lemmas.QuantumGroup.UhComp.RMatrixQuasi
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector

/-!
# Root vectors and Cartan part with a parameter for each component

The `h`-adic quantum group `UhComp.ofSeries k C t` has a parameter `t κ` for each component `κ` of
the Dynkin diagram, and the algebra `UhB k C (t κ)` maps to it by the class map of `κ`.  The root
vectors of `UhComp.ofSeries k C t` are the images of the root vectors of these algebras, and its
Cartan part is the product of the images of their diagonal parts.  When all parameters are one
series the algebra is `UhB`, and the root vectors and the Cartan part are those of `UhB`.

## Main results

* `Published3.Links.ComponentRMatrix.rootPartE_eq`, `rootPartF_eq`: the root vectors.
* `Published3.Links.ComponentRMatrix.cartanPart_eq`: the Cartan part.
* `Published3.Links.ComponentRMatrix.rootPartE_const`, `rootPartF_const`, `cartanPart_const`: the
  case of one parameter.
-/

open PowerSeries QuantumGroup QuantumGroup.UhComp QuantumGroup.UhComp.ofSeries

namespace Published3.Links.ComponentRMatrix

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The root vector `E_r` for the inverse parameter is the image of the root vector of the algebra
at the opposite parameter under the isomorphism that fixes the generators. -/
theorem posRootVectorInv_eq (τ : k⟦X⟧) (w : List I) (r : Fin w.length) :
    UhB.posRootVectorInv k C τ w r = UhB.negHomSymm k C τ (UhB.posRootVector k C (-τ) w r) := by
  rw [UhB.posRootVector, map_rootVectorE]
  simp only [UhB.negHomSymm_E, UhB.negHomSymm_F, UhB.negHomSymm_K, UhB.negHomSymm_K_inv]
  rfl

/-- The root vector `F_r` for the inverse parameter is the image of the root vector of the algebra
at the opposite parameter under the isomorphism that fixes the generators. -/
theorem negRootVectorInv_eq (τ : k⟦X⟧) (w : List I) (r : Fin w.length) :
    UhB.negRootVectorInv k C τ w r = UhB.negHomSymm k C τ (UhB.negRootVector k C (-τ) w r) := by
  rw [UhB.negRootVector, map_rootVectorF]
  simp only [UhB.negHomSymm_E, UhB.negHomSymm_F, UhB.negHomSymm_K, UhB.negHomSymm_K_inv]
  rfl

/-- **The root vectors `E_r`**: at a position with letter in the component `κ` the root vector is
the image of that of `UhB k C (-(t κ))` under the isomorphism with `UhB k C (t κ)` that fixes the
generators, followed by the class map. -/
theorem rootPartE_eq (w : List I) (r : Fin w.length) :
    rootPartE k C t w r = classMap k C t (C.component (w.get r))
      (UhB.negHomSymm k C (t (C.component (w.get r)))
        (UhB.posRootVector k C (-(t (C.component (w.get r)))) w r)) := by
  classical
  rw [← posRootVectorInv_eq, UhB.posRootVectorInv,
    map_rootVectorE_of_kill (P := fun j => C.component j = C.component (w.get r))
      (fun _ _ hi hj => CartanDatum.cartan_eq_zero_of_component_ne fun h => hj (h ▸ hi))
      (classMap k C t (C.component (w.get r))) _ (fun j => classMap_E _ j) (fun j => classMap_F _ j)
      (fun j => classMap_K_inv _ j) (fun j => classMap_K _ j) w r, if_pos rfl]
  rfl

/-- **The root vectors `F_r`**: at a position with letter in the component `κ` the root vector is
the image of that of `UhB k C (-(t κ))` under the isomorphism with `UhB k C (t κ)` that fixes the
generators, followed by the class map. -/
theorem rootPartF_eq (w : List I) (r : Fin w.length) :
    rootPartF k C t w r = classMap k C t (C.component (w.get r))
      (UhB.negHomSymm k C (t (C.component (w.get r)))
        (UhB.negRootVector k C (-(t (C.component (w.get r)))) w r)) := by
  classical
  rw [← negRootVectorInv_eq, UhB.negRootVectorInv,
    map_rootVectorF_of_kill (P := fun j => C.component j = C.component (w.get r))
      (fun _ _ hi hj => CartanDatum.cartan_eq_zero_of_component_ne fun h => hj (h ▸ hi))
      (classMap k C t (C.component (w.get r))) _ (fun j => classMap_E _ j) (fun j => classMap_F _ j)
      (fun j => classMap_K_inv _ j) (fun j => classMap_K _ j) w r, if_pos rfl]
  rfl

/-- With one parameter for all components the root vectors `E_r` are those of `UhB` for the
inverse parameter. -/
theorem rootPartE_const (τ : k⟦X⟧) (w : List I) (r : Fin w.length) :
    rootPartE k C (fun _ => τ) w r = UhB.posRootVectorInv k C τ w r :=
  rfl

/-- With one parameter for all components the root vectors `F_r` are those of `UhB` for the
inverse parameter. -/
theorem rootPartF_const (τ : k⟦X⟧) (w : List I) (r : Fin w.length) :
    rootPartF k C (fun _ => τ) w r = UhB.negRootVectorInv k C τ w r :=
  rfl

variable [Fintype I]

/-- **The Cartan part** is the product over the components `κ` of the images of the diagonal parts
of the algebras `UhB k C (t κ)`. -/
theorem cartanPart_eq (hC : C.IsFiniteType) {l : List C.Component} (hl : l.Nodup)
    (hall : ∀ κ, κ ∈ l) :
    cartanPart k C t t = (l.map fun κ =>
      Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
        (UhB.diagonalPart k C (t κ) hC)).prod :=
  (list_prod_map_classMap_cartan k C t t l hl hall).symm

/-- With one parameter for all components the Cartan part is the diagonal part of `UhB`. -/
theorem cartanPart_const (hC : C.IsFiniteType) (τ : k⟦X⟧) :
    cartanPart k C (fun _ => τ) (fun _ => τ) = (UhB.diagonalPart k C τ hC).val :=
  UhComp.ofSeries.cartanPart_const k C τ τ

end Published3.Links.ComponentRMatrix
