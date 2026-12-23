import Canon.Lemmas.YangBaxter.SiteOperator

/-!
# Two-site operators on pure tensors

For a family `v : ι → V` and two distinct indices `i ≠ j`, `insertTwo k V h v` is the linear map
`V ⊗ V → ⨂[k] _ : ι, V` that replaces the entries `i` and `j` of the pure tensor of `v`. An
operator `X` of `V ⊗ V` acting on the factors `i`, `j` sends the pure tensor of `v` to the image
of `X (v i ⊗ v j)` under this map.
-/

open TensorProduct

namespace YangBaxter

variable {ι : Type*} [DecidableEq ι] (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V]
  [Module k V]

/-- The linear map `V ⊗ V → ⨂[k] _ : ι, V` that sends `x ⊗ y` to the pure tensor of the family
`v` with the entry `i` replaced by `x` and the entry `j ≠ i` replaced by `y`. -/
noncomputable def insertTwo {i j : ι} (h : i ≠ j) (v : ι → V) :
    V ⊗[k] V →ₗ[k] ⨂[k] _ : ι, V :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun x y => PiTensorProduct.tprod k (Function.update (Function.update v i x) j y))
      (fun x x' y => by
        rw [Function.update_comm h, Function.update_comm h, Function.update_comm h]
        exact MultilinearMap.map_update_add (PiTensorProduct.tprod k (s := fun _ : ι => V))
          (Function.update v j y) i x x')
      (fun c x y => by
        rw [Function.update_comm h, Function.update_comm h]
        exact MultilinearMap.map_update_smul (PiTensorProduct.tprod k (s := fun _ : ι => V))
          (Function.update v j y) i c x)
      (fun x y y' => MultilinearMap.map_update_add (PiTensorProduct.tprod k (s := fun _ : ι => V))
        (Function.update v i x) j y y')
      (fun c x y => MultilinearMap.map_update_smul (PiTensorProduct.tprod k (s := fun _ : ι => V))
        (Function.update v i x) j c y))

variable {k V}

/-- The value of `insertTwo` on a pure tensor. -/
@[simp]
theorem insertTwo_tmul {i j : ι} (h : i ≠ j) (v : ι → V) (x y : V) :
    insertTwo k V h v (x ⊗ₜ[k] y) =
      PiTensorProduct.tprod k (Function.update (Function.update v i x) j y) := by
  simp [insertTwo]

/-- `insertTwo` is the only linear map with its values on pure tensors. -/
theorem eq_insertTwo {i j : ι} (h : i ≠ j) (v : ι → V) (f : V ⊗[k] V →ₗ[k] ⨂[k] _ : ι, V)
    (hf : ∀ x y, f (x ⊗ₜ[k] y) =
      PiTensorProduct.tprod k (Function.update (Function.update v i x) j y)) :
    f = insertTwo k V h v :=
  TensorProduct.ext' fun x y => by rw [hf, insertTwo_tmul]

variable [Module.Free k V] [Module.Finite k V]

/-- An operator `X` of `V ⊗ V` acting on the factors `i ≠ j` sends the pure tensor of `v` to the
image of `X (v i ⊗ v j)` under `insertTwo`. -/
theorem twoSite_tprod {i j : ι} (h : i ≠ j) (X : Module.End k (V ⊗[k] V)) (v : ι → V) :
    twoSite k V h X (PiTensorProduct.tprod k v) = insertTwo k V h v (X (v i ⊗ₜ[k] v j)) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [twoSite_map_tprod, TensorProduct.map_tmul, insertTwo_tmul, Function.update_comm h]
  | hadd X Y hX hY => rw [map_add, LinearMap.add_apply, hX, hY, LinearMap.add_apply, map_add]

/-- An operator `X` of `V ⊗ V` acting on the neighbouring factors `i`, `i + 1` of a tensor power
sends the pure tensor of `v` to the image of `X (v i ⊗ v (i + 1))` under `insertTwo`. -/
theorem adjacentSite_tprod (n : ℕ) (i : Fin (n - 1)) (X : Module.End k (V ⊗[k] V))
    (v : Fin n → V) :
    adjacentSite k V n i X (PiTensorProduct.tprod k v) =
      insertTwo k V (i := (⟨i.val, by omega⟩ : Fin n)) (j := (⟨i.val + 1, by omega⟩ : Fin n))
        (by simp [Fin.ext_iff]) v (X (v ⟨i.val, by omega⟩ ⊗ₜ[k] v ⟨i.val + 1, by omega⟩)) :=
  twoSite_tprod _ X v

end YangBaxter
