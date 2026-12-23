import Canon.YangBaxter.SiteOperator

/-!
# Lemmas on operators acting on chosen tensor factors

Values of `YangBaxter.twoSite` on tensor products of maps, commutation of operators acting on
disjoint sets of tensor factors, and the braid relation for the operators `adjacentSite` of a
solution of the Yang–Baxter equation.
-/

open TensorProduct

namespace YangBaxter

variable {ι : Type*} [DecidableEq ι] {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V]
  [Module k V] [Module.Free k V] [Module.Finite k V]

/-- `twoSite` sends a tensor product of maps `A ⊗ B` to the product of `A` acting on the factor
`i` and `B` acting on the factor `j`. -/
theorem twoSite_map {i j : ι} (h : i ≠ j) (A B : Module.End k V) :
    twoSite k V h (TensorProduct.map A B) = oneSite k V i A * oneSite k V j B := by
  simp [twoSite]

/-- On a pure tensor, `twoSite k V h (A ⊗ B)` replaces the entries `v i`, `v j` by `A (v i)`,
`B (v j)`. -/
theorem twoSite_map_tprod {i j : ι} (h : i ≠ j) (A B : Module.End k V) (v : ι → V) :
    twoSite k V h (TensorProduct.map A B) (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (Function.update (Function.update v j (B (v j))) i (A (v i))) := by
  rw [twoSite_map, Module.End.mul_apply, oneSite_tprod, oneSite_tprod,
    Function.update_of_ne h]

/-- Operators acting on two disjoint pairs of tensor factors commute. -/
theorem twoSite_commute {i j l m : ι} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (X Y : Module.End k (V ⊗[k] V)) :
    Commute (twoSite k V hij X) (twoSite k V hlm Y) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    induction Y using end_tensor_induction with
    | hmap C D =>
      rw [twoSite_map, twoSite_map]
      exact ((oneSite_commute k V hil A C).mul_right (oneSite_commute k V him A D)).mul_left
        ((oneSite_commute k V hjl B C).mul_right (oneSite_commute k V hjm B D))
    | hadd Y Y' hY hY' =>
      rw [map_add]
      exact hY.add_right hY'
  | hadd X X' hX hX' =>
    rw [map_add]
    exact hX.add_left hX'

/-- An operator acting on a pair of tensor factors commutes with an operator acting on a third
factor. -/
theorem twoSite_oneSite_commute {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) (C : Module.End k V) :
    Commute (twoSite k V hij X) (oneSite k V l C) := by
  induction X using end_tensor_induction with
  | hmap A B =>
    rw [twoSite_map]
    exact (oneSite_commute k V hil A C).mul_left (oneSite_commute k V hjl B C)
  | hadd X X' hX hX' =>
    rw [map_add]
    exact hX.add_left hX'

/-- `threeSite hij hil hjl X`, for pairwise distinct indices `i`, `j`, `l`, acts by the
endomorphism `X` of `(V ⊗ V) ⊗ V` on the tensor factors `(i, j, l)` of `⨂[k] _ : ι, V`. -/
noncomputable def threeSite {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Module.End k ((V ⊗[k] V) ⊗[k] V) →ₐ[k] Module.End k (⨂[k] _ : ι, V) :=
  (Algebra.TensorProduct.lift (twoSite k V hij) (oneSite k V l)
    (twoSite_oneSite_commute hij hil hjl)).comp
    (endTensorEndAlgEquiv k (V ⊗[k] V) V).symm.toAlgHom

/-- `threeSite` sends `X ⊗ C` to the product of `X` acting on `(i, j)` and `C` acting on `l`. -/
theorem threeSite_map {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) (C : Module.End k V) :
    threeSite hij hil hjl (TensorProduct.map X C) = twoSite k V hij X * oneSite k V l C := by
  simp [threeSite]

/-- `X ⊗ id` acting on the factors `(i, j, l)` is `X` acting on `(i, j)`. -/
theorem threeSite_rTensor {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) :
    threeSite hij hil hjl (LinearMap.rTensor V X) = twoSite k V hij X := by
  rw [LinearMap.rTensor, threeSite_map]
  simp [← Module.End.one_eq_id]

/-- `id ⊗ X` acting on the factors `(i, j, l)` is `X` acting on `(j, l)`. -/
theorem threeSite_lTensorAssoc {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V)) :
    threeSite hij hil hjl (lTensorAssoc k V X) = twoSite k V hjl X := by
  induction X using end_tensor_induction with
  | hmap A B =>
    have h : lTensorAssoc k V (TensorProduct.map A B) =
        TensorProduct.map (TensorProduct.map LinearMap.id A) B := by
      ext x y z
      simp [lTensorAssoc]
    rw [h, threeSite_map, twoSite_map, twoSite_map, ← Module.End.one_eq_id, map_one, one_mul]
  | hadd X X' hX hX' =>
    have h : lTensorAssoc k V (X + X') = lTensorAssoc k V X + lTensorAssoc k V X' := by
      simp [lTensorAssoc, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
    rw [h, map_add, map_add, hX, hX']

/-- A solution of the Yang–Baxter equation on `V ⊗ V` satisfies the braid relation when it acts
on the pairs of tensor factors `(i, j)` and `(j, l)`. -/
theorem twoSite_braid {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (X : Module.End k (V ⊗[k] V))
    (hX : LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X =
      lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X) :
    twoSite k V hij X * twoSite k V hjl X * twoSite k V hij X =
      twoSite k V hjl X * twoSite k V hij X * twoSite k V hjl X := by
  have h := congrArg (threeSite hij hil hjl) hX
  simp only [← Module.End.mul_eq_comp, map_mul, threeSite_rTensor, threeSite_lTensorAssoc] at h
  simpa [mul_assoc] using h

/-- The operators `adjacentSite` at positions `i` and `j` with `i + 2 ≤ j` commute. -/
theorem adjacentSite_commute {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    (X Y : Module.End k (V ⊗[k] V)) :
    Commute (adjacentSite k V n i X) (adjacentSite k V n j Y) := by
  refine twoSite_commute _ _ ?_ ?_ ?_ ?_ X Y <;> simp [Fin.ext_iff] <;> omega

/-- A solution of the Yang–Baxter equation on `V ⊗ V` satisfies the braid relation when it acts
at neighbouring positions `i` and `j = i + 1` of a tensor power. -/
theorem adjacentSite_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1)
    (X : Module.End k (V ⊗[k] V))
    (hX : LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X =
      lTensorAssoc k V X ∘ₗ LinearMap.rTensor V X ∘ₗ lTensorAssoc k V X) :
    adjacentSite k V n i X * adjacentSite k V n j X * adjacentSite k V n i X =
      adjacentSite k V n j X * adjacentSite k V n i X * adjacentSite k V n j X := by
  have hj : adjacentSite k V n j X =
      twoSite k V (i := (⟨i.val + 1, by omega⟩ : Fin n)) (j := (⟨i.val + 2, by omega⟩ : Fin n))
        (by simp [Fin.ext_iff]) X := by
    unfold adjacentSite
    congr 2 <;> simp [h]
  rw [hj]
  exact twoSite_braid _ (by simp [Fin.ext_iff]) _ X hX

end YangBaxter
