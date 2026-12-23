import Canon.Lemmas.CombinatorialMap.MoveMaps
import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.StringNet.StateSpace

/-!
# State spaces for graded vector spaces: flat labellings

For the category `TensorCat.VecG k ω` of graded vector spaces of a finite group `G`, twisted by
a 3-cocycle, the state space of a cell decomposition is counted by the flat labellings: the
labellings of the edges by elements of `G` whose product along every face is trivial.

## Main results

* `StringNet.finrank_stateSpace_vecG`: the dimension of the state space of a cell
  decomposition is the number of flat labellings.
* `StringNet.finrank_stateSpace_bigonSphere_vecG`: for the sphere with two vertices joined by
  two edges the flat labellings are the pairs `(g, g⁻¹)`, so the dimension is the order of `G`.
-/

namespace StringNet

universe u v t

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CombinatorialMapB
open scoped TensorProduct DirectSum

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For graded vector spaces of a finite group `G`, the dimension of the state space of a cell
decomposition is the number of flat labellings: the labellings of the edges by elements of `G`
whose product along every face, read counterclockwise from the first side and inverted on the
sides that are not positive, is trivial. -/
theorem finrank_stateSpace_vecG {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : F → D) :
    Module.finrank k (labelSumSpace k (VecG k ω) M o base) =
      Nat.card {c : E → G // ∀ f, ((walk M (base f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1} := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have := Fintype.ofFinite (E → SimpleClass (VecG k ω))
  have := fun X Y : VecG k ω => finite_hom X Y
  refine (Module.finrank_directSum_piTensorProduct (K := k)
    fun (l : E → SimpleClass (VecG k ω)) (f : F) =>
      (𝟙_ (VecG k ω) ⟶ boundaryWord M o base (fun e => (l e).out) f)).trans ?_
  simp_rw [finrank_unit_hom_boundaryWord, Finset.prod_ite_zero, Finset.prod_const_one]
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.arrowCongr (Equiv.refl E) (simpleClassEquiv k ω).symm) fun l =>
      ⟨fun h f => h f (Finset.mem_univ f), fun h f _ => h f⟩)

/-- For graded vector spaces of a finite group `G`, the state space of the sphere with two
vertices joined by two edges has dimension the order of `G`: with the first edge leaving the
vertex `0` and the second edge arriving there, and the darts `0` and `1` as first sides of the
two faces, the flat labellings are the pairs `(g, g⁻¹)`. -/
theorem finrank_stateSpace_bigonSphere_vecG (o : Orientation bigonSphere) (ho0 : o.1 0 = true)
    (ho3 : o.1 3 = true) :
    Module.finrank k (labelSumSpace k (VecG k ω) bigonSphere o ![0, 1]) = Nat.card G := by
  have ho1 : o.1 1 = false := by
    have h := o.2 3
    rw [ho3] at h
    exact h
  have ho2 : o.1 2 = false := by
    have h := o.2 0
    rw [ho0] at h
    exact h
  have hw0 : walk bigonSphere 0 = [0, 3] := by
    rw [walk_eq_iterate (n := 2) bigonSphere (by norm_num) (by decide) (by decide)]
    decide
  have hw1 : walk bigonSphere 1 = [1, 2] := by
    rw [walk_eq_iterate (n := 2) bigonSphere (by norm_num) (by decide) (by decide)]
    decide
  have he0 : bigonSphere.edge 0 = 0 := by decide
  have he1 : bigonSphere.edge 1 = 1 := by decide
  have he2 : bigonSphere.edge 2 = 0 := by decide
  have he3 : bigonSphere.edge 3 = 1 := by decide
  have h : ∀ c : Fin 2 → G, (∀ f : Fin 2,
      ((walk bigonSphere ((![0, 1] : Fin 2 → Fin 4) f)).map fun d =>
        if o.1 d = true then c (bigonSphere.edge d)
        else (c (bigonSphere.edge d))⁻¹).prod = 1) ↔ c 1 = (c 0)⁻¹ := by
    intro c
    have h0 : ((walk bigonSphere ((![0, 1] : Fin 2 → Fin 4) 0)).map fun d =>
        if o.1 d = true then c (bigonSphere.edge d)
        else (c (bigonSphere.edge d))⁻¹).prod = c 0 * c 1 := by
      rw [Matrix.cons_val_zero, hw0, List.map_cons, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one, if_pos ho0, if_pos ho3, he0, he3]
    have h1 : ((walk bigonSphere ((![0, 1] : Fin 2 → Fin 4) 1)).map fun d =>
        if o.1 d = true then c (bigonSphere.edge d)
        else (c (bigonSphere.edge d))⁻¹).prod = (c 1)⁻¹ * (c 0)⁻¹ := by
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hw1, List.map_cons, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        if_neg (by rw [ho1]; exact Bool.false_ne_true),
        if_neg (by rw [ho2]; exact Bool.false_ne_true), he1, he2]
    rw [Fin.forall_fin_two, h0, h1]
    constructor
    · exact fun h => eq_inv_of_mul_eq_one_right h.1
    · intro h
      rw [h, inv_inv, mul_inv_cancel]
      exact ⟨rfl, rfl⟩
  rw [finrank_stateSpace_vecG]
  simp only [h]
  exact Nat.card_congr ⟨fun c => c.1 0, fun g => ⟨![g, g⁻¹], rfl⟩,
    fun c => Subtype.ext (funext fun i => by
      fin_cases i
      · rfl
      · exact c.2.symm), fun g => rfl⟩

end StringNet
