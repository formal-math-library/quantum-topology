import Canon.Lemmas.WFoam.StrandMap.CableTree
import Canon.Lemmas.WFoam.StrandMap.Coproduct
import Canon.Lemmas.WFoam.Structure.PlaceTrees

/-!
# Cabling and the coproduct

The algebra of arrow diagrams is spanned by products of connected classes. Cabling carries
connected classes to connected classes, so it commutes with the coproduct, and deleting all
strands in one factor of a coproduct gives back the other factor.

## Main results

* `WFoamB.StrandWords.algHom_ext_connected`: the connected classes generate.
* `WFoamB.StrandWords.comul_cable`: cabling is a map of coalgebras.
* `WFoamB.StrandWords.map_cable_empty_comul`: the counit.
-/

open scoped TensorProduct

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {n m : ℕ} {K : Type*} [Field K]

/-- Algebra maps that agree on the connected classes are equal. -/
theorem algHom_ext_connected [CharZero K] {A : Type*} [Semiring A] [Algebra K A]
    {φ ψ : ArrowAlgebra K n →ₐ[K] A}
    (h : ∀ d, ∀ y ∈ connected K (∅ : Finset (Fin n)) 0 d, φ y = ψ y) : φ = ψ := by
  refine AlgHom.ext fun x => ?_
  induction x using ArrowAlgebra.induction_of with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul]
    refine congrArg (c • ·) ?_
    have hD : ArrowAlgebra.of K D ∈ products K (∅ : Finset (Fin n)) 0 D.degree D.degree :=
      degreePart_le_products K D.degree (Submodule.subset_span ⟨D, rfl, rfl⟩)
    refine (LinearMap.eqOn_span (f := φ.toLinearMap) (g := ψ.toLinearMap) ?_) hD
    rintro _ ⟨l, hl, -, rfl⟩
    change φ (factorProd l) = ψ (factorProd l)
    rw [factorProd, map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun f hf => by
      exact h _ _ (connected_le_connected (fun i hi => absurd hi (Finset.notMem_empty i)) _
        (hl.1 f hf)))

/-- The substitution of sums of letters keeps the degree. -/
theorem cablePoly_mem_gradedPart (f : Fin m → Fin n) {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ FreeAlgebra.gradedPart K (Fin n) d) :
    cablePoly K f p ∈ FreeAlgebra.gradedPart K (Fin m) d :=
  KV.lift_mem_of_mem_gradedPart (fun i => ⟨∑ j with f j = i, FreeAlgebra.ι K j,
    Submodule.sum_mem _ fun j _ => FreeAlgebra.ι_mem_gradedPart_one j⟩) hp

/-- The substitution of sums of letters keeps the Lie polynomials. -/
theorem cablePoly_mem_liePolynomials (f : Fin m → Fin n) {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ liePolynomials K n) : cablePoly K f p ∈ liePolynomials K m := by
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    rw [cablePoly_ι]
    exact sum_mem fun j _ => LieSubalgebra.subset_lieSpan (Set.mem_range_self j)
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul a p _ hp => rw [map_smul]; exact LieSubalgebra.smul_mem _ a hp
  | lie p q _ _ hp hq =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def]
    exact LieSubalgebra.lie_mem _ hp hq

/-- Cabling keeps the connected classes. -/
theorem cable_mem_connected (f : Fin m → Fin n) {d : ℕ} {y : ArrowAlgebra K n}
    (hy : y ∈ connected K (∅ : Finset (Fin n)) 0 d) :
    ArrowAlgebra.cable K f y ∈ connected K (∅ : Finset (Fin m)) 0 d := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_treeMap_add_wheelMap hy
  rw [map_add, map_sum, cable_wheelMap]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    (wheelMap_mem_connected (cablePoly_mem_gradedPart f hq))
  rw [cable_treeMap f i (hp i).1 (hp i).2]
  exact Submodule.sum_mem _ fun j _ => treeMap_mem_connected
    (cablePoly_mem_liePolynomials f (hp i).1) (cablePoly_mem_gradedPart f (hp i).2) j

/-- Cabling commutes with the coproduct. -/
theorem comul_cable [CharZero K] (f : Fin m → Fin n) (x : ArrowAlgebra K n) :
    comul K m (ArrowAlgebra.cable K f x) =
      Algebra.TensorProduct.map (ArrowAlgebra.cable K f) (ArrowAlgebra.cable K f)
        (comul K n x) := by
  refine AlgHom.congr_fun (algHom_ext_connected
    (φ := (comul K m).comp (ArrowAlgebra.cable K f))
    (ψ := (Algebra.TensorProduct.map (ArrowAlgebra.cable K f) (ArrowAlgebra.cable K f)).comp
      (comul K n)) fun d y hy => ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, comul_of_mem_connected (cable_mem_connected f hy),
    comul_of_mem_connected hy, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one]

/-- With no strands left the connected classes vanish. -/
theorem cable_empty_eq_zero (f : Fin 0 → Fin n) {d : ℕ} {y : ArrowAlgebra K n}
    (hy : y ∈ connected K (∅ : Finset (Fin n)) 0 d) : ArrowAlgebra.cable K f y = 0 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_treeMap_add_wheelMap hy
  rw [map_add, map_sum, cable_wheelMap, Finset.sum_eq_zero fun i _ => ?_, zero_add,
    map_eq_sum_repr _ (cablePoly_mem_gradedPart f hq)]
  · refine Finset.sum_eq_zero fun v _ => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [wheelMap_basis]
      simp [wheelClass, StrandDiagram.wheelTerms]
    · exact (v ⟨0, hd⟩).elim0
  · rw [cable_treeMap f i (hp i).1 (hp i).2, Finset.sum_eq_zero]
    exact fun j _ => j.elim0

/-- **The counit.** Deleting all strands in the second factor of the coproduct gives back the
element. -/
theorem map_cable_empty_comul [CharZero K] (f : Fin 0 → Fin n) (x : ArrowAlgebra K n) :
    Algebra.TensorProduct.map (AlgHom.id K (ArrowAlgebra K n)) (ArrowAlgebra.cable K f)
      (comul K n x) = x ⊗ₜ[K] 1 := by
  refine AlgHom.congr_fun (algHom_ext_connected
    (φ := (Algebra.TensorProduct.map (AlgHom.id K (ArrowAlgebra K n))
      (ArrowAlgebra.cable K f)).comp (comul K n))
    (ψ := Algebra.TensorProduct.includeLeft) fun d y hy => ?_) x
  rw [AlgHom.comp_apply, comul_of_mem_connected hy, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, cable_empty_eq_zero f hy, TensorProduct.tmul_zero,
    add_zero]
  rfl

/-- Deleting all strands in the first factor of the coproduct gives back the element. -/
theorem map_cable_empty_comul_left [CharZero K] (f : Fin 0 → Fin n) (x : ArrowAlgebra K n) :
    Algebra.TensorProduct.map (ArrowAlgebra.cable K f) (AlgHom.id K (ArrowAlgebra K n))
      (comul K n x) = 1 ⊗ₜ[K] x := by
  refine AlgHom.congr_fun (algHom_ext_connected
    (φ := (Algebra.TensorProduct.map (ArrowAlgebra.cable K f)
      (AlgHom.id K (ArrowAlgebra K n))).comp (comul K n))
    (ψ := Algebra.TensorProduct.includeRight) fun d y hy => ?_) x
  rw [AlgHom.comp_apply, comul_of_mem_connected hy, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, cable_empty_eq_zero f hy, TensorProduct.zero_tmul,
    zero_add]
  simp

end StrandWords

end WFoamB
