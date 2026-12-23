/-
The coefficient of the empty diagram on the skein algebra of the torus without marked points.
-/
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Canon.Lemmas.MarkedSurface.Band.Torus
import Canon.Lemmas.MarkedSurface.Parallel.Irreducible
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The coefficient of the empty diagram on the torus

On the torus without marked points the irreducible diagrams form a basis of the skein algebra.
The coefficient of the empty diagram in this basis is an additive map to the integers; tensored
with `ℚ` it tells `1` from `0` in `Sk ⊗ ℚ` and reads off parities.

* `MarkedSurface.isIrreducible_torusDoubleParallel`: the two parallel loops are irreducible.
* `MarkedSurface.SkeinAlgebra.exists_addMonoidHom_rat_torus`: the map.
-/

open Set
open scoped TensorProduct Manifold ContDiff

namespace MarkedSurface

/-- The two parallel loops `|y| = max (min |x| 2) 1` of the torus without marked points form an
irreducible diagram: each of them is ambient isotopic to the loop `Circle × {1}`, and they are
disjoint. -/
theorem isIrreducible_torusDoubleParallel :
    IsIrreducible (∅ : Set (Circle × Circle)) torusDoubleParallel := by
  have hG : Continuous clampAngle := continuous_clampAngle
  have h1 : IsIrreducible (∅ : Set (Circle × Circle)) (torusGraph clampAngle) := by
    have h := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hG
    rw [torusGraph_zero] at h
    exact h.isIrreducible isIrreducible_torus_loop
  have h2 : IsIrreducible (∅ : Set (Circle × Circle)) (torusGraph fun a => -clampAngle a) := by
    have h := ambientIsotopic_torusGraph (c := fun _ => 0) continuous_const hG.neg
    rw [torusGraph_zero] at h
    exact h.isIrreducible isIrreducible_torus_loop
  rw [torusDoubleParallel_eq, union_eq_iUnion]
  refine isIrreducible_iUnion (fun b => ?_) fun a b hab => ?_
  · cases b
    exacts [h2, h1]
  · have hd := disjoint_torusGraph_clampAngle
    cases a <;> cases b
    · exact absurd rfl hab
    · exact (hd.symm.inter_eq).subset
    · exact (hd.inter_eq).subset
    · exact absurd rfl hab

namespace SkeinAlgebra

/-- On the torus without marked points the square of the class of the loop `Circle × {1}` is the
class of the two parallel loops. -/
theorem mk_torus_loop_sq :
    mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 =
      mk (∅ : Set (Circle × Circle)) torusDoubleParallel := by
  have hG : Continuous clampAngle := continuous_clampAngle
  have hL := isCurveDiagram_torusGraph hG
  have hL' : IsCurveDiagram (∅ : Set (Circle × Circle)) (torusGraph fun a => -clampAngle a) :=
    isCurveDiagram_torusGraph hG.neg
  have hd := disjoint_torusGraph_clampAngle
  have h1 : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph clampAngle) := by
    rw [← torusGraph_zero]
    exact ambientIsotopic_torusGraph continuous_const hG
  have h2 : AmbientIsotopic (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      (torusGraph fun a => -clampAngle a) := by
    rw [← torusGraph_zero]
    exact ambientIsotopic_torusGraph continuous_const hG.neg
  have hP : IsCurveDiagram (∅ : Set (Circle × Circle))
      (torusGraph clampAngle ∪ torusGraph fun a => -clampAngle a) := by
    rw [← torusDoubleParallel_eq]
    exact isCurveDiagram_torusDoubleParallel
  rw [torusDoubleParallel_eq, mk_union_of_transverse hL hL' hP
    ⟨fun _ hp => (disjoint_left.1 hd hp.1 hp.2).elim,
      fun _ hp => (disjoint_left.1 hd hp.1 hp.2).elim⟩,
    ← mk_eq_of_ambientIsotopic isIrreducible_torus_loop.1 hL h1,
    ← mk_eq_of_ambientIsotopic isIrreducible_torus_loop.1 hL' h2, sq]

/-- On the torus without marked points there is an additive map from `Sk ⊗ ℚ` to `ℚ`, the
coefficient of the empty diagram in the basis of the irreducible diagrams, with these
properties: its value on a tensor `x ⊗ r` is an integer multiple of `r`; its value on `1` is
`1`; and its value on `z² ⊗ 1` is `0`, where `z` is the class of the loop `Circle × {1}`. -/
theorem exists_addMonoidHom_rat_torus :
    ∃ G : SkeinAlgebra (∅ : Set (Circle × Circle)) ⊗[ℤ] ℚ →+ ℚ,
      (∀ (x : SkeinAlgebra (∅ : Set (Circle × Circle))) (r : ℚ), ∃ n : ℤ,
        G (x ⊗ₜ[ℤ] r) = n * r) ∧ G 1 = 1 ∧
      G ((mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2) ⊗ₜ[ℤ] 1) = 0 := by
  have hSM : IsMarkedSurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) (∅ : Set (Circle × Circle)) :=
    ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin], finite_empty⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_stateModule hSM fun x _ => by simp
  have hE : IsIrreducible (∅ : Set (Circle × Circle)) ∅ :=
    ⟨isCurveDiagram_empty _, fun p hp => hp.elim,
      fun K' ⟨_, _, hBC, hK, _⟩ => not_nonempty_empty
        ((nonempty_of_isDisk hBC).mono (hK ▸ subset_union_right)),
      fun K' p ⟨_, _, hBC, hK, _⟩ => not_nonempty_empty
        ((nonempty_of_isDisk hBC).mono (hK ▸ subset_union_right)),
      fun ⟨_, _, _, _, hBC, _, hK, _⟩ => not_nonempty_empty
        ((nonempty_of_isDisk hBC).mono (hK ▸ subset_union_right))⟩
  have hP := isIrreducible_torusDoubleParallel
  set c := (Finsupp.lapply (IrrClass.mk (∅ : Set (Circle × Circle)) hE)).comp Φ with hc
  have hc1 : c 1 = 1 := by
    rw [← mk_empty (∅ : Set (Circle × Circle)), hc, LinearMap.comp_apply, hΦ ∅ hE]
    simp [StateModule.of]
  have hc2 : c (mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2) = 0 := by
    rw [mk_torus_loop_sq, hc, LinearMap.comp_apply, hΦ _ hP]
    have hne : IrrClass.mk (∅ : Set (Circle × Circle)) hP ≠ IrrClass.mk _ hE := fun h => by
      obtain ⟨g, -, -, -, h1⟩ := (IrrClass.mk_eq_mk_iff hP hE).1 h
      have hmem : ((1 : Circle), Circle.exp 1) ∈ torusDoubleParallel := by
        change |((Circle.exp 1 : Circle) : ℂ).arg| = clampAngle 1
        rw [Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
        simp [clampAngle, cutAngle]
      have : g 1 ((1 : Circle), Circle.exp 1) ∈ (∅ : Set (Circle × Circle)) :=
        h1 ▸ mem_image_of_mem _ hmem
      exact this
    simp [StateModule.of, hne]
  refine ⟨(TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp c)).toAddMonoidHom,
    fun x r => ⟨c x, ?_⟩, ?_, ?_⟩
  · change TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp c) (x ⊗ₜ[ℤ] r) = c x * r
    rw [TensorProduct.lift.tmul]
    change c x • r = c x * r
    rw [zsmul_eq_mul]
  · change TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp c)
      ((1 : SkeinAlgebra (∅ : Set (Circle × Circle))) ⊗ₜ[ℤ] (1 : ℚ)) = 1
    rw [TensorProduct.lift.tmul]
    change c 1 • (1 : ℚ) = 1
    rw [hc1, one_smul]
  · change TensorProduct.lift ((LinearMap.lsmul ℤ ℚ).comp c)
      ((mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2) ⊗ₜ[ℤ] (1 : ℚ)) = 0
    rw [TensorProduct.lift.tmul]
    change c (mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2) • (1 : ℚ) = 0
    rw [hc2, zero_smul]

end SkeinAlgebra

end MarkedSurface
