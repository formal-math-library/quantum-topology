import Canon.Lemmas.WFoam.SkeletonDegreeZero
import Canon.Lemmas.WFoam.SkeletonClassSum

/-!
# The foam skeleta are told apart in degree zero

The linear form that counts, in a combination of diagrams, the valid diagrams without arrows on
a given foam skeleton vanishes on the relations of the arrow diagrams
(`WFoamB.ArrowSpace.exists_classSum_of_ideal`), so it is a linear form on the space of arrow
diagrams (`WFoamB.ArrowSpace.exists_skeletonAugmentation`).  As the arrow diagrams of degree
zero on a skeleton are combinations of valid diagrams without arrows on that skeleton
(`WFoamB.ArrowSpace.exists_mk_eq_of_mem_part_zero`), the class of a valid diagram without
arrows on a skeleton `s` does not lie in the space of arrow diagrams of degree zero on another
skeleton (`WFoamB.ArrowSpace.of_not_mem_part_zero_of_ne`).
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

/-- **The skeleton augmentation.**  For every foam skeleton `s` there is a linear form on the
space of arrow diagrams that takes the value `1` on the class of every valid diagram without
arrows on `s` and the value `0` on the class of every other diagram. -/
theorem exists_skeletonAugmentation (K : Type*) [Field K] (o : Bool) (s : (foamSig o).Kind) :
    ∃ φ : Raw K o →ₗ[K] K, ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → IsOnSkeleton o s d → φ (of K o d) = 1) ∧
      ((¬d.Valid ∨ (∃ m ∈ d.marks, m ≠ Mark.wen) ∨ ¬IsOnSkeleton o s d) →
        φ (of K o d) = 0) := by
  obtain ⟨χ, h0, h⟩ := exists_classSum_of_ideal K o s
  exact ⟨(ideal K o).liftQ χ fun x hx => LinearMap.mem_ker.2 (h0 x hx), h⟩

/-- **The foam skeleta are told apart in degree zero**: the class of a valid diagram without
arrows on a foam skeleton `s` does not lie in the space of arrow diagrams of degree zero on
another skeleton. -/
theorem of_not_mem_part_zero_of_ne (K : Type*) [Field K] (o : Bool) (s s' : (foamSig o).Kind)
    (hne : s ≠ s') (d : Diagram Unit) (hd : d.Valid) (hb : ∀ m ∈ d.marks, m = Mark.wen)
    (hs : IsOnSkeleton o s d) : of K o d ∉ part K o s' 0 := by
  intro hmem
  obtain ⟨φ, hφ⟩ := exists_skeletonAugmentation K o s
  obtain ⟨y, hy, hsupp⟩ := exists_mk_eq_of_mem_part_zero o s' hmem
  have h1 : φ (of K o d) = 1 := (hφ d).1 hd hb hs
  have h2 : φ (mk K o y) = 0 :=
    calc φ (mk K o y) = φ (mk K o (y.sum Finsupp.single)) := by rw [Finsupp.sum_single]
      _ = ∑ e ∈ y.support, y e • φ (of K o e) := by
        rw [Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have he : Finsupp.single e (y e) = y e • Finsupp.single e (1 : K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [he, map_smul, map_smul]
        rfl
      _ = 0 := Finset.sum_eq_zero fun e he => by
        rw [(hφ e).2 (Or.inr (Or.inr fun hse => hne (hse.eq (hsupp e he).2.2))), smul_zero]
  rw [hy, h1] at h2
  exact one_ne_zero h2

end ArrowSpace

end WFoamB
