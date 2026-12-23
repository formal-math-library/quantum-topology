import Canon.Published3.Surface.BoundingPairMap
import Mathlib.Tactic.Group

/-!
# The values of bounding pair maps

The standard bounding pair map conjugates the handles between the two curves and multiplies `a_h` by
their word. Bounding pair maps act trivially on the homology, and so do all conjugates of such
automorphisms under mapping classes.
-/

namespace Published3.BoundaryAut

open commutatorElement
open FreeGroup (of)

variable {g : ℕ}

/-- The Torelli group is normal in the mapping class group. -/
theorem conj_mem_torelli (φ : BoundaryAut g) {t : MulAut (FreeGroup (Fin g × Fin 2))}
    (ht : t ∈ torelli g) : φ.1 * t * φ.1⁻¹ ∈ torelli g := by
  refine ⟨mul_mem (mul_mem φ.2 ht.1) (inv_mem φ.2), fun x => ?_⟩
  have h := congrArg (Abelianization.map φ.1.toMonoidHom) (ht.2 (φ.1⁻¹ x))
  rw [Abelianization.map_of, Abelianization.map_of] at h
  exact h.trans (congrArg Abelianization.of (MulAut.apply_inv_self _ φ.1 x))

/-- The values of the twist about the curve that runs round the handles `p, …, h - 1`. -/
theorem curveTwist_of (p h : Fin g) (x : Fin g × Fin 2) :
    (curveTwist p h).1 (of x) = if p ≤ x.1 ∧ x.1 < h then pairLoop p h * of x * (pairLoop p h)⁻¹
      else if x = (h, 0) then pairLoop p h * of x else of x :=
  ofImages_of ..

/-- The twist about `b_h` sends `a_h` to `a_h b_h` and fixes the other generators. -/
theorem curveTwist_self (h : Fin g) (x : Fin g × Fin 2) :
    (curveTwist h h).1 (of x) = if x = (h, 0) then of (h, 0) * of (h, 1) else of x := by
  rw [curveTwist_of, if_neg fun h2 => h2.1.not_gt h2.2]
  split_ifs with h2
  · rw [h2, pairLoop, handleWord_of_le le_rfl]
    group
  · rfl

/-- The values of the standard bounding pair map. -/
theorem boundingPairMap_one_of (p h : Fin g) (x : Fin g × Fin 2) :
    (boundingPairMap 1 p h).1 (of x) =
      if p ≤ x.1 ∧ x.1 < h then pairLoop p h * of x * (pairLoop p h)⁻¹
      else if x = (h, 0) then handleWord g p h * of x else of x := by
  have h1 (y) : (boundingPairMap 1 p h).1 ((curveTwist h h).1 y) = (curveTwist p h).1 y := by
    rw [boundingPairMap, one_mul, inv_one, mul_one]
    exact congrArg (curveTwist p h).1 ((curveTwist h h).1.symm_apply_apply y)
  have h2 (y) (hy : y ≠ (h, 0)) : (boundingPairMap 1 p h).1 (of y) = (curveTwist p h).1 (of y) := by
    rw [← h1, curveTwist_self, if_neg hy]
  by_cases h3 : x = (h, 0)
  · subst h3
    have h4 := h1 (of (h, 0))
    rw [curveTwist_self, if_pos rfl, map_mul, h2 (h, 1) (by simp), curveTwist_of,
      curveTwist_of] at h4
    simp only [lt_irrefl, and_false, if_false, if_true] at h4 ⊢
    rw [if_neg (by simp), ← eq_mul_inv_iff_mul_eq] at h4
    rw [h4, pairLoop]
    group
  · rw [h2 x h3, curveTwist_of, if_neg h3, if_neg h3]

/-- Bounding pair maps lie in the Torelli group. -/
theorem boundingPairMap_mem_torelli (φ : BoundaryAut g) (p h : Fin g) :
    (boundingPairMap φ p h).1 ∈ torelli g := by
  have h1 : (boundingPairMap 1 p h).1 ∈ torelli g := by
    refine ⟨(boundingPairMap 1 p h).2, DFunLike.congr_fun (FreeGroup.ext_hom
      (Abelianization.of.comp (boundingPairMap 1 p h).1.toMonoidHom) Abelianization.of fun x => ?_)⟩
    change Abelianization.of ((boundingPairMap 1 p h).1 (of x)) = _
    rw [boundingPairMap_one_of]
    split_ifs
    · rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    · rw [map_mul, abelianization_handleWord, one_mul]
    · rfl
  have h2 : boundingPairMap φ p h = φ * boundingPairMap 1 p h * φ⁻¹ := by
    simp [boundingPairMap]
  rw [h2]
  exact conj_mem_torelli φ h1

end Published3.BoundaryAut
