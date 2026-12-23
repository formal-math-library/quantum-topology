import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth extension from a complex of coordinate simplices

A function which is smooth on each of finitely many faces of the standard simplex extends from
their union to a smooth function on the coordinate space. About a common vertex the faces are
added one at a time, each by the affine projection onto it that keeps that vertex; the extensions
about the vertices are added up with the coordinates as weights.

## Main results

* `Canon.exists_contDiff_eqOn_closedSimplex`
-/

open Set
open scoped ContDiff

namespace Canon

variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- The affine projection onto the face of the indices `s` which gives the weight that is lost to
the index `j`. -/
private noncomputable def faceProjection (s : Finset ι) (j : ι) (x : ι → ℝ) (i : ι) : ℝ :=
  (if i ∈ s then x i else 0) + if i = j then 1 - ∑ k ∈ s, x k else 0

private theorem contDiff_faceProjection (s : Finset ι) (j : ι) :
    ContDiff ℝ ∞ (faceProjection s j) :=
  contDiff_pi.2 fun i => by
    unfold faceProjection
    split_ifs <;> fun_prop

private theorem faceProjection_eq_self {s : Finset ι} {j : ι} {x : ι → ℝ}
    (hx : x ∈ closedSimplex s) : faceProjection s j x = x := by
  have hsum : ∑ k ∈ s, x k = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2
  funext i
  by_cases hi : i ∈ s
  · simp [faceProjection, hi, hsum]
  · simp [faceProjection, hi, hsum, hx.2 i hi]

private theorem faceProjection_mem {s t : Finset ι} {j : ι} (hjs : j ∈ s) (hjt : j ∈ t)
    {x : ι → ℝ} (hx : x ∈ closedSimplex t) :
    faceProjection s j x ∈ closedSimplex s ∧ faceProjection s j x ∈ closedSimplex t := by
  classical
  have hle : ∑ k ∈ s, x k ≤ 1 := hx.1.2 ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hx.1.1 i
  have hstd : faceProjection s j x ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => add_nonneg ?_ ?_, ?_⟩
    · split_ifs
      exacts [hx.1.1 i, le_rfl]
    · split_ifs
      exacts [sub_nonneg.2 hle, le_rfl]
    · simp [faceProjection, Finset.sum_add_distrib, Finset.sum_ite_mem]
  refine ⟨⟨hstd, fun i hi => ?_⟩, ⟨hstd, fun i hi => ?_⟩⟩ <;>
    have hij : i ≠ j := fun h => hi (h ▸ ‹_›)
  · simp [faceProjection, hi, hij]
  · simp [faceProjection, hij, hx.2 i hi]

/-- A function that is smooth on each of finitely many faces with a common vertex extends from
their union to a smooth function. -/
private theorem exists_contDiff_eqOn_star {f : (ι → ℝ) → ℝ} {j : ι} (A : Finset (Finset ι))
    (hj : ∀ s ∈ A, j ∈ s)
    (hf : ∀ s ∈ A, ∃ F : (ι → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ EqOn f F (closedSimplex s)) :
    ∃ F : (ι → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ ∀ s ∈ A, EqOn f F (closedSimplex s) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, contDiff_const, by simp⟩
  | @insert s A hsA IH =>
    obtain ⟨F, hF, hFA⟩ := IH (fun t ht => hj t (Finset.mem_insert_of_mem ht))
      fun t ht => hf t (Finset.mem_insert_of_mem ht)
    obtain ⟨G, hG, hGs⟩ := hf s (Finset.mem_insert_self s A)
    refine ⟨fun x => F x + (G (faceProjection s j x) - F (faceProjection s j x)),
      hF.add ((hG.comp (contDiff_faceProjection s j)).sub
        (hF.comp (contDiff_faceProjection s j))), fun t ht x hx => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | ht
    · simp [faceProjection_eq_self hx, hGs hx]
    · obtain ⟨hs, ht'⟩ := faceProjection_mem (hj s (Finset.mem_insert_self s A))
        (hj t (Finset.mem_insert_of_mem ht)) hx
      simp [← hFA t ht hx, ← hGs hs, ← hFA t ht ht']

/-- A function that is smooth on each of finitely many faces of the standard simplex extends from
their union to a smooth function. -/
theorem exists_contDiff_eqOn_closedSimplex {f : (ι → ℝ) → ℝ} (A : Finset (Finset ι))
    (hf : ∀ s ∈ A, ∃ F : (ι → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ EqOn f F (closedSimplex s)) :
    ∃ F : (ι → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ ∀ s ∈ A, EqOn f F (closedSimplex s) := by
  classical
  choose F hF hFA using fun j => exists_contDiff_eqOn_star (f := f) (A.filter (j ∈ ·))
    (fun s hs => (Finset.mem_filter.1 hs).2) fun s hs => hf s (Finset.mem_filter.1 hs).1
  refine ⟨fun x => ∑ j, x j * F j x,
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).mul (hF j), fun s hs x hx => ?_⟩
  show f x = ∑ j, x j * F j x
  have hterm : ∀ j, x j * F j x = x j * f x := fun j => by
    by_cases hj : j ∈ s
    · rw [← hFA j s (Finset.mem_filter.2 ⟨hs, hj⟩) hx]
    · rw [hx.2 j hj, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, hx.1.2, one_mul]

end Canon
