/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndHeight

/-!
# Smooth functions which separate finitely many points

On a Hausdorff smooth manifold of finite dimension there is a smooth real function whose values
at the points of a given finite set are pairwise further apart than `2`.  Such a function gives
the heights of a system of vertical bands of half-width `1` over curves through the points: the
bands over two different points of the set are then disjoint.

## Main statements

* `Skein.exists_contMDiff_separating`: the separating function.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A smooth function separating finitely many points.**  On a Hausdorff smooth manifold of
finite dimension there is a smooth real function whose values at two different points of a given
finite set differ by more than `2`. -/
theorem exists_contMDiff_separating [T2Space S] {P : Set S} (hP : P.Finite) :
    ∃ g : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 < |g p - g q| := by
  classical
  have hfin : Fintype P := hP.fintype
  obtain ⟨U, hU, hKU, hUd⟩ := KRel.exists_isOpen_pairwise_disjoint
    (K := fun p : P => ({(p : S)} : Set S)) (fun _ => isCompact_singleton)
    (fun p q hpq => disjoint_singleton.2 fun h => hpq (Subtype.ext h))
  choose χ hχ _ _ hχ1 hχ0 using fun p : P =>
    KRel.exists_contMDiff_cutoff_of_isCompact (I := I) (isCompact_singleton (x := (p : S))) (hU p)
      (hKU p)
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  have hval : ∀ q : P, (∑ p : P, (3 * ((e p : ℕ) : ℝ)) * χ p q) = 3 * ((e q : ℕ) : ℝ) := by
    intro q
    rw [Finset.sum_eq_single q]
    · rw [hχ1 q q rfl, mul_one]
    · intro p _ hpq
      have hq : (q : S) ∉ U p := fun hmem =>
        (Set.disjoint_left.1 (hUd hpq) hmem) (hKU q rfl)
      rw [hχ0 p q hq, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
  refine ⟨fun x => ∑ p : P, (3 * ((e p : ℕ) : ℝ)) * χ p x, ?_, fun p hp q hq hpq => ?_⟩
  · exact contMDiff_finsetSum fun p _ => contMDiff_const.mul (hχ p)
  · have h1 := hval ⟨p, hp⟩
    have h2 := hval ⟨q, hq⟩
    simp only at h1 h2
    show 2 < |(∑ x : P, 3 * ((e x : ℕ) : ℝ) * χ x p) - ∑ x : P, 3 * ((e x : ℕ) : ℝ) * χ x q|
    rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hne : (e ⟨p, hp⟩ : ℕ) ≠ (e ⟨q, hq⟩ : ℕ) := fun h =>
      hpq (congrArg Subtype.val (e.injective (Fin.ext h)))
    have h3 : (1 : ℝ) ≤ |((e ⟨p, hp⟩ : ℕ) : ℝ) - ((e ⟨q, hq⟩ : ℕ) : ℝ)| := by
      have h4 : (1 : ℤ) ≤ |((e ⟨p, hp⟩ : ℕ) : ℤ) - ((e ⟨q, hq⟩ : ℕ) : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
      have h5 : ((1 : ℤ) : ℝ) ≤ ((|((e ⟨p, hp⟩ : ℕ) : ℤ) - ((e ⟨q, hq⟩ : ℕ) : ℤ)| : ℤ) : ℝ) :=
        Int.cast_le.2 h4
      rw [Int.cast_abs, Int.cast_sub] at h5
      simpa using h5
    linarith

end Skein
