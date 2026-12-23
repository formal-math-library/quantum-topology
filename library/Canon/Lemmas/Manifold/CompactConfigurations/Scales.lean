/-
Products of scales of a nested family.
-/
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Inverse

/-!
# Products of the scales of a nested family

Near a stratum of the compactified configurations each set of a nested family has a scale, and the
distance of two points is governed by the product of the scales of all sets that contain both.

## Main definitions

* `Manifold.commonScale t A`: the product of the scales of the sets that contain `A`.

## Main results

* `Manifold.scaleProduct_transferredScale`: scales of a second nested family with the same products.
-/

open Set FurtherNotions.StratumCoordinates
open scoped ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {𝒮 𝒯 : Finset (Finset (Fin m))}

/-- The product of the scales of the sets of the family that contain `A`. -/
def commonScale (t : ↥𝒮 → ℝ) (A : Finset (Fin m)) : ℝ :=
  ∏ T : ↥𝒮, if A ⊆ T.1 then t T else 1

/-- The product of the scales of the sets of the family that contain `B` but not `A`. -/
def scaleRatio (t : ↥𝒮 → ℝ) (A B : Finset (Fin m)) : ℝ :=
  ∏ T : ↥𝒮, if B ⊆ T.1 ∧ ¬A ⊆ T.1 then t T else 1

theorem commonScale_mul_scaleRatio (t : ↥𝒮 → ℝ) {A B : Finset (Fin m)}
    (h : ∀ T ∈ 𝒮, A ⊆ T → B ⊆ T) : commonScale t A * scaleRatio t A B = commonScale t B := by
  simp only [commonScale, scaleRatio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun T _ => ?_
  by_cases hA : A ⊆ T.1
  · simp [hA, h T.1 T.2 hA]
  · simp [hA]

theorem commonScale_pos {t : ↥𝒮 → ℝ} (ht : ∀ S, 0 < t S) (A : Finset (Fin m)) :
    0 < commonScale t A := Finset.prod_pos fun T _ => by
  split_ifs
  exacts [ht T, one_pos]

/-- Products of some of the scales are smooth functions of the scales. -/
theorem contDiff_prod_ite (p : ↥𝒮 → Prop) [DecidablePred p] :
    ContDiff ℝ ∞ fun t : ↥𝒮 → ℝ => ∏ T, if p T then t T else 1 :=
  contDiff_prod fun T _ => by
    by_cases hT : p T
    · simpa only [if_pos hT] using contDiff_apply ℝ ℝ T
    · simpa only [if_neg hT] using contDiff_const

theorem contDiff_commonScale (A : Finset (Fin m)) :
    ContDiff ℝ ∞ fun t : ↥𝒮 → ℝ => commonScale t A := contDiff_prod_ite _

theorem contDiff_scaleRatio (A B : Finset (Fin m)) :
    ContDiff ℝ ∞ fun t : ↥𝒮 → ℝ => scaleRatio t A B := contDiff_prod_ite _

/-- In a set with at least two elements there is for each element another one such that every set of
a nested family that contains both contains the whole set. -/
theorem exists_forall_pair_subset (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    {A : Finset (Fin m)} (hA : 2 ≤ A.card) {k : Fin m} (hk : k ∈ A) :
    ∃ i ∈ A, i ≠ k ∧ ∀ T ∈ 𝒮, {i, k} ⊆ T → A ⊆ T := by
  obtain ⟨j, hj, hjk⟩ := Finset.exists_mem_ne hA k
  obtain ⟨i, hi, hmin⟩ := (A.erase k).exists_min_image
    (fun i => (𝒮.filter fun T => ({i, k} : Finset (Fin m)) ⊆ T).card)
    ⟨j, Finset.mem_erase.2 ⟨hjk, hj⟩⟩
  refine ⟨i, Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi, fun T hT hTi l hl => ?_⟩
  rcases eq_or_ne l k with rfl | hlk
  · exact hTi (by simp)
  by_contra hlT
  refine absurd (hmin l (Finset.mem_erase.2 ⟨hlk, hl⟩)) (not_le.2 (Finset.card_lt_card ?_))
  refine (Finset.ssubset_iff_of_subset fun R hR => ?_).2
    ⟨T, Finset.mem_filter.2 ⟨hT, hTi⟩, fun h => hlT ((Finset.mem_filter.1 h).2 (by simp))⟩
  obtain ⟨hR, hRl⟩ := Finset.mem_filter.1 hR
  refine Finset.mem_filter.2 ⟨hR, ?_⟩
  rcases hn R hR T hT with h | h | h
  · exact absurd (h (hRl (by simp))) hlT
  · exact hTi.trans h
  · exact absurd (hTi (by simp : k ∈ ({i, k} : Finset (Fin m))))
      (Finset.disjoint_left.1 h (hRl (by simp)))

/-- The scales of a second family `𝒯`: each scale of the first family counts for the largest set of
`𝒯` in its set. -/
def transferredScale (t : ↥𝒮 → ℝ) (R : ↥𝒯) : ℝ :=
  ∏ T : ↥𝒮, if R.1 ⊆ T.1 ∧ ∀ Q ∈ 𝒯, R.1 ⊂ Q → ¬Q ⊆ T.1 then t T else 1

/-- The scales of the second family have the same products. -/
theorem scaleProduct_transferredScale (hn : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (t : ↥𝒮 → ℝ) {R : ↥𝒯} (hR : R.1.Nonempty) :
    scaleProduct (transferredScale t) R = commonScale t R.1 := by
  have h1 : ∀ Q : ↥𝒯, (if R.1 ⊆ Q.1 then transferredScale t Q else 1) =
      ∏ T : ↥𝒮, if R.1 ⊆ Q.1 ∧ Q.1 ⊆ T.1 ∧ ∀ P ∈ 𝒯, Q.1 ⊂ P → ¬P ⊆ T.1 then t T else 1 :=
      fun Q => by
    by_cases h : R.1 ⊆ Q.1
    · simp only [h, if_true, true_and, transferredScale]
    · simp [h]
  rw [scaleProduct, Finset.prod_congr rfl fun Q _ => h1 Q, Finset.prod_comm, commonScale]
  refine Finset.prod_congr rfl fun T _ => ?_
  by_cases hRT : R.1 ⊆ T.1
  · obtain ⟨Q, hQ, hmax⟩ :=
      (Finset.univ.filter fun Q : ↥𝒯 => R.1 ⊆ Q.1 ∧ Q.1 ⊆ T.1).exists_max_image
        (fun Q => Q.1.card) ⟨R, by simpa using hRT⟩
    obtain ⟨-, hRQ, hQT⟩ := Finset.mem_filter.1 hQ
    have hQm : ∀ P ∈ 𝒯, Q.1 ⊂ P → ¬P ⊆ T.1 := fun P hP hQP hPT =>
      absurd (hmax ⟨P, hP⟩ (by simpa using ⟨hRQ.trans hQP.subset, hPT⟩))
        (not_le.2 (Finset.card_lt_card hQP))
    rw [if_pos hRT, Finset.prod_eq_single Q (fun P _ hPQ => if_neg ?_)
      fun e => absurd (Finset.mem_univ Q) e, if_pos ⟨hRQ, hQT, hQm⟩]
    rintro ⟨hRP, hPT, hPm⟩
    obtain ⟨k, hk⟩ := hR
    rcases hn P.1 P.2 Q.1 Q.2 with h | h | h
    · exact hPm Q.1 Q.2 (h.ssubset_of_ne fun e => hPQ (Subtype.ext e)) hQT
    · exact hQm P.1 P.2 (h.ssubset_of_ne fun e => hPQ (Subtype.ext e.symm)) hPT
    · exact Finset.disjoint_left.1 h (hRP hk) (hRQ hk)
  · rw [if_neg hRT]
    exact Finset.prod_eq_one fun Q _ => if_neg fun h => hRT (h.1.trans h.2.1)

end Manifold

end
