import Canon.Other.Proofs.Lemmas.Knot.SwitchSet
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Alternating sums over switches of a skein invariant

Suppose that switching a positive crossing changes an invariant by an element of an ideal `I`
times its values at the crossing, switched and smoothed. Then its alternating sum over all
switches of `m` positive crossings lies in `I ^ m`.
-/

open Finset

namespace Canon.LinkDiagram

variable {R : Type*} [CommRing R]

lemma isPositive_switchSet_of_notMem {D : LinkDiagram} {T : Finset (Fin D.numCrossings)}
    {c : Fin D.numCrossings} (hc : c ∉ T) : (D.switchSet T).isPositive c = D.isPositive c :=
  if_neg hc

/-- Let `V D` be the possible values of an invariant at the code `D`. If the smoothing of a code
with a value has one, and switching a positive crossing changes a value by multiples from `I` of
values at the crossing, switched and smoothed, then an alternating sum over switches of `m`
positive crossings lies in `I ^ m`. -/
theorem alternatingSum_mem_pow (I : Ideal R) {α β z : R} (hα : α ∈ I) (hβ : β ∈ I) (hz : z ∈ I)
    (V : LinkDiagram → R → Prop)
    (hsmooth : ∀ (D : LinkDiagram) (c : Fin D.numCrossings) (a : R), V D a →
      ∃ a₀, V (D.smooth c) a₀)
    (hskein : ∀ (D : LinkDiagram) (c : Fin D.numCrossings) (a b a₀ : R), D.isPositive c = true →
      V D a → V (D.switchCrossing c) b → V (D.smooth c) a₀ →
        a - b = α * a + β * b + z * a₀) :
    ∀ (D : LinkDiagram) (A : Finset (Fin D.numCrossings)) (x : Finset (Fin D.numCrossings) → R),
      (∀ c ∈ A, D.isPositive c = true) → (∀ T ∈ A.powerset, V (D.switchSet T) (x T)) →
      ∑ T ∈ A.powerset, (-1) ^ T.card * x T ∈ I ^ A.card := by
  suffices h : ∀ (m : ℕ) (D : LinkDiagram) (A : Finset (Fin D.numCrossings))
      (x : Finset (Fin D.numCrossings) → R), A.card = m → (∀ c ∈ A, D.isPositive c = true) →
      (∀ T ∈ A.powerset, V (D.switchSet T) (x T)) →
      ∑ T ∈ A.powerset, (-1) ^ T.card * x T ∈ I ^ m from
    fun D A x => h A.card D A x rfl
  intro m
  induction m with
  | zero => intro D A x _ _ _; simp
  | succ m ih =>
    intro D A' x hm hA' hx
    obtain ⟨c, A, hc, rfl, hA⟩ := card_eq_succ.1 hm
    have hcpos : D.isPositive c = true := hA' c (mem_insert_self c A)
    have hApos : ∀ d ∈ A, D.isPositive d = true := fun d hd => hA' d (mem_insert_of_mem hd)
    have hnot : ∀ T ∈ A.powerset, c ∉ T := fun T hT hmem => hc (mem_powerset.1 hT hmem)
    have hxA : ∀ T ∈ A.powerset, V (D.switchSet T) (x T) := fun T hT =>
      hx T (mem_powerset.2 ((mem_powerset.1 hT).trans (subset_insert c A)))
    have hxc : ∀ T ∈ A.powerset, V (D.switchSet (insert c T)) (x (insert c T)) := fun T hT =>
      hx _ (mem_powerset.2 (insert_subset_insert c (mem_powerset.1 hT)))
    choose! y hy using fun T hT => hsmooth (D.switchSet T) c (x T) (hxA T hT)
    -- the three smaller sums
    have h₁ : ∑ T ∈ A.powerset, (-1) ^ T.card * x T ∈ I ^ m := ih D A x hA hApos hxA
    have h₂ : ∑ T ∈ A.powerset, (-1) ^ T.card * x (insert c T) ∈ I ^ m :=
      ih (D.switchSet {c}) A (fun T => x (insert c T)) hA
        (fun d hd => (isPositive_switchSet_of_notMem (D := D) (T := {c})
          fun e => hc (mem_singleton.1 e ▸ hd)).trans (hApos d hd))
        fun T hT => by
          change Finset (Fin D.numCrossings) at T
          have h := hxc T hT
          rw [insert_eq c T,
            ← switchSet_switchSet D {c} T (disjoint_singleton_left.2 (hnot T hT))] at h
          rw [insert_eq c T]
          exact h
    have h₀ : ∑ T ∈ A.powerset, (-1) ^ T.card * y T ∈ I ^ m := by
      have hinj : ∀ T ∈ A.powerset,
          (D.smoothIndices c T).card = T.card := fun T hT => by
        refine card_bij (fun i _ => ((skipEquiv c).symm i : Fin D.numCrossings))
          (fun i hi => D.mem_smoothIndices.1 hi) (fun i _ j _ h => ?_) fun d hd => ?_
        · exact (skipEquiv c).symm.injective (Subtype.ext h)
        · exact ⟨skipEquiv c ⟨d, fun e => hnot T hT (e ▸ hd)⟩,
            D.mem_smoothIndices.2 (by simpa using hd), by simp⟩
      let back : Finset (Fin (D.numCrossings - 1)) → Finset (Fin D.numCrossings) := fun U =>
        A.filter fun d => ∃ i ∈ U, ((skipEquiv c).symm i : Fin D.numCrossings) = d
      have hback : ∀ T ∈ A.powerset, back (D.smoothIndices c T) = T := fun T hT => by
        ext d
        simp only [back, mem_filter, mem_smoothIndices]
        refine ⟨fun ⟨_, i, hi, e⟩ => e ▸ hi, fun hd => ⟨mem_powerset.1 hT hd, ?_⟩⟩
        exact ⟨skipEquiv c ⟨d, fun e => hnot T hT (e ▸ hd)⟩, by simpa using hd, by simp⟩
      have hmem : ∀ U, back U ∈ A.powerset := fun U => mem_powerset.2 (filter_subset _ _)
      have hfor : ∀ U ∈ (D.smoothIndices c A).powerset, D.smoothIndices c (back U) = U := by
        intro U hU
        ext i
        rw [mem_smoothIndices, mem_filter]
        exact ⟨fun ⟨_, j, hj, e⟩ => (skipEquiv c).symm.injective (Subtype.ext e) ▸ hj,
          fun hi => ⟨D.mem_smoothIndices.1 (mem_powerset.1 hU hi), i, hi, rfl⟩⟩
      have h := ih (D.smooth c) (D.smoothIndices c A) (fun U => y (back U))
        ((hinj A (mem_powerset_self A)).trans hA)
        (fun i hi => hApos _ (D.mem_smoothIndices.1 hi)) fun U hU => by
          rw [← hfor U hU, ← D.smooth_switchSet (hnot _ (hmem U)), hfor U hU]
          exact hy _ (hmem U)
      convert h using 1
      refine sum_nbij' (fun T => D.smoothIndices c T) back (fun T hT => mem_powerset.2 fun i hi =>
          D.mem_smoothIndices.2 (mem_powerset.1 hT (D.mem_smoothIndices.1 hi)))
        (fun U _ => hmem U) hback hfor fun T hT => ?_
      rw [hback T hT]
      exact congrArg (fun k : ℕ => (-1 : R) ^ k * y T) (hinj T hT).symm
    -- the sum over the sets with and without `c`
    have key : ∑ T ∈ (insert c A).powerset, (-1) ^ T.card * x T =
        α * (∑ T ∈ A.powerset, (-1) ^ T.card * x T) +
        β * (∑ T ∈ A.powerset, (-1) ^ T.card * x (insert c T)) +
        z * ∑ T ∈ A.powerset, (-1) ^ T.card * y T := by
      simp only [sum_powerset_insert hc, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have h := hskein (D.switchSet T) c (x T) (x (insert c T)) (y T)
        ((isPositive_switchSet_of_notMem (hnot T hT)).trans hcpos) (hxA T hT)
        (by rw [D.switchSet_insert (hnot T hT)]; exact hxc T hT) (hy T hT)
      rw [card_insert_of_notMem (hnot T hT), pow_succ]
      linear_combination (-1 : R) ^ T.card * h
    rw [key, pow_succ']
    exact add_mem (add_mem (Ideal.mul_mem_mul hα h₁) (Ideal.mul_mem_mul hβ h₂))
      (Ideal.mul_mem_mul hz h₀)

end Canon.LinkDiagram
