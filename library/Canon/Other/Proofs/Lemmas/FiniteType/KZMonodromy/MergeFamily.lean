import Canon.Other.Proofs.FiniteType.DrinfeldKohno

/-!
# Merging strands of an infinitesimal braid family

A map `f` of strands turns a family `T` of chords into the family whose chord between `a` and `b`
is the sum of the chords between the fibres of `a` and `b`.
-/

noncomputable section

namespace Canon.IsInfinitesimalBraidFamily

open HorizontalChordAlgebra

variable {B : Type*} [Ring B] {l m n : ℕ} {T : Fin n → Fin n → B}

/-- The family merged along `f`: between distinct strands, the sum over the two fibres. -/
def merge (f : Fin n → Fin m) (T : Fin n → Fin n → B) (a b : Fin m) : B :=
  if a = b then 0 else ∑ k with f k = a, ∑ l with f l = b, T k l

/-- Between distinct strands the merged chord is the double sum over the fibres. -/
theorem merge_of_ne (f : Fin n → Fin m) (T : Fin n → Fin n → B) {a b : Fin m} (h : a ≠ b) :
    merge f T a b = ∑ k with f k = a, ∑ l with f l = b, T k l :=
  if_neg h

/-- Merging along a composite is merging twice. -/
theorem merge_merge (f : Fin n → Fin m) (g : Fin m → Fin l) (T : Fin n → Fin n → B) :
    merge g (merge f T) = merge (g ∘ f) T := by
  funext a b
  rcases eq_or_ne a b with rfl | hab
  · simp [merge]
  rw [merge_of_ne _ _ hab, merge_of_ne _ _ hab]
  have key : ∀ (a : Fin l) (F : Fin n → B),
      ∑ p with g p = a, ∑ k with f k = p, F k = ∑ k with (g ∘ f) k = a, F k := by
    intro a F
    rw [← Finset.sum_biUnion fun p _ q _ hpq => Finset.disjoint_filter.2 fun k _ h h' =>
      hpq (h.symm.trans h')]
    refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp
  rw [← key a]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : g p = a := (Finset.mem_filter.1 hp).2
  rw [Finset.sum_congr rfl fun q hq => merge_of_ne f T (a := p) (b := q) fun h =>
    hab (hp'.symm.trans ((congrArg g h).trans (Finset.mem_filter.1 hq).2)), Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => key b (T k)

/-- An additive map commutes with merging. -/
theorem map_merge {C F : Type*} [Ring C] [FunLike F B C] [AddMonoidHomClass F B C] (φ : F)
    (f : Fin n → Fin m) (T : Fin n → Fin n → B) :
    merge f (fun a b => φ (T a b)) = fun a b => φ (merge f T a b) := by
  funext a b
  unfold merge
  split_ifs <;> simp [map_sum]

/-- Merging preserves every additive subgroup containing the family. -/
theorem merge_mem {σ : Type*} [SetLike σ B] [AddSubmonoidClass σ B] {I : σ}
    (hI : ∀ i j, T i j ∈ I) (f : Fin n → Fin m) (a b : Fin m) : merge f T a b ∈ I := by
  unfold merge
  split_ifs
  · exact zero_mem I
  · exact sum_mem fun k _ => sum_mem fun l _ => hI k l

/-- The merged family is the image of the block chords. -/
theorem merge_eq_lift (hT : IsInfinitesimalBraidFamily T) (f : Fin n → Fin m) (a b : Fin m) :
    merge f T a b =
      lift T hT (blockChord (R := ℤ) (fun k => some (f k)) a b) := by
  unfold merge blockChord
  split_ifs <;> simp [map_sum]

/-- A merged family is an infinitesimal braid family. -/
theorem merge_isInfinitesimalBraidFamily (hT : IsInfinitesimalBraidFamily T) (f : Fin n → Fin m) :
    IsInfinitesimalBraidFamily (merge f T) := by
  have h := isInfinitesimalBraidFamily_blockChord (R := ℤ) (fun k => some (f k))
  refine ⟨fun i j => ?_, fun i => if_pos rfl, fun h₁ h₂ h₃ h₄ h₅ h₆ => ?_,
    fun h₁ h₂ h₃ => ?_⟩
  · rw [merge_eq_lift hT, merge_eq_lift hT, h.symm]
  · rw [merge_eq_lift hT, merge_eq_lift hT]
    exact (h.disjoint h₁ h₂ h₃ h₄ h₅ h₆).map _
  · rw [merge_eq_lift hT, merge_eq_lift hT, merge_eq_lift hT, ← map_add]
    exact (h.fourTerm h₁ h₂ h₃).map _

end Canon.IsInfinitesimalBraidFamily
