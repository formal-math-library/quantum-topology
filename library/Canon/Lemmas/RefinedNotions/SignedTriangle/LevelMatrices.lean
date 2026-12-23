/-
Matrices of a surgery triangle that are triangular for levels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleOrdered
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps

/-!
# Triangular matrices of a surgery triangle

The generators of the middle complex of a surgery triangle are copies of those of the outer ones.
When the entries of the two maps are units at the copies and otherwise lower levels, and the
homotopy of their composite does not raise them, the second map is bijective on homology as soon as
the first complex is exact.

## Main results

* `RefinedNotions.SignedNaturality.matrixMap_comp`: compositions of maps with given matrices.
* `RefinedNotions.SignedNaturality.bijective_of_levels`: the second map.
-/

open FloerAnalysis.Surgery

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The composition of maps with given matrices. -/
theorem matrixMap_comp {R G₁ G₂ G : Type*} [CommRing R] [NoZeroDivisors R] [Finite G₂] [Finite G]
    (c : G₁ → G₂ → R) (c' : G₂ → G → R) :
    matrixMap c' ∘ₗ matrixMap c = matrixMap fun x v => ∑ᶠ p, c x p * c' p v := by
  refine Finsupp.lhom_ext fun x r => Finsupp.ext fun v => ?_
  rw [LinearMap.comp_apply, matrixMap_apply, matrixMap_single_apply, mul_finsum]
  exact finsum_congr fun p => by rw [matrixMap_single_apply, mul_assoc]

variable {R GA GB GC : Type*} [CommRing R] [NoZeroDivisors R] [Finite GA] [Finite GB] [Finite GC]

/-- **The second map of a surgery triangle of matrices** is bijective on homology when the first
complex is exact. -/
theorem bijective_of_levels (e : GA ⊕ GC ≃ GB) (L : GB → ℚ) {a : GA → GA → R} {b : GB → GB → R}
    {c : GC → GC → R} {f₁ : GA → GB → R} {f₂ : GB → GC → R} {h : GA → GC → R}
    (hA : Function.Exact (matrixMap a) (matrixMap a)) (hB : ∀ x z, ∑ᶠ y, b x y * b y z = 0)
    (h₁ : ∀ x v, ∑ᶠ x', a x x' * f₁ x' v = ∑ᶠ v', f₁ x v' * b v' v)
    (h₂ : ∀ v y, ∑ᶠ v', b v v' * f₂ v' y = ∑ᶠ y', f₂ v y' * c y' y)
    (hh : ∀ x y, ∑ᶠ v, f₁ x v * f₂ v y + ∑ᶠ y', h x y' * c y' y + ∑ᶠ x', a x x' * h x' y = 0)
    (diag₁ : ∀ x, IsUnit (f₁ x (e (Sum.inl x))))
    (lower₁ : ∀ x x', x' ≠ x → f₁ x (e (Sum.inl x')) ≠ 0 → L (e (Sum.inl x')) < L (e (Sum.inl x)))
    (diag₂ : ∀ y, IsUnit (f₂ (e (Sum.inr y)) y))
    (lower₂ : ∀ y y', y' ≠ y → f₂ (e (Sum.inr y)) y' ≠ 0 → L (e (Sum.inr y')) < L (e (Sum.inr y)))
    (lowerB : ∀ y x, b (e (Sum.inr y)) (e (Sum.inl x)) ≠ 0 → L (e (Sum.inl x)) < L (e (Sum.inr y)))
    (lowerH : ∀ x y, h x y ≠ 0 → L (e (Sum.inr y)) ≤ L (e (Sum.inl x))) :
    (∀ s, matrixMap b s = 0 → matrixMap f₂ s ∈ LinearMap.range (matrixMap c) →
      s ∈ LinearMap.range (matrixMap b)) ∧
    ∀ t, matrixMap c t = 0 → ∃ s, matrixMap b s = 0 ∧ matrixMap f₂ s = t := by
  -- the order: the level, then the kind
  let lt : GA ⊕ GC → GA ⊕ GC → Prop := fun u v =>
    L (e u) < L (e v) ∨ L (e u) = L (e v) ∧ u.isRight ∧ v.isLeft
  have : IsStrictOrder (GA ⊕ GC) lt :=
    { irrefl := fun u h => by
        rcases h with h | ⟨-, h, h'⟩
        · exact lt_irrefl _ h
        · cases u <;> simp_all
      trans := fun u v w h h' => by
        rcases h with h | ⟨h, hu, hv⟩ <;> rcases h' with h' | ⟨h', hv', hw⟩
        · exact Or.inl (h.trans h')
        · exact Or.inl (h' ▸ h)
        · exact Or.inl (h.symm ▸ h')
        · cases v <;> simp_all }
  refine bijective_of_ordered e lt (matrixMap f₁) _ (matrixMap h) hA ?_ ?_ ?_ ?_ (fun x => ?_)
    (fun x x' hne h => Or.inl (lower₁ x x' hne ?_)) (fun y => ?_)
    (fun y y' hne h => Or.inl (lower₂ y y' hne ?_)) (fun y x h => Or.inl (lowerB y x ?_))
    fun x y hxy => ?_
  · rw [matrixMap_comp]
    refine Finsupp.lhom_ext fun x r => Finsupp.ext fun v => ?_
    rw [matrixMap_single_apply, hB, mul_zero]
    rfl
  · rw [matrixMap_comp, matrixMap_comp]
    exact congrArg matrixMap (funext fun x => funext fun v => h₁ x v)
  · rw [matrixMap_comp, matrixMap_comp]
    exact congrArg matrixMap (funext fun x => funext fun v => h₂ x v)
  · rw [matrixMap_comp, matrixMap_comp, matrixMap_comp]
    refine Finsupp.lhom_ext fun x r => Finsupp.ext fun y => ?_
    simp only [LinearMap.add_apply, Finsupp.add_apply, matrixMap_single_apply, ← mul_add, hh,
      mul_zero]
    rfl
  · rw [matrixMap_single_apply, one_mul]
    exact diag₁ x
  · rwa [matrixMap_single_apply, one_mul] at h
  · rw [matrixMap_single_apply, one_mul]
    exact diag₂ y
  · rwa [matrixMap_single_apply, one_mul] at h
  · rwa [matrixMap_single_apply, one_mul] at h
  · rw [matrixMap_single_apply, one_mul] at hxy
    exact (lowerH x y hxy).lt_or_eq.imp id fun h => ⟨h, rfl, rfl⟩

end RefinedNotions.SignedNaturality
