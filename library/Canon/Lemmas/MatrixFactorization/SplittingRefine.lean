import Canon.Lemmas.MatrixFactorization.Splitting

/-!
# Refining a splitting of a complex

If every summand of a split cochain complex is itself written as a finite direct sum, by
inclusions and projections, the complex is split over the disjoint union of the index sets
(`Splitting.refine`), and the entries of the new matrix of the differential are those of the old
one between the inclusions and the projections of the pieces (`Splitting.refine_mat`).
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

namespace Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : CochainComplex C ℤ} {T : Type}
  [Fintype T] (S : Splitting X T) {P : T → Type} [∀ t, Fintype (P t)] (obj₂ : ∀ t, P t → C)
  (i : ∀ t p, obj₂ t p ⟶ S.obj t) (q : ∀ t p, S.obj t ⟶ obj₂ t p)
  (hiq : ∀ t p, i t p ≫ q t p = 𝟙 (obj₂ t p)) (hne : ∀ t p p', p ≠ p' → i t p ≫ q t p' = 0)
  (hsum : ∀ t, ∑ p, q t p ≫ i t p = 𝟙 (S.obj t))

/-- The splitting of a complex obtained from a splitting `S` by writing every summand `S.obj t`
as the direct sum of objects `obj₂ t p`, with inclusions `i t p` and projections `q t p`. -/
def refine : Splitting X (Σ t, P t) where
  obj x := obj₂ x.1 x.2
  deg x := S.deg x.1
  ι k x := i x.1 x.2 ≫ S.ι k x.1
  π k x := S.π k x.1 ≫ q x.1 x.2
  ι_π_self x := by
    rw [Category.assoc, ← Category.assoc (S.ι _ _), S.ι_π_self, Category.id_comp, hiq]
  ι_π_of_ne k x x' h := by
    obtain ⟨t, p⟩ := x
    obtain ⟨t', p'⟩ := x'
    rw [Category.assoc, ← Category.assoc (S.ι _ _)]
    by_cases ht : t = t'
    · subst ht
      have hp : p ≠ p' := fun hp => h (by rw [hp])
      by_cases hk : k = S.deg t
      · rw [S.ι_π_self' hk, Category.id_comp, hne t p p' hp]
      · rw [S.ι_eq_zero k t hk, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]
    · rw [S.ι_π_of_ne k t t' ht, Limits.zero_comp, Limits.comp_zero]
  ι_eq_zero k x h := by rw [S.ι_eq_zero k x.1 h, Limits.comp_zero]
  π_eq_zero k x h := by rw [S.π_eq_zero k x.1 h, Limits.zero_comp]
  sum_π_ι k := by
    rw [Fintype.sum_sigma, ← S.sum_π_ι k]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ p, (S.π k t ≫ q t p) ≫ i t p ≫ S.ι k t
        = S.π k t ≫ (∑ p, q t p ≫ i t p) ≫ S.ι k t := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Category.assoc]
      _ = S.π k t ≫ S.ι k t := by rw [hsum t, Category.id_comp]

/-- The matrix of the differential for a refined splitting. -/
theorem refine_mat (x x' : Σ t, P t) :
    (S.refine obj₂ i q hiq hne hsum).mat x x' = i x.1 x.2 ≫ S.mat x.1 x'.1 ≫ q x'.1 x'.2 := by
  show (i x.1 x.2 ≫ S.ι (S.deg x.1) x.1) ≫ X.d (S.deg x.1) (S.deg x.1 + 1) ≫
    S.π (S.deg x.1 + 1) x'.1 ≫ q x'.1 x'.2 = _
  unfold mat
  simp only [Category.assoc]

end Splitting

end MatrixFactorization
