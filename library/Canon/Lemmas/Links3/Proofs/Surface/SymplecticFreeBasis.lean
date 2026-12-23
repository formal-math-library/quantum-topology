import Canon.Lemmas.HomologyCylinder.JohnsonKernel
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Canon.Published3.Surface.SymplecticFreeBasis

/-!
# Symplectic free bases of the group of a bordered surface

`Surface.OneBoundary.IsSymplecticBasis` pairs off the members of a free basis of the group of a
surface by a bijection and asks their homology classes to be a symplectic basis up to a global sign,
for a form which in the proofs is the intersection form.  With the sign `1` this says that the
basis, numbered by this bijection, is symplectic in the sense of `Published3.IsSymplecticFreeBasis`,
and with the sign `-1` that it is so once the two halves have changed places.
-/

open AlgebraicTopology

namespace Published3.Links

variable {g : ℕ} {S : Surface.OneBoundary g} {X : Type}
  {b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
  {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}

/-- The free basis of the proofs in terms of the matrix of the form. -/
theorem isSymplecticBasis_iff {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} :
    Surface.OneBoundary.IsSymplecticBasis b ω e ε ↔
      ε * ε = 1 ∧ ∀ i j, ω (S.homologyClass (b (e i))) (S.homologyClass (b (e j))) =
        -(ε * Matrix.J (Fin g) ℤ i j) := by
  constructor
  · intro h
    refine ⟨h.sign_mul_self, ?_⟩
    rintro (i | i) (j | j)
    · simp [Matrix.J, h.inl_inl]
    · simp [Matrix.J, h.inl_inr, Matrix.one_apply]
    · simp [Matrix.J, h.inr_inl, Matrix.one_apply, apply_ite Neg.neg]
    · simp [Matrix.J, h.inr_inr]
  · rintro ⟨hε, key⟩
    refine ⟨hε, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> rw [key] <;>
      simp [Matrix.J, Matrix.one_apply]
    split_ifs <;> simp

/-- For the intersection form, a free basis is symplectic with the sign `1` exactly when it
corresponds to a symplectic basis, its members being numbered by the bijection that pairs them. -/
theorem isSymplecticBasis_one_iff (hω : S.IsIntersectionForm ω) {e : Fin g ⊕ Fin g ≃ X} :
    Surface.OneBoundary.IsSymplecticBasis b ω e 1 ↔ IsSymplecticFreeBasis S (b.reindex e.symm) := by
  rw [isSymplecticBasis_iff, and_iff_right (one_mul 1)]
  constructor
  · exact fun h => ⟨ω, hω, fun i j => by simpa [FreeGroupBasis.reindex_apply] using h i j⟩
  · rintro ⟨ω', hω', h⟩ i j
    rw [← hω.eq hω', one_mul]
    simpa [FreeGroupBasis.reindex_apply] using h i j

/-- For the intersection form, a free basis is symplectic with the sign `-1` exactly when it
corresponds to a symplectic basis after the two halves have changed places. -/
theorem isSymplecticBasis_neg_one_iff (hω : S.IsIntersectionForm ω) {e : Fin g ⊕ Fin g ≃ X} :
    Surface.OneBoundary.IsSymplecticBasis b ω e (-1) ↔
      IsSymplecticFreeBasis S (b.reindex ((Equiv.sumComm _ _).trans e).symm) := by
  rw [← isSymplecticBasis_one_iff hω, isSymplecticBasis_iff, isSymplecticBasis_iff]
  have key (i j : Fin g ⊕ Fin g) : Matrix.J (Fin g) ℤ i.swap j.swap = -Matrix.J (Fin g) ℤ i j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J]
  refine and_congr (by norm_num) ⟨fun h i j => ?_, fun h i j => ?_⟩
  · refine (h i.swap j.swap).trans ?_
    rw [key, one_mul, neg_one_mul, neg_neg]
  · have h1 := h i.swap j.swap
    rw [key, one_mul, neg_neg] at h1
    rw [neg_one_mul, neg_neg, ← h1]
    simp

end Published3.Links
