/-
The signature of the linking matrix of a link with a component that links no other.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.LinkingNumber

/-!
# A component that links no other

The signature of the linking matrix of a framed link is that of the other components plus the sign
of the framing, when a component links none of the others.

## Main results

* `Knot.Link.signature_linkingMatrix_of_split`
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.Link

/-- **The signature and a split component.** -/
theorem signature_linkingMatrix_of_split {m n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (a : Fin m → ℤ) {k : Fin m}
    {f : Fin n ↪ Fin m} (hf : range f = {k}ᶜ) (h : ∀ i, L.sphereLinkingNumber (f i) k = 0) :
    ((L.linkingMatrix a).map (Int.cast : ℤ → ℝ)).signature =
      (((L.sublink f).linkingMatrix fun i => a (f i)).map (Int.cast : ℤ → ℝ)).signature +
        (a k).sign := by
  have hfk : ∀ i, f i ≠ k := fun i h => by
    have : f i ∈ range f := mem_range_self i
    rw [hf] at this
    exact this h
  let e : Fin n ⊕ Unit ≃ Fin m := Equiv.ofBijective (Sum.elim f fun _ => k)
    ⟨Function.Injective.sumElim f.injective (fun _ _ _ => rfl) fun i _ => hfk i, fun l => by
      by_cases hl : l = k
      · exact ⟨.inr (), hl.symm⟩
      · obtain ⟨i, hi⟩ := show l ∈ range f by rw [hf]; exact hl
        exact ⟨.inl i, hi⟩⟩
  have hB : ((L.linkingMatrix a).map (Int.cast : ℤ → ℝ)).submatrix e e = Matrix.fromBlocks
      (((L.sublink f).linkingMatrix fun i => a (f i)).map (Int.cast : ℤ → ℝ)) 0 0
      (Matrix.diagonal fun _ : Unit => (a k : ℝ)) := by
    ext (i | i) (j | j)
    · show ((L.linkingMatrix a (f i) (f j) : ℤ) : ℝ) = _
      simp [linkingMatrix, f.injective.eq_iff, sphereLinkingNumber_sublink]
    · show ((L.linkingMatrix a (f i) k : ℤ) : ℝ) = _
      simp [linkingMatrix, hfk i, h]
    · show ((L.linkingMatrix a k (f j) : ℤ) : ℝ) = _
      rw [← (L.linkingMatrix_isSymm a).apply]
      simp [linkingMatrix, hfk j, h]
    · show ((L.linkingMatrix a k k : ℤ) : ℝ) = _
      simp [linkingMatrix]
  rw [← Matrix.signature_submatrix_equiv e, hB]
  simp only [Matrix.signature, Matrix.posInertia_fromBlocks_zero, Matrix.negInertia_fromBlocks_zero,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  rcases lt_trichotomy (a k) 0 with h0 | h0 | h0
  · have h1 : (a k : ℝ) < 0 := by exact_mod_cast h0
    simp [h1, h1.not_gt, Int.sign_eq_neg_one_of_neg h0]
    ring
  · simp [h0]
  · have h1 : (0 : ℝ) < a k := by exact_mod_cast h0
    simp [h1, h1.not_gt, Int.sign_eq_one_of_pos h0]
    ring

end Knot.Link
