import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending

/-!
# Knots with an embedded projection

A knot whose vertical projection is an embedded curve in the plane is unknotted.
-/

noncomputable section

namespace Canon.Knot

/-- A knot whose shadow is immersed and injective modulo the period is an unknot. -/
theorem isUnknot_of_shadow_injective (K : Knot)
    (himm : ∀ i t, deriv (K.1.shadow i) t ≠ 0)
    (hinj : ∀ p q : Fin K.1.numComponents × ℝ, p.2 ∈ Set.Ico (0 : ℝ) 1 → q.2 ∈ Set.Ico (0 : ℝ) 1 →
      K.1.shadow p.1 p.2 = K.1.shadow q.1 q.2 → p = q) :
    K.1.IsUnknot := by
  have hn : K.1.numComponents = 1 := K.2
  have hgen : K.1.IsGeneric := ⟨himm, fun p q r hp hq _ h _ => Or.inl (hinj p q hp hq h),
    fun p q hp hq hne h => absurd (hinj p q hp hq h) hne⟩
  have hnot : ∀ p, p.2 ∈ Set.Ico (0 : ℝ) 1 → ¬ K.1.IsDoublePoint p := by
    rintro p hp ⟨q, hq, hne, h⟩
    exact hne ⟨by rw [hinj q p hq hp h], 0, by rw [hinj q p hq hp h]; simp⟩
  have hproj : (LinkDiagram.circles K.1.numComponents).IsProjectionOf K.1 :=
    ⟨hgen, fun x => x.1.elim0, fun x => x.1.elim0,
      fun p => ⟨fun ⟨x, _⟩ => x.1.elim0, fun h => absurd h.2 (hnot p h.1)⟩,
      fun c => c.elim0, fun c => c.elim0, by
        show K.1.numComponents = _
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0)]
        simp⟩
  have h : K.1.IsUnlink := hproj.isUnlink_of_isAscending (ts := [])
    ⟨by simp, by simp, fun v => v.1.elim0⟩ List.Pairwise.nil
  rwa [Link.IsUnlink, hn] at h

end Canon.Knot
