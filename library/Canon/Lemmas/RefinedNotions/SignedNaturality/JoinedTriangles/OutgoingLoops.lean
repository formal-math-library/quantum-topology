/-
A loop of discs at the third corner of a triangle, moved to the first two corners.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.SidedTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns

/-!
# Loops at the outgoing corner

In a triple of families two of which span the same windings, the second one among them, a class of
discs from the third corner of a triangle to itself is spliced with the triangle.  The result is
also the triangle spliced with a loop at its first corner and one at its second.  The loop at the
second corner goes along the circles of the third family as the given one does, and then two
triangles with one edge along that family are left; the reflection of the disc makes it the edge
along the second family.

## Main results

* `RefinedNotions.SignedNaturality.exists_spliceThird_eq`: the loops at the first two corners.
-/

open Complex Set Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open FloerAnalysis Bruschlinsky FurtherProofs.FloerNaturality
open scoped ComplexConjugate

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {m : ℕ} {D : MultiDiagram m} {i j l : Fin m} {x : D.Generator i j} {y : D.Generator j l}
  {v : D.Generator i l}

/-- **A loop at the third corner moved to the first two**, when the second family spans the same
windings as one of the others. -/
theorem exists_spliceThird_eq (hk : D.k = 1) (hil : i ≠ l) (hjl : j ≠ l)
    (h : windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)) ∨
      windingSpan (range (range ∘ D.curve i)) = windingSpan (range (range ∘ D.curve j)))
    (ψ : D.TriClass x y v) (φ : D.DiscClass v v) : ∃ (φ₁ : D.DiscClass x x) (φ₂ : D.DiscClass y y),
      spliceThird ψ φ = spliceFirst φ₁ (spliceSecond φ₂ ψ) := by
  have ha := D.isCurveFamily_curve
  have he := fun i k => (D.curve_isSmoothEmbedding i k).isEmbedding
  have hd : 2 ≤ D.d ∨ D.d = 1 ∧ D.genus ≤ 1 := by
    have := D.d_add_one
    have := D.d_pos
    omega
  obtain ⟨p, hp⟩ := exists_isDomain φ
  obtain ⟨n, q, hn, hq⟩ := exists_hasTurns (ha i) (ha l) hp
  obtain ⟨φ₂, hφ⟩ : ∃ φ₂ : D.DiscClass y y, ∀ r, IsDomain (range ∘ D.curve j)
      (range ∘ D.curve l) φ₂ r → HasTurns (D.curve l) (D.curve j) r q := by
    rcases h with h | h
    · exact FloerTheory.TriangleEdges.exists_loop_jumps_second D.isOfType hd (ha j) (ha l) (he j)
        (he l) y.2 h q
    · obtain ⟨n', hn'⟩ := FloerTheory.TriangleEdges.exists_combination_of_windingSpan_le
        (a := fun k => ⟨D.curve i k, (ha i).continuous k⟩)
        (b := fun k => ⟨D.curve j k, (ha j).continuous k⟩) (he i) (he j) h.le n
      obtain ⟨φ₂, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination D.isOfType hd (ha j)
        (ha l) y.2 (p := -n') (q := q) fun u => by
          have h₁ := hn' u
          have h₂ := LinearMap.congr_fun (hn.circleSum_add_eq_zero (ha i) (ha l)
            (D.transverse i l hil) (fun w hw => hp.eventually_eq (ha i) (ha l) hw) hq) (cls u)
          simp only [LinearMap.add_apply, FloerTheory.AbsoluteGrading.circleSum_cls,
            LinearMap.zero_apply] at h₂
          simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
          linarith
      exact ⟨φ₂, fun r hr => (hφ r hr).2⟩
  obtain ⟨r, hr⟩ := exists_isDomain φ₂
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  have h₂ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (spliceSecond φ₂ ψ)
      (r + f) := fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i)
    (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
    ((hr w (by simpa [offCurves, curveUnion, -mem_range] using ⟨h₂, h₃⟩) _).2 rfl) (hf w h₁ h₂ h₃)
  have h₃ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (spliceThird ψ φ)
      (f + p) := fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceThird (a := range ∘ D.curve i)
    (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃ (hf w h₁ h₂ h₃)
    ((hp w (by simpa [offCurves, curveUnion, -mem_range] using ⟨h₁, h₃⟩) _).2 rfl)
  obtain ⟨φ₁, hφ₁⟩ := exists_eq_spliceFirst_of_hasJump (ha i) (ha j) (ha l) h₂ h₃ fun k => by
    obtain ⟨t, hti, htj⟩ := HS.exists_angle_notMem_two (ha i) (ha l) (ha j)
      (D.transverse l i hil.symm) (D.transverse l j hjl.symm) k
    obtain ⟨s, hs⟩ := HS.exists_hasJump_third (ha i) (ha j) (ha l) hf hti htj
    exact ⟨t, s + q k, hti, htj, hs.add (hq k t hti),
      add_comm (q k) s ▸ (hφ r hr k t htj).add hs⟩
  exact ⟨φ₁, φ₂, hφ₁⟩

end RefinedNotions.SignedNaturality
