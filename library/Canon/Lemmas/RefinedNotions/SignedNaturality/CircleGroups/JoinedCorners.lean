/-
Lemmas only: the `Spin^c` structures at the corners of triangles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionTriangle
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist

/-!
# Joined corners of triangles

Let two of three families of circles have one span of windings, as families have that isotopies and
handleslides join.  If the corners of two triangles between these two families are joined by a disc,
then either both other pairs of corners are joined by discs or neither is.

## Main results

* `RefinedNotions.SignedNaturality.joinedPoints_iff_upper`,
  `RefinedNotions.SignedNaturality.joinedPoints_iff_lower`: joined corners.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.HS

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} (hk : D.k = 1) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l)
  (hil : i ≠ l)

include hk hij hjl hil

section Upper

variable (hspan : windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)))
  {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l}

include hspan

/-- Last corners of triangles with the same other corners are joined. -/
theorem joinedPoints_last (ψ : D.TriClass x y v) (ψ' : D.TriClass x y v') :
    joinedPoints (D.curve i) (D.curve l) v v' := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities ψ'
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  obtain ⟨μ', hμ', -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ'
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc (Duality.crosses_symm hab) hbc k
  choose n hn using fun k => exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose n' hn' using fun k => exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  obtain ⟨π, hπ⟩ := FloerTheory.TriangleEdges.exists_loop_jumps_first D.isOfType
    (by have := D.d_add_one; have := D.d_pos; omega) hb hc
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) y.2 hspan fun k => n' k - n k
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  obtain ⟨φ, -⟩ := exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2 y.2.1 y.2.2
    v.2.1 v.2.2 v'.2.1 v'.2.2 (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hμ)
    hμ' (f₀ := fun w => e w + f w) (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃
      ((he w (fun h => h.elim (fun h => (mem_iUnion.1 h).elim h₂) fun h =>
        (mem_iUnion.1 h).elim h₃) _).2 rfl) (hf w h₁ h₂ h₃)) hf' fun k => by
      refine ⟨t k, n' k, hta k, htc k, hn' k, ?_⟩
      filter_upwards [hπ e he k (t k) (htc k), hn k] with η h₁ h₂
      omega
  exact ⟨φ⟩

/-- First corners of triangles with the same other corners are joined. -/
theorem joinedPoints_first (ψ : D.TriClass x y v) (ψ' : D.TriClass x' y v) :
    joinedPoints (D.curve i) (D.curve j) x x' := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := exists_isTriangleMultiplicities ψ'
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  obtain ⟨μ', hμ', -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ'
  choose t hta htb using fun k => exists_angle_notMem_two ha hc hb (Duality.crosses_symm hac)
    (Duality.crosses_symm hbc) k
  choose n hn using fun k => exists_hasJump_third ha hb hc hf (hta k) (htb k)
  choose n' hn' using fun k => exists_hasJump_third ha hb hc hf' (hta k) (htb k)
  obtain ⟨π, hπ⟩ := FloerTheory.TriangleEdges.exists_loop_jumps_second D.isOfType
    (by have := D.d_add_one; have := D.d_pos; omega) hb hc
    (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) y.2 hspan fun k => n k - n' k
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hb hc hbc π
  obtain ⟨φ, -⟩ := exists_class_difference_third ha hb hc hab hbc hac x.2.1 x.2.2 x'.2.1 x'.2.2
    y.2.1 y.2.2 v.2.1 v.2.2 (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hμ') hμ
    (f₀ := fun w => e w + f' w) (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃
      ((he w (fun h => h.elim (fun h => (mem_iUnion.1 h).elim h₂) fun h =>
        (mem_iUnion.1 h).elim h₃) _).2 rfl) (hf' w h₁ h₂ h₃)) hf fun k => by
      refine ⟨t k, n k, hta k, htb k, hn k, ?_⟩
      filter_upwards [hπ e he k (t k) (htb k), hn' k] with η h₁ h₂
      omega
  exact ⟨φ⟩

/-- **Joined corners** of a change of the upper circles. -/
theorem joinedPoints_iff_upper (h : joinedPoints (D.curve j) (D.curve l) y y')
    (ψ : D.TriClass x y v) (ψ' : D.TriClass x' y' v') :
    joinedPoints (D.curve i) (D.curve j) x x' ↔ joinedPoints (D.curve i) (D.curve l) v v' := by
  obtain ⟨β⟩ := h
  exact ⟨fun ⟨α⟩ => joinedPoints_last hk hij hjl hil hspan ψ (spliceFirst α (spliceSecond β ψ')),
    fun ⟨γ⟩ => joinedPoints_first hk hij hjl hil hspan (spliceThird ψ γ) (spliceSecond β ψ')⟩

end Upper

omit hk hij hjl hil in
/-- Joined points for the two families in the other order. -/
theorem joinedPoints_swap (x x' : D.Generator i j) :
    joinedPoints (D.curve j) (D.curve i) ⟨x.1, x.2.2, x.2.1⟩ ⟨x'.1, x'.2.2, x'.2.1⟩ ↔
      joinedPoints (D.curve i) (D.curve j) x x' :=
  ⟨fun ⟨φ⟩ => (joinedPoints _ _).symm ⟨Duality.classEquiv φ⟩,
    fun h => (joinedPoints _ _).symm ⟨Duality.classEquiv h.some⟩⟩

/-- **Joined corners** of a change of the lower circles. -/
theorem joinedPoints_iff_lower
    (hspan : windingSpan (range (range ∘ D.curve i)) = windingSpan (range (range ∘ D.curve j)))
    {x x' : D.Generator i j} {y y' : D.Generator j l} {v v' : D.Generator i l}
    (h : joinedPoints (D.curve i) (D.curve j) x x') (ψ : D.TriClass x y v)
    (ψ' : D.TriClass x' y' v') :
    joinedPoints (D.curve j) (D.curve l) y y' ↔ joinedPoints (D.curve i) (D.curve l) v v' :=
  ((joinedPoints_swap v v').symm.trans ((joinedPoints_iff_upper hk hil.symm hij hjl.symm hspan h
    (x := ⟨v.1, v.2.2, v.2.1⟩) (x' := ⟨v'.1, v'.2.2, v'.2.1⟩) (v := ⟨y.1, y.2.2, y.2.1⟩)
    (v' := ⟨y'.1, y'.2.2, y'.2.1⟩) (rotateClass ψ) (rotateClass ψ')).trans
      (joinedPoints_swap y y'))).symm

end RefinedNotions.SignedNaturality
