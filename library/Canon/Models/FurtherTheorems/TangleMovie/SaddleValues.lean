/-
The parity of a saddle between two strands.
-/
import Canon.Models.FurtherTheorems.TangleMovie.SaddleMovie
import Canon.Models.FurtherTheorems.TangleMovie.Surface

/-!
# The parity of a saddle

The boundary of the saddle that turns two vertical strands into two arches is one circle.
-/

open Set

namespace FurtherTheorems.TangleMovie

/-- The strands and the arches have the same end points. -/
theorem saddle_ends : turnTangle.arc 0 0 = throughTangle.arc 0 0 ∧
    turnTangle.arc 0 1 = throughTangle.arc 1 1 ∧ turnTangle.arc 1 0 = throughTangle.arc 1 0 ∧
      turnTangle.arc 1 1 = throughTangle.arc 0 1 := by
  have h0 : ∀ {x z : ℝ → ℝ} (h : IsHalf x z) (i : Fin 2), (pairTangle h).arc i 0 = _ :=
    fun h i => endPoint_false h i
  have h1 : ∀ i : Fin 2, throughTangle.arc i 1 = _ := throughTangle_endPoint_true
  have h2 : ∀ i : Fin 2, turnTangle.arc i 1 = _ := turnTangle_endPoint_true
  refine ⟨(h0 _ 0).trans (h0 _ 0).symm, (h2 0).trans ?_, (h0 _ 1).trans (h0 _ 1).symm,
    (h2 1).trans ?_⟩
  · rw [h1]
    norm_num [halfTurn]
  · rw [h1]
    norm_num [halfTurn]

/-- The boundary of the saddle is connected. -/
theorem isPreconnected_boundary_saddle : IsPreconnected saddleCobordism.boundary := by
  let A (T : TangleB 2 0) (t : ℝ) (i : Fin 2) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
    (fun s => (T.arc i s, t)) '' Icc 0 1
  let V (p : ℝ × ℝ × ℝ) : Set ((ℝ × ℝ × ℝ) × ℝ) := (fun t : ℝ => (p, t)) '' Icc 0 1
  have hA : ∀ T t i, IsPreconnected (A T t i) := fun T t i => isPreconnected_Icc.image _
    ((T.arc_contDiff i).continuous.prodMk continuous_const).continuousOn
  have hV : ∀ p, IsPreconnected (V p) := fun p => isPreconnected_Icc.image _ (by fun_prop)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨e1, e2, e3, e4⟩ := saddle_ends
  have h1 := IsPreconnected.union (throughTangle.arc 0 0, (0 : ℝ))
    (show _ ∈ A throughTangle 0 0 from ⟨0, m0, rfl⟩)
    (show _ ∈ V (throughTangle.arc 0 0) from ⟨0, m0, rfl⟩) (hA _ _ _) (hV _)
  have h2 := IsPreconnected.union (throughTangle.arc 0 0, (1 : ℝ)) (Or.inr ⟨1, m1, rfl⟩)
    (show _ ∈ A turnTangle 1 0 from ⟨0, m0, congrArg (·, (1 : ℝ)) e1⟩) h1 (hA _ _ _)
  have h3 := IsPreconnected.union (throughTangle.arc 1 1, (1 : ℝ))
    (Or.inr ⟨1, m1, congrArg (·, (1 : ℝ)) e2⟩)
    (show _ ∈ V (throughTangle.arc 1 1) from ⟨1, m1, rfl⟩) h2 (hV _)
  have h4 := IsPreconnected.union (throughTangle.arc 1 1, (0 : ℝ)) (Or.inr ⟨0, m0, rfl⟩)
    (show _ ∈ A throughTangle 0 1 from ⟨1, m1, rfl⟩) h3 (hA _ _ _)
  have h5 := IsPreconnected.union (throughTangle.arc 1 0, (0 : ℝ)) (Or.inr ⟨0, m0, rfl⟩)
    (show _ ∈ V (throughTangle.arc 1 0) from ⟨0, m0, rfl⟩) h4 (hV _)
  have h6 := IsPreconnected.union (throughTangle.arc 1 0, (1 : ℝ)) (Or.inr ⟨1, m1, rfl⟩)
    (show _ ∈ A turnTangle 1 1 from ⟨0, m0, congrArg (·, (1 : ℝ)) e3⟩) h5 (hA _ _ _)
  have h7 := IsPreconnected.union (throughTangle.arc 0 1, (1 : ℝ))
    (Or.inr ⟨1, m1, congrArg (·, (1 : ℝ)) e4⟩)
    (show _ ∈ V (throughTangle.arc 0 1) from ⟨1, m1, rfl⟩) h6 (hV _)
  have hc : ∀ (T : TangleB 2 0) (t : ℝ) p, p.2 = t ∧ p.1 ∈ T.carrier ↔
      p ∈ A T t 0 ∨ p ∈ A T t 1 := by
    intro T t p
    simp only [TangleB.carrier, mem_union, mem_iUnion, IsEmpty.exists_iff, or_false,
      Fin.exists_fin_two, A]
    constructor
    · rintro ⟨rfl, ⟨s, hs, h⟩ | ⟨s, hs, h⟩⟩
      · exact Or.inl ⟨s, hs, Prod.ext h rfl⟩
      · exact Or.inr ⟨s, hs, Prod.ext h rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨rfl, Or.inl ⟨s, hs, rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨s, hs, rfl⟩⟩
  have hv : ∀ p q, p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 = q ↔ p ∈ V q := fun p q =>
    ⟨fun h => ⟨p.2, h.1, Prod.ext h.2.symm rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl⟩⟩
  convert h7 using 1
  ext p
  rw [saddleCobordism.mem_boundary_iff, hc, hc, Fin.exists_fin_two, and_or_left, and_or_left,
    and_or_left, hv, hv, hv, hv]
  simp only [mem_union]
  tauto

/-- The parity of the saddle is odd. -/
theorem parityShift_saddleCobordism : saddleCobordism.parityShift = 1 := by
  have h1 : PreconnectedSpace saddleCobordism.boundary :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_boundary_saddle
  have h2 : Nonempty saddleCobordism.boundary :=
    ⟨(throughTangle.arc 0 0, 0), saddleCobordism.mem_boundary_iff.2
      (Or.inr (Or.inr ⟨by simp, 0, Or.inl rfl⟩))⟩
  rw [TangleCobordism.parityShift, Nat.card_unique, Nat.cast_one, Nat.cast_ofNat]
  decide

end FurtherTheorems.TangleMovie
