import Canon.Other.Proofs.Lemmas.Manifold.Square.Cut

/-!
# The triangulations of the two triangles of a square

The sides of the two triangles glued to the square along its diagonal go onto the five edges of
the triangulated square, so the triangulations assemble to it.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.SmoothDisc

/-- The edge of the square under each side of each triangle. -/
def squareEdgeMap : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 3, 4]]

lemma halfMap_bottom (k : Fin 2) {z : SmoothDisc} (h : z.val 0 ^ 2 + z.val 1 ^ 2 = 1)
    (hy : z.val 1 ≤ 0) : (halfMap k z).val = planePoint (halfSign k * z.val 0) 0 := by
  rw [val_halfMap, halfPath, show 1 - z.val 0 ^ 2 = z.val 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs,
    abs_of_nonpos hy]
  simp

lemma halfMap_top (k : Fin 2) {z : SmoothDisc} (h : z.val 0 ^ 2 + z.val 1 ^ 2 = 1)
    (hy : 0 ≤ z.val 1) :
    (halfMap k z).val = planePoint (halfSign k * z.val 0) (halfSign k * z.val 1) := by
  rw [val_halfMap, halfPath, show 1 - z.val 0 ^ 2 = z.val 1 ^ 2 by linarith, Real.sqrt_sq hy]
  simp

lemma image_triangleSide (k : Fin 2) (s : Fin 3) :
    halfMap k '' triangleSide s = squareSide (squareEdgeMap k s) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    fin_cases k <;> fin_cases s <;> simp [triangleSide] at hz <;>
      simp [squareEdgeMap, squareSide] <;>
      first
        | (rw [halfMap_bottom _ hz.1 hz.2.le]
           have hx := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (z.val 0)).1
            (by nlinarith [mul_pos_of_neg_of_neg hz.2 hz.2]))
           simp [halfSign]
           constructor <;> linarith [hx.1, hx.2])
        | (rw [halfMap_top _ hz.1 hz.2.2.le]
           simp [halfSign]
           exact ⟨hz.1, hz.2.1, hz.2.2⟩)
  · intro hw
    have hex : ∃ z, halfMap k z = w := exists_halfMap_eq w k (by
      fin_cases k <;> fin_cases s <;> simp [squareEdgeMap, squareSide] at hw <;>
        simp [halfSign] <;> linarith [hw.1, hw.2.1, hw.2.2])
    obtain ⟨z, rfl⟩ := hex
    refine ⟨z, ?_, rfl⟩
    have h₀ := halfMap_zero_coord k z
    have h₁ := halfMap_one_coord k z
    obtain ⟨hl, hu⟩ := height_mem z
    have hz := z.sq_add_sq_le
    have hr : √(1 - z.val 0 ^ 2) ^ 2 = 1 - z.val 0 ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg (z.val 1)])
    fin_cases k <;> fin_cases s <;> simp [squareEdgeMap, squareSide] at hw <;>
      simp [halfSign] at h₀ h₁ <;> simp [triangleSide] <;>
      refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩
    all_goals nlinarith [hw.1, hw.2.1, hw.2.2]

lemma projImage_triangleSide (k : Fin 2) (s : Fin 3) :
    squareGluing.projImage k (triangleEdge s).inner = squareSide (squareEdgeMap k s) := by
  rw [← image_triangleSide, inner_triangleEdge]
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.1, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (inner_triangleEdge s).symm.subset hz
    exact ⟨⟨_, (triangleEdge s).notMem_marked t ht⟩, hz, rfl⟩

/-- The two triangles assemble to the square cut by the glued diagonal. -/
lemma squareGluing_isCompatible : squareGluing.IsCompatible squareTriangulation
    (fun _ => triangleTriangulation) squareEdgeMap :=
  ⟨fun k e => (projImage_triangleSide k e).trans (inner_squareEdge _).symm,
    (show ∀ i : Fin 5, ∃ k e, squareEdgeMap k e = i by decide), fun _ => ⟨(0 : Fin 5), rfl⟩⟩

end Canon.SmoothDisc

end
