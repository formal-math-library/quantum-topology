/-
Images of flat discs are polyhedra of bounded size.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Lemmas.NormalSurfaces.Crushing.FlatSurface

/-!
# Flat discs in space

A flat disc is the part of a tetrahedron in a plane, so a map of the tetrahedron into space with
boundedly many pieces takes the flat discs of numbers of at most `w` to a polyhedron of bounded
size.

## Main results

* `LowDimensionalTopology.Tower.isPolyhedronWith_image_flatBand`.
-/

open Set NormalSurfaces NormalSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The corners of the standard simplex span it. -/
theorem convexHull_range_single :
    convexHull ℝ (range fun i : Fin 4 => (Pi.single i 1 : Fin 4 → ℝ)) = stdSimplex ℝ (Fin 4) :=
  by
  rw [← convexHull_basis_eq_stdSimplex]
  congr 2
  funext i j
  simp [Pi.single_apply, eq_comm]

/-- The levels of the discs are affine. -/
theorem exists_discLevel_affine (k : Fin 7) :
    ∃ f : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ, ∀ y, discLevel x t k y = f y := by
  by_cases h : k.val < 4
  · exact ⟨(∑ b, (edgeGaps x t ⟨k.val, h⟩ b : ℝ) • LinearMap.proj b).toAffineMap,
      fun y => by simp [discLevel, h, cornerLevel, LinearMap.sum_apply, mul_comm]⟩
  · exact ⟨(∑ b, (if IsNearSide (⟨k.val - 4, by omega⟩ : Fin 3) b then
        -(x (t, b.castLE (by norm_num)) : ℝ) else x (t, b.castLE (by norm_num)) +
          x (t, ⟨k.val - 4 + 4, by omega⟩) + 1) • LinearMap.proj b).toAffineMap,
      fun y => by
        simp only [discLevel, h, squareLevel, dif_neg, not_false_iff, LinearMap.coe_toAffineMap,
          LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm]⟩

/-- **Flat discs in space.**  A map with `K` pieces, continuous on the flat discs of numbers of at
most `w` in a tetrahedron, takes them to a polyhedron of size
`7 * w * (6 * K ^ 2 + 128 * 200 ^ 12 + 2) ^ 12`. -/
theorem isPolyhedronWith_image_flatBand {K w : ℕ}
    (hw : ∀ k : Fin 7, x (t, k.castLE (by norm_num)) ≤ w)
    {g : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hg : HasPiecesOn K g (Subtype.val '' flatBand x t {0}))
    (hc : ContinuousOn g (Subtype.val '' flatBand x t {0})) :
    IsPolyhedronWith (7 * w * (6 * K ^ 2 + 128 * 200 ^ 12 + 2) ^ 12)
      (g '' (Subtype.val '' flatBand x t {0})) := by
  classical
  choose f hf using exists_discLevel_affine (x := x) (t := t)
  let S := Finset.univ.sigma fun k : Fin 7 => Finset.range (x (t, k.castLE (by norm_num)))
  have hband : Subtype.val '' flatBand x t {0} = ⋃ p ∈ S,
      convexHull ℝ (range fun i : Fin 4 => (Pi.single i 1 : Fin 4 → ℝ)) ∩
        {y | (f p.1 - AffineMap.const ℝ (Fin 4 → ℝ) ((p.2 : ℝ) + 1)) y = 0} := by
    ext y
    simp only [convexHull_range_single, mem_image, mem_iUnion₂, S, Finset.mem_sigma,
      Finset.mem_univ, true_and, Finset.mem_range, flatBand, mem_ofPred_eq, mem_singleton_iff,
      mem_inter_iff, AffineMap.coe_sub, Pi.sub_apply, AffineMap.const_apply, ← hf]
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨k, j, hj, he⟩, rfl⟩
      exact ⟨⟨k, j⟩, hj, hy, he⟩
    · rintro ⟨⟨k, j⟩, hj, hy, he⟩
      exact ⟨⟨y, hy⟩, ⟨k, j, hj, he⟩, rfl⟩
  rw [hband] at hg hc
  rw [hband, image_iUnion₂]
  refine (IsPolyhedronWith.biUnion_finset S fun p hp =>
    (hg.mono_set (fun y hy => mem_iUnion₂.2 ⟨p, hp, hy⟩)).isPolyhedronWith_image_slice _ _
      (hc.mono (fun y hy => mem_iUnion₂.2 ⟨p, hp, hy⟩))).mono (Nat.mul_le_mul_right _ ?_)
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ w fun k _ => by simpa using hw k).trans ?_
  simp

end LowDimensionalTopology.Tower
