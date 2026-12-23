import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.QuadDisc
import Canon.Published3.Topology.Quadrilateral

/-!
# Quadrilaterals with sides in pieces

The proofs use quadrilaterals in the plane whose sides are made of boundedly many affine pieces.

## Main result

* `Published3.Links.Quadrilateral.isQuad_iff`
-/

open LowDimensionalTopology.Tower LowDimensionalTopology.Tower.Plane
open scoped unitInterval

namespace Published3.Links.Quadrilateral

variable {K : ℕ} {Q : Fin 4 → ℝ → ℂ}

/-- **Quadrilaterals.** Four arcs are a quadrilateral for the proofs exactly when they have at most
`K` pieces each and are the sides of a quadrilateral. -/
theorem isQuad_iff : IsQuad K Q ↔ (∀ i, HasPiecesOn K (Q i) (Set.Icc 0 1)) ∧
    ∃ s : ∀ i, Path (Q i 0) (Q (i + 1) 0), (∀ i (t : I), s i t = Q i t) ∧ IsQuadrilateral s := by
  constructor
  · intro h
    refine ⟨h.pieces, fun i => ⟨⟨fun t => Q i t, (h.continuousOn i).domRestrict⟩, rfl, h.next i⟩,
      fun i t => rfl, ?_⟩
    rintro ⟨i, x⟩ (hx : x < 1) ⟨j, y⟩ (hy : y < 1) (hxy : Q i x = Q j y)
    by_cases hij : i = j
    · subst hij
      exact congrArg _ (Subtype.ext (h.injOn i x.2 y.2 hxy))
    · rcases h.meet i j hij x x.2 y y.2 hxy with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · exact absurd (Subtype.ext h1) hx.ne
      · exact absurd (Subtype.ext h1) hy.ne
  · rintro ⟨hK, s, hs, h⟩
    have hnext (i : Fin 4) : Q i 1 = Q (i + 1) 0 := (hs i 1).symm.trans (s i).target
    have key {i j : Fin 4} {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
        (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy : Q i x = Q j y) : i = j ∧ x = y := by
      have h1 := @h (i, ⟨x, hx⟩) (lt_of_le_of_ne hx.2 hx1) (j, ⟨y, hy⟩) (lt_of_le_of_ne hy.2 hy1)
        ((hs i ⟨x, hx⟩).trans (hxy.trans (hs j ⟨y, hy⟩).symm))
      exact ⟨congrArg Prod.fst h1, congrArg (fun z => (z.2 : ℝ)) h1⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨hK, fun i => ?_, fun i x hx y hy hxy => ?_, hnext, fun i j hij x hx y hy hxy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (s i).continuous.congr (hs i)
    · by_cases hx1 : x = 1 <;> by_cases hy1 : y = 1
      · rw [hx1, hy1]
      · rw [hx1, hnext] at hxy
        have h1 := (key h0 hy zero_ne_one hy1 hxy).1
        omega
      · rw [hy1, hnext] at hxy
        have h1 := (key hx h0 hx1 zero_ne_one hxy).1
        omega
      · exact (key hx hy hx1 hy1 hxy).2
    · by_cases hx1 : x = 1 <;> by_cases hy1 : y = 1
      · rw [hx1, hy1, hnext, hnext] at hxy
        have h1 := (key h0 h0 zero_ne_one zero_ne_one hxy).1
        omega
      · rw [hx1, hnext] at hxy
        have h1 := key h0 hy zero_ne_one hy1 hxy
        exact .inl ⟨h1.1.symm, hx1, h1.2.symm⟩
      · rw [hy1, hnext] at hxy
        have h1 := key hx h0 hx1 zero_ne_one hxy
        exact .inr ⟨h1.1, hy1, h1.2⟩
      · exact absurd (key hx hy hx1 hy1 hxy).1 hij

end Published3.Links.Quadrilateral
