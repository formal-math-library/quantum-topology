/-
A teardrop clasped with an arc is not a trivial arc.
-/
import Canon.Skein.Muller
import Canon.Lemmas.Skein.ClaspedPair
import Canon.Lemmas.Skein.ClaspNoDisc

/-!
# A teardrop clasped with an arc is not a trivial arc

In the half-plane with the three marked boundary points `(0, 0)`, `(0, -1)` and `(0, 9)`, the
tangle `Skein.ClaspedTeardrop.pair` of the teardrop at `(0, 0)` and of the clasping arc from
`(0, -1)` to `(0, 9)` is not the union of the clasping arc and a trivial arc, although the
teardrop has its two ends over one marked point and the vertical line over that point does not
meet the clasping arc: every disc bounded by the teardrop and a vertical segment over the marked
point meets the clasping arc (`Skein.ClaspNoDisc.exists_mem_claspArc`).

## Main statement

* `Skein.ClaspedTeardrop.not_isContractibleArcUnion`: the tangle is not the union of the
  clasping arc and a trivial arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.ClaspedTeardrop

/-! ### The teardrop is not a trivial arc -/

/-- **A clasped teardrop is not a trivial arc.**  The tangle of the teardrop and the clasping
arc is not the union of the clasping arc and a trivial arc, although the two ends of the
teardrop lie over one marked point and the vertical segment between them does not meet the
clasping arc. -/
theorem not_isContractibleArcUnion : ¬arc.IsContractibleArcUnion pair := by
  rintro ⟨n, m, c, a, σ, j, D, hca, hT', hT, hD, htop, hside, -, hdisj⟩
  have hpair : bandSystemSet c a = band 0 '' bandRect ∪ band 1 '' bandRect := by
    have h1 : bandSystemSet (fun i : Fin 0 => i.elim0) band = bandSystemSet c a :=
      congrArg Prod.fst hT'
    rw [← h1]
    ext x
    simp only [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion,
      Fin.exists_fin_two, mem_union]
  have harc : band 1 '' bandRect = bandSystemSet c a \ a j '' bandRect := by
    have h1 : arc.1.1 = bandSystemSet c a \ a j '' bandRect := congrArg Prod.fst hT
    rw [← h1]
    exact (arcTangle_bands isTangleParam_band_one () ()).symm
  have hdis : ∀ x, x ∈ band 0 '' bandRect → x ∉ band 1 '' bandRect := by
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact zero_ne_one (isTangleParam_band.1.2.2.2.1 1 0 p' hp' p hp e).1.symm
  -- the removed band is the teardrop band
  have himg : a j '' bandRect = band 0 '' bandRect := by
    ext x
    constructor
    · intro hx
      have h1 : x ∈ bandSystemSet c a := by
        obtain ⟨p, hp, rfl⟩ := hx
        exact HalfPlaneBand.arc_mem_bandSystemSet c a j hp
      rw [hpair] at h1
      rcases h1 with h1 | h1
      · exact h1
      · rw [harc] at h1
        exact absurd hx h1.2
    · intro hx
      by_contra hx'
      refine hdis x hx ?_
      rw [harc]
      exact ⟨by rw [hpair]; exact Or.inl hx, hx'⟩
  have himg' : a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, p.1.val 0 = t * (1 - t) ∧
        p.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ p.2 = t + 1 / 4 * s} := by
    ext x
    exact himg ▸ mem_image_band_zero x
  have hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ((a j p).1.val 0 = 0 ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro p hp
    rw [← hca.1.2.2.2.2.1 j p hp, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => ⟨(Manifold.mem_boundary_euclideanHalfSpace_iff _).2 h, mem_univ _⟩,
      fun h => (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 h.1⟩
  obtain ⟨p, hp, τ, hτ, e0, e1, e2⟩ := ClaspNoDisc.exists_mem_claspArc
    (fun x hx => connectedComponentIn_marks hx) (hca.1.2.1 j).continuousOn himg' hbd hD htop
    hside
  refine Set.disjoint_left.1 hdisj ⟨p, hp, rfl⟩ ?_
  rw [arc_fst]
  exact ⟨τ, hτ, 0, ⟨by norm_num, by norm_num⟩, e0, e1, by rw [e2]; ring⟩

end Skein.ClaspedTeardrop
