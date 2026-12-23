import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LevelGluing
import Canon.Lemmas.StatementNotions.PLFields.TransverseCuts

/-!
# Transverse levels

All but finitely many levels of a piecewise-linear function on a compact manifold are transverse to
finitely many compact polyhedra.

## Main results

* `PLBlob.exists_finite_isTransverse_level`
-/

open Set Canon PLTopology
open scoped Manifold

namespace PLBlob

/-- All but finitely many levels of a piecewise-linear function on a compact manifold are transverse
to given compact polyhedra. -/
theorem exists_finite_isTransverse_level {k : ℕ} (W : Manifold k) {h : W → ℝ}
    (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h) {𝓢 : Set (Set (Fin W.ambientDim → ℝ))} (hS : 𝓢.Finite)
    (hS' : ∀ S ∈ 𝓢, Geometry.SimplicialComplex.IsCompactPolyhedron S) :
    ∃ T : Set ℝ, T.Finite ∧
      ∀ t ∉ T, IsTransverse W.carrier (Subtype.val '' {p | h p = t}) 𝓢 := by
  obtain ⟨H, hH⟩ := exists_extension fun x ↦ (⟨h x, mem_univ _⟩ : (univ : Set ℝ))
  have hHP : IsPiecewiseAffineOn H W.carrier := (isPL_iff_isPiecewiseAffineOn hH).1 hh
  replace hH (x : W) : H x = h x := hH x
  obtain ⟨T, hT, hreg⟩ := exists_finite_isGermIso_level
    (isCompactPolyhedron_of_isLocallyCube W.isCompact W.isLocallyCube) hHP hS hS'
  refine ⟨T, hT, ?_⟩
  rintro _ ht _ ⟨x, rfl, rfl⟩
  obtain ⟨u, hu, hu'⟩ := hreg x x.2 (hH x ▸ ht)
  have hlevel : Subtype.val '' {p | h p = h x} = {y ∈ W.carrier | H y = H x} := by
    ext y
    simp [← hH, and_comm]
  rw [hlevel]
  refine ⟨_, _, hu, ?_, hu'⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [hy.2]

end PLBlob
