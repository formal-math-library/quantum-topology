import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Twist
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart

/-!
# The Picard group of the projective line has an element of infinite order

The class of `𝒪(1)` on the projective line has infinite order: a power of a homogeneous coordinate
is a section without zeros exactly on an affine chart, while a function on the projective line has
no zeros, or vanishes everywhere.

## Main results

* `StatementNotions.pow_mk_twist_ne_one`
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme (LineClass)

namespace StatementNotions

/-- No positive power of `𝒪(1)` on the projective line is trivial. -/
theorem pow_mk_twist_ne_one (k : Type) [Field k] (n : ℕ) :
    LineClass.mk _ (isInvertible_twist (projectiveSpaceChartData 1 k) 1) ^ (n + 1) ≠ 1 := by
  intro h
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  have hF := isField_of_universallyClosed k (projectiveLine k).hom
  let D := projectiveSpaceChartData 1 k
  have hL := isInvertible_twist D 1
  obtain ⟨h', hn⟩ := exists_mk_tensorPower_eq hL (n + 1)
  obtain ⟨φ⟩ := LineClass.mk_eq_one_iff.1 (hn.trans h)
  obtain ⟨x⟩ : Nonempty (projectiveLine k).left := inferInstance
  obtain ⟨j, hj⟩ := exists_mem_chart D x
  obtain ⟨s, hs⟩ := exists_nonvanishingLocus_eq_chart D 1 one_pos j
  let f : Γ((projectiveLine k).left, ⊤) := φ.hom.app ⊤ (powSection s (n + 1))
  have hf : (projectiveLine k).left.basicOpen f = D.chart j := by
    rw [← hs, ← nonvanishingLocus_powSection hL s n, ← nonvanishingLocus_map_iso φ]
    exact (nonvanishingLocus_structureModule f).symm
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Scheme.basicOpen_zero] at hf
    exact (hf ▸ hj : x ∈ (⊥ : (projectiveLine k).left.Opens))
  obtain ⟨g, hg⟩ := hF.mul_inv_cancel hf0
  have htop : D.chart j = ⊤ := hf.symm.trans
    (Scheme.basicOpen_of_isUnit _ (IsUnit.of_mul_eq_one g hg))
  have : IsAffine (⊤ : (projectiveLine k).left.Opens).toScheme := htop ▸ D.isAffineOpen_chart j
  exact projectiveLine.not_isAffine k (IsAffine.of_isIso (projectiveLine k).left.topIso.inv)

end StatementNotions
