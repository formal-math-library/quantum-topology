import Canon.Lemmas.MainEquivalence.Hecke.PointDisc
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate

/-!
# Sections of bundles on discs near a point of the base

Smooth locally on its base, a bundle on a curve has a section on the disc at a point that moves with
the base, and the point stays in an affine open part of the curve with a coordinate.

## Main result

* `SatakeTheory.MainEquivalence.PointSection.exists_near`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Near every point of its base, after a smooth change of it, a bundle has a section on the disc at
a moving point, which lies in an affine open part of the curve with a coordinate. -/
theorem PointSection.exists_near (P : BunPoint X (hopfGroup k H)) (x : testScheme P.algebra ⟶ X)
    (p : PrimeSpectrum P.algebra) :
    ∃ (Q : BunPoint X (hopfGroup k H)) (m : P ⟶ Q), m.map.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap m.map.hom.toRingHom) ∧
      Nonempty (PointSection Q (testHom m.map ≫ x)) ∧ ∃ (U : X.left.Opens) (s : Γ(X.left, U)),
        IsAffineOpen U ∧ IsCoordinate X.hom s ∧ ⊤ ≤ (testHom m.map ≫ x).left ⁻¹ᵁ U := by
  obtain ⟨Q, m, hm, hm', ⟨σ⟩⟩ := PointSection.exists_of_smooth P x
  obtain ⟨q, rfl⟩ := hm' p
  let x₁ : testScheme Q.algebra ⟶ X := testHom m.map ≫ x
  obtain ⟨U, hq, hU, s, hs⟩ := exists_isCoordinate X.hom (x₁.left q)
  obtain ⟨r, hr, hr'⟩ : ∃ r : Q.algebra, q ∈ PrimeSpectrum.basicOpen r ∧
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Q.algebra)) ⊆ (x₁.left ⁻¹ᵁ U).1 := by
    obtain ⟨_, ⟨r, rfl⟩, h⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show q ∈ (x₁.left ⁻¹ᵁ U).1 from hq) (x₁.left ⁻¹ᵁ U).2
    exact ⟨r, h⟩
  let l : Q.algebra ⟶ CommAlgCat.of k (Localization.Away r) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.algebra (Localization.Away r))
  have hl : l.hom.toRingHom.Smooth := RingHom.smooth_algebraMap.2 (.of_isLocalization_Away r)
  obtain ⟨q', rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hr
  let n : Q ⟶ ⟨_, Q.torsor.pullback (X ◁ testHom l)⟩ := { map := l, torsor := .ofPullback _ _ }
  have hx : testHom (m ≫ n).map ≫ x = testHom l ≫ x₁ :=
    (congrArg (· ≫ x) ((algSpec (CommRingCat.of k)).map_comp l.op m.map.op)).trans
      (Category.assoc _ _ _)
  refine ⟨_, m ≫ n, hm.comp hl, ⟨q', rfl⟩, ⟨σ.map n hx⟩, U, s, hU, hs, fun a _ => ?_⟩
  have h : (testHom (m ≫ n).map ≫ x).left a ∈ U := by
    rw [hx]
    exact hr' ((PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨a, rfl⟩)
  exact h

end SatakeTheory.MainEquivalence

end
