import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.MainEquivalence.Hecke.PointCharts
import Canon.Lemmas.SatakeTheory.PointWindow.LoopCover

/-!
# Points of the affine Grassmannian are loops smooth locally

A torsor on the disc with a section off the point has a section on the disc after a smooth covering
of the parameters.  So every point of the affine Grassmannian is there the class of a loop.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_smooth_loopClass`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture allPunctured)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

include hV hs in
/-- **Every point of the affine Grassmannian is the class of a loop smooth locally.** -/
theorem exists_smooth_loopClass {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (c : (torsorGrassmannian (hopfGroup k H)).obj R) :
    ∃ (S : CommAlgCat.{u} k) (φ : R ⟶ S), φ.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap φ.hom.toRingHom) ∧
        ∃ g, loopTorsorClass k H S g = (torsorGrassmannian (hopfGroup k H)).map φ c := by
  have hD : IsDiscIn V (pointDisc x) := isDiscIn_pointDisc hx
  obtain ⟨c, rfl⟩ := (bijective_seriesClass hV hs hD).2 c
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨S, φ, hφ, hφ', h⟩ :=
    LanglandsTheory.exists_section_after_smooth_cover (pointDisc x) rfl a.torsor
  obtain ⟨t, ht⟩ := h (pointDisc (testHom φ ≫ x)) (PointSection.discMap φ rfl) rfl (𝟙 S)
    (Category.comp_id φ)
  have hE : IsDiscIn V (pointDisc (testHom φ ≫ x)) :=
    isDiscIn_pointDisc fun _ _ => hx trivial
  have hn := seriesOn_naturality hV hs hD hE (PointSection.discMap φ rfl)
  let b := a.pullback (discOverMap φ ≫ seriesOn hV hs hD)
    (puncturedDiscOverMap φ ≫ seriesOff hV hs hD) (j' := puncturedDiscInclusion k S) (by
      rw [Category.assoc, seriesOff_comp, ← Category.assoc, puncturedDiscOverMap_comp,
        Category.assoc])
  have hb : (torsorGrassmannian (hopfGroup k H)).map φ (seriesClass hV hs hD a.toClass) =
      b.toClass :=
    TrivialisedTorsor.Class.pullback_pullback a.toClass (seriesOn hV hs hD) (seriesOff hV hs hD)
      (seriesOff_comp hV hs hD) (discOverMap φ) (puncturedDiscOverMap φ)
      (puncturedDiscOverMap_comp φ)
  refine ⟨S, φ, hφ, hφ', hb ▸ OneLabel.exists_loopTorsorClass_of_section b
    ((a.torsor.isPullback_pullbackFst _).lift (seriesOn hV hs hE ≫ t) (𝟙 _) ?_)
    ((a.torsor.isPullback_pullbackFst _).lift_snd _ _ _)⟩
  rw [Category.assoc, ht, Category.id_comp]
  exact hn

end SatakeTheory.MainEquivalence

end
