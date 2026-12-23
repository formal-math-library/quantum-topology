import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.ReductionForms

/-!
# Reductions of bundles on two charts

A covector of the stack of bundles vanishes on the deformations of a reduction of the bundle to a
smooth subgroup if and only if its residue form on two charts vanishes on the tangent vectors of the
subgroup, in a frame of the reduction.

## Main results

* `SatakeTheory.CoarseFunctor.ChartFrames.form_eq_zero_of_reduction`
* `SatakeTheory.CoarseFunctor.ChartFrames.deformationValue_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor.ChartFrames

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : TwoChartCover X.hom} {R : CommAlgCat.{u} k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  [Algebra.Smooth k H'] {π : H →ₐc[k] H'}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  {g : Points k H (overlapAlg D R)} (s : ChartFrames D E g)
  {η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E)}
  {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme R)}
  (z : TorsorMapAlong π Z E) {ρ : (chartCover D R).disc ⟶ Z.tot}
  (hρ : ρ ≫ Z.proj = (chartCover D R).discι) (hs : s.frame₁ = ρ ≫ z.hom)

include hρ hs

/-- A covector that vanishes on some deformation of the bundle for every deformation of the
reduction has a residue form that vanishes on the subgroup. -/
theorem form_eq_zero_of_reduction
    (h : ∀ {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
      (m : MapOver (X ◁ testHom (dualπ R)) Z W),
      ∃ (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R)))
        (w : TorsorMapAlong π W N) (n : MapOver (X ◁ testHom (dualπ R)) E N),
        z.hom ≫ n.hom = m.hom ≫ w.hom ∧ deformationValue η n = 0)
    {v : tangentSpace k H (overlapAlg D R)} {v' : tangentSpace k H' (overlapAlg D R)}
    (hv : ∀ a, v.1 a = v'.1 (π a)) : s.form η v = 0 := by
  obtain ⟨W, m, α, ρ', hα, hρ', hρm, hw⟩ := DiscCover.exists_deformation_loop
    (C := chartCover D R) (overlapConst D R) (chartCover_puncι_snd D R) hρ v'
  obtain ⟨N, w, n, hn, h0⟩ := h m
  exact (DiscCover.deformationValue_eq_residueForm_of_loop (C := chartCover D R)
    (overlapConst D R) (chartCover_puncι_snd D R) η z w m n hn hρ s.frame₁_proj hs α hα hρ' hρm hw
    hv).symm.trans h0

/-- **A covector whose residue form vanishes on a subgroup** vanishes on the deformations of the
reduction. -/
theorem deformationValue_eq_zero
    (h : ∀ (v : tangentSpace k H (overlapAlg D R)) (v' : tangentSpace k H' (overlapAlg D R)),
      (∀ a, v.1 a = v'.1 (π a)) → s.form η v = 0)
    {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ R)) Z W)
    (n : MapOver (X ◁ testHom (dualπ R)) E N) (hn : z.hom ≫ n.hom = m.hom ≫ w.hom) :
    deformationValue η n = 0 := by
  have : IsAffine (chartCover D R).off.left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (chartCover D R).disc.left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨v, v', hv, h0⟩ := DiscCover.exists_deformationValue_eq_residueForm (C := chartCover D R)
    (overlapConst D R) (inferInstanceAs (IsIso (𝟙 (testScheme _)))) (chartCover_puncι_snd D R) η z
    w m n hn hρ s.frame₁_proj hs
  exact h0.trans (h v v' hv)

end SatakeTheory.CoarseFunctor.ChartFrames

end
