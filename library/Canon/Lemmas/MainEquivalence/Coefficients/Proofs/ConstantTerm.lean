import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FibreProductBundles
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.StepCoefficient
import Canon.Lemmas.MainEquivalence.Coefficients.TowerAtlas

/-!
# Coefficients of constant terms

Let `P → M` be a homomorphism of groups with a section, for instance from a parabolic subgroup to
its Levi subgroup, and `B` the inverse image in `P` of a subgroup `B'` of `M`.  If the function on
the bundles for `B` comes from a function on the bundles for `B'`, the coefficient of a crystal
along the bundles for `B` is a coefficient, along those for `B'`, of its constant term: its integral
over the bundles for `P` with a given bundle for `M`.

## Main results

* `MainEquivalence.CoefficientDatum.exists_coefficient_iso_of_isPullback`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X B B' T P M G : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [GrpObj T] [GrpObj P]
  [GrpObj M] [GrpObj G] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ]
  [IsMonHom π] [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] [IsAffineHom P.hom]
  [Flat P.hom] [LocallyOfFinitePresentation P.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] (h : ρ ≫ τ = π) {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}

/-- **Coefficients of constant terms.** -/
theorem CoefficientDatum.exists_coefficient_iso_of_isPullback {a : B ⟶ P} {π₁ : P ⟶ M} {i : B' ⟶ M}
    {j₁ : P ⟶ G} [IsMonHom a] [IsMonHom π₁] [IsMonHom i] [IsMonHom j₁] (hj : a ≫ j₁ = j)
    (hP : IsPullback a ρ π₁ i) {σ : M ⟶ P} (hσ : σ ≫ π₁ = 𝟙 M) (D : CoefficientDatum π j L)
    [Algebra.Smooth k D.type.algebra] {b : BundlesOfType X π D.type}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b) {e : BundlesOfType X τ D.type}
    [Algebra.Smooth k e.right.algebra] (he : IsFreeAtlas (BundlesOfType.toAlgebra X τ D.type) e)
    {ψ : e.right.algebra} (hψ : ∀ E, D.function ((e.tower h).obj E) = E.hom.map ψ) :
    ∃ (p : BundlesOfType X π₁ ((inducedFunctor X i).obj e.right) ⥤ (squareRootGerbe L).obj)
      (κ : p ⋙ (squareRootGerbeProj L).toFunctor ≅
        StructuredArrow.proj _ _ ⋙ inducedFunctor X j₁)
      (E : BundlesOfType X π₁ ((inducedFunctor X i).obj e.right))
      (_ : Algebra.Smooth k (CoefficientDatum.untwisted _ p κ).type.algebra)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj
        ((CoefficientDatum.untwisted _ p κ).point.obj E))),
      IsFreeAtlas (BundlesOfType.toAlgebra X π₁ _) E ∧ Nonempty (D.coefficient b ≅
        (CoefficientDatum.untwisted _ p κ).coefficient E ⋙ exponentialTwist ψ ⋙
          directImage e.hom.map.hom) := by
  obtain ⟨E₀, m, n, x, hm, hE₀⟩ := hb.exists_tower h he
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj ((e.tower h).obj E₀))) :=
    (isFreeExtension_point (m := m) hm).smooth_of_smooth
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj ((D.step h e).point.obj E₀)) := this
  obtain ⟨i₁⟩ := nonempty_coefficient_iso_of_isFreeExtension m hm
  obtain ⟨i₂⟩ := D.nonempty_coefficient_tower_iso h (hψ E₀)
  obtain ⟨p, κ, hp⟩ := exists_untwisted_of_isPullback hj hP hσ (D.step h e).iso
  obtain ⟨E, t, t', hE, -, ⟨i₃⟩⟩ := hp E₀ hE₀
  exact ⟨p, κ, E, t, t', hE, ⟨i₁ ≪≫ i₂ ≪≫ Functor.isoWhiskerRight i₃ _⟩⟩

end MainEquivalence
