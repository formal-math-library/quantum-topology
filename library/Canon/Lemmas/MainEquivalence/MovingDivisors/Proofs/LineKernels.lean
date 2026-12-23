import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoefficientOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LineProducts

/-!
# Coefficients of products with kernels that are lines at a pair

A kernel on pairs of bundles over an affine scheme `S`, with a square root of a line, may come from
an invertible sheaf on `S` at the pairs of the bundles of a type.  The coefficients of products with
the kernel at these pairs are then the coefficients for this type, times the invertible sheaf.

## Main result

* `MainEquivalence.nonempty_kernel_iso_coefficientOver`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (inducedFunctor)
open SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : P ⟶ hopfGroup k H} [IsMonHom j] {V : BunPoint X M}
  {S : CommAlgCat.{u} k}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- **Coefficients of products with a kernel that is a line at a pair.** -/
theorem nonempty_kernel_iso_coefficientOver
    {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
    (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
    [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k S]
    -- a kernel that is a line at a pair
    {T B : ClassicalPrestack k}
    {τ₁ : (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ B.toBasedCategory}
    {τ₂ : T.toBasedCategory ⥤ᵇ B.toBasedCategory} {σ : (fiberProduct τ₁ τ₂).obj}
    [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj σ)]
    {b : (affineBase ((fiberProduct τ₁ τ₂).p.obj σ)).toBasedCategory ⥤ᵇ
      (affineBase S).toBasedCategory}
    {Λ Λ' : sheafColours (affineBase S).deRham} (h : Λ ⊗ Λ' ≅ 𝟙_ _)
    {K : sheafColours (fiberProduct τ₁ τ₂).deRham}
    (e : (colourPullback (deRhamMap (pointsTo σ))).obj K ≅ (colourPullback (deRhamMap b)).obj Λ)
    (f : S ⟶ V.algebra) (ψ : ∀ E : BundlesOfType X π V, E.right.algebra) {E : BundlesOfType X π V}
    [hE : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj E.right))]
    (q : rootOfType i f E ≅ σ.fst) {g : S ⟶ (fiberProduct τ₁ τ₂).p.obj σ} (hb : affineMap b = g)
    (hg : rootMapOfType i f E ≫ (squareRootGerbe (lineOver L S)).p.map q.hom = g) :
    Nonempty ((colourPullback (deRhamMap (fiberProductFst τ₁ τ₂)) ⋙ tensorRight K) ⋙
        colourCoefficient σ g
          ((squareRootGerbe (lineOver L S)).p.map q.hom ((i.inv.app E.right).map (ψ E))) ⋙
            (colourComplex (basePoint S)).inv ≅
      (coefficientOver i f ψ E ⋙ (colourComplex (basePoint S)).inv) ⋙ tensorRight Λ) := by
  have hE' : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj (rootOfType i f E)) := hE
  subst hb
  obtain ⟨e₁⟩ := nonempty_tensorRight_colourCoefficient_iso σ
    ((squareRootGerbe (lineOver L S)).p.map q.hom ((i.inv.app E.right).map (ψ E))) h e
  obtain ⟨e₂⟩ := nonempty_colourPullback_colourCoefficient_iso (fiberProductFst τ₁ τ₂) q.hom
    (φ := (squareRootGerbe (lineOver L S)).p.map q.hom) (hφ := IsHomLift.map _ q.hom)
    (CommAlgCat.algEquivOfIso ((squareRootGerbe (lineOver L S)).p.mapIso q)).bijective hg
    (ψ := (i.inv.app E.right).map (ψ E)) rfl
  let A := colourPullback (deRhamMap (fiberProductFst τ₁ τ₂))
  let I := (colourComplex (basePoint S)).inv
  exact ⟨Functor.associator A (tensorRight K) _ ≪≫ Functor.isoWhiskerLeft A e₁ ≪≫
    (Functor.associator A _ (tensorRight Λ)).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator A _ I).symm ≪≫ Functor.isoWhiskerRight e₂ I) _⟩

end MainEquivalence

end
