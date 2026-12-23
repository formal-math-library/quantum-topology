import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.MainEquivalence.Reducible.TypeDegree
import Canon.Lemmas.MainEquivalence.VacuumCharacter.RhoDegrees
import Canon.MainEquivalence.ConstantType

/-!
# Degrees of the bundles that a section of a line gives

Let the push of a bundle for the torus along a section of a line of degree `n` be `ρ(ω)`. The
bundles for a Borel subgroup that have this type are reductions of degree `deg ρ(ω) - n μ`.

## Main result

* `MainEquivalence.TypePush.hasBorelDegree`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open HopfAlgebra.BorelTorus LanglandsTheory.BunPicard LanglandsStatement TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace MainEquivalence

/-- **The degrees of the bundles that a section of a line gives**: `V'` is an inverse image of the
type `V` of a section of a line of degree `n`. -/
theorem TypePush.hasBorelDegree {k H H' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {P : BorelTorus k H Λ} {θ : X.left.Modules}
    {F : SchemeTorsor P.torusGroup X} (hF : IsRhoTorsor P θ F) {g : ℤ}
    (hθ : θ.HasLineDegree X.hom g) {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    {μ : Λ →+ ℤ} (hμ : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k μ))
    {V V' : BunPoint X P.torusGroup} (t : TypePush c' V (constantType F)) {n : ℕ}
    (hn : HasFibreDegree t.line.characterLine n) (m : V ⟶ V') (hH' : IsReductive k H')
    {P' : BorelTorus k H' Λ} {r : AddMonoidAlgebra k Λ →ₐc[k] H' ⧸ P'.borel}
    (hr : ∀ f, P'.productHom (r f) = f ⊗ₜ[k] 1) (E : BundlesOfType X (groupMap r) V') :
    HasBorelDegree P' ((inducedFunctor X P'.borelInclusion).obj E.right)
      (g • ∑ᶠ l ∈ P.positiveCoroots, (l : Λ →+ ℤ) - n • μ) := by
  refine hasBorelDegree_of_type hH' hr (fun χ => hasFibreDegree_of_mapOver m.torsor ?_) E
  have h := hasFibreDegree_of_pushMap hc' hμ t.map (hF.hasFibreDegree hθ _ χ) hn
  rwa [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm]

end MainEquivalence

end
