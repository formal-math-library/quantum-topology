import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CentralSteps
import Canon.Lemmas.MainEquivalence.Push.ConstantLines
import Canon.Lemmas.MainEquivalence.Push.RhoSteps

/-!
# The vacuum of a Levi subgroup and bundles of deep type

Let `M` be the Levi subgroup of a dominant coweight `l` that is the sum of the coroots of the
radical. The torus bundles `ρ(ω)` of the group and of `M` differ by a multiple of `l`, so Hecke
functors of `M` of weight `-l` at points of a divisor take the coefficient at `ρ(ω)` for `M` to that
at each torus bundle whose push along a section with a large zero is `ρ(ω)` for the group.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCharacterCoefficient_levi`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CartesianMonoidalCategory ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement MainEquivalence
  MonoidalCategory SSet
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Parabolic
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The vacuum of a Levi subgroup and the type of the edge.** The coefficient of the bundles of
type `ρ(ω)` for a Levi subgroup, after Hecke functors of central weight at the points of a divisor,
is the coefficient of the bundles whose push along a section with a large zero at `x` is `ρ(ω)` of
the whole group. -/
theorem exists_isCharacterCoefficient_levi (hH : IsReductive k H) {l : Λ →+ ℤ} (hl : P.IsDominant l)
    (hl' : P.radicalCoroots l = l) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    (hHd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : (leviPinning hH P hl).IsDual Pd)
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶
      (automorphicFamily k (H ⧸ fixedIdeal (innerAction P.torus) l) X : SSet.{u + 1})}
    (hS : IsSatakeMap (leviPinning hH P hl).toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (leviPinning hH P hl).toBorelTorus.ambientGroup)}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) (O : RepresentationSheaf X η)
    (hw : ∀ y hM, IsSimpleOfWeightAt (leviPinning hH P hl).toBorelTorus
      ((S ≫ (automorphicFamily k _ X).ι).app _
        ((fromSpreadSheaves X BG 0).app _ O.1).1) hM y (-l))
    {r : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviPinning hH P hl).borel}
    (hinj : Function.Injective (leviPinning hH P hl).toBorelTorus.productHom)
    (hr : ∀ f, (leviPinning hH P hl).toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {rt : BunPoint X (leviPinning hH P hl).toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅
      inducedFunctor X (leviPinning hH P hl).toBorelTorus.borelInclusion)
    {c' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hcl : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k l))
    {θ : X.left.Modules} (hθ : θ.IsInvertible) :
    ∃ N : ℕ, ∀ {F F' F₀ : SchemeTorsor P.toBorelTorus.torusGroup X},
      IsRhoTorsor P.toBorelTorus θ F →
      IsRhoTorsor (leviPinning hH P hl).toBorelTorus θ F' →
      ∀ (t : TypePush c' (constantType F₀) (constantType F)) {n : ℕ}
        {x : testScheme (CommAlgCat.of k k) ⟶ X}, N ≤ n → t.sec.HasZeros (fun _ : Fin n => x) →
      (∃ χ, IsRootCharacter (leviPinning hH P hl) F₀ χ) →
      ∀ {K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
        DerivedCategory (ModuleCat.{u} (differentialOperators k k))},
      IsCharacterCoefficient (P := leviPinning hH P hl) hinj hr i F' K →
        ∃ ys, IsCharacterCoefficient (P := leviPinning hH P hl) hinj hr i F₀
          (satakeAtPoints η a O ys ⋙ K) := by
  have hM := isReductive_levi hH P.toBorelTorus l
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hκ : ∀ α ∈ (leviPinning hH P hl).positiveRoots, l α = 0 := fun α hα =>
    ((Set.ext_iff.1 (positiveRoots_leviBorelTorus hH P.toBorelTorus l) α).1 hα).2
  obtain ⟨N, hN⟩ := exists_iso_constantType_of_steps hH hl hl' hc' hcl hθ
  refine ⟨N, fun {F F' F₀} hF hF' t {n x} hn hx hχ₀ {K} hK => ?_⟩
  have key := hN hF hF' (V := constantType F₀) Function.bijective_id t hn hx
    (Q := fun F₁ => ∃ ys, IsCharacterCoefficient (P := leviPinning hH P hl) hinj hr i F₁
      (satakeAtPoints η a O ys ⋙ K)) ⟨[], hK⟩ fun t' y hy ⟨ys, h⟩ => ⟨y :: ys,
        h.satakeAt hM hHd hdual hη hS ha O hκ hinj hr i hc' hcl t' hy (hw y)⟩
  obtain ⟨F₃, ⟨ys, h⟩, ⟨e⟩⟩ := key
  exact ⟨ys, h.of_lines hM (nonempty_associatedBundle_iso_of_constantType e) hχ₀⟩

end SatakeTheory.MainEquivalence

end
