import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Degeneration
import Canon.Lemmas.MainEquivalence.Regular.ContractedForms

/-!
# Contraction of covectors of half-twisted crystals

Let a bundle on a curve be glued from trivial ones on two charts by a point of a Borel subgroup, and
let a covector of the stack of bundles be a combination of the coordinates at the roots of the
opposite subgroup. The torus contracts both to the bundle glued by the part in the torus, with the
part of the covector at the simple roots. If the covector belongs to a half-twisted crystal, so does
its limit.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.of_contraction`: the limit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsStatement ClassicalLanglands HopfAlgebra TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] [IsNoetherianRing A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} {C : TwoChartCover X.hom} {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- Multiples of linear forms give multiples of covectors. -/
theorem covector_eq_smul {b : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj}
    {B : Restriction C b} {l l' : B.family.AdjointForm}
    {c : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj b}
    (h : ∀ κ, l'.toFun κ = (show b.algebra from c) * l.toFun κ) :
    l'.covector hμ = c • (l.covector hμ : Covector b) :=
  Covector.ext_apply fun w g D ↦ by
    obtain ⟨κ, hκ⟩ := exists_isLiftDifference hμ ((restriction C w).hom B g) D.2
    exact (l'.covector_apply hμ hκ).trans ((h κ).trans
      (congrArg ((show b.algebra from c) * ·) (l.covector_apply hμ hκ)).symm)

/-- **Limits of covectors in terms of linear forms.** -/
theorem IsCovectorOf.of_isMap_adjointForm (hG : HopfAlgebra.IsReductive k H)
    {E E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) _}
    {B : Restriction C (⟨CommAlgCat.of k k, E⟩ : BunPoint X _)}
    {B' : Restriction C (⟨CommAlgCat.of k k, E'⟩ : BunPoint X _)} {K : Type u} [Field K]
    [Algebra k K] {f : Polynomial k →ₐ[k] K}
    (hf : @IsFractionRing (Polynomial k) _ K _ f.toRingHom.toAlgebra)
    {F : TwoChartTorsor H C.toTwoChartCurve (Polynomial k)}
    {Q : TwoChartTorsor H C.toTwoChartCurve K}
    {l : B.family.AdjointForm} {l' : B'.family.AdjointForm} {lF : F.AdjointForm}
    {lQ lQ' : Q.AdjointForm} {c : K} {φ : Hom (Polynomial.aeval (0 : k)) F B'.family}
    {ψ : Hom f F Q} {χ : Hom (Algebra.ofId k K) B.family Q} (hφ : lF.IsMap φ l')
    (hψ : lF.IsMap ψ lQ') (hχ : l.IsMap χ lQ) (hc : ∀ κ, lQ'.toFun κ = c * lQ.toFun κ)
    (h : IsCovectorOf α (l.covector hμ)) : IsCovectorOf α (l'.covector hμ) := by
  obtain ⟨y, By, rfl⟩ := exists_restriction_family_eq C F
  obtain ⟨z, Bz, rfl⟩ := exists_restriction_family_eq C Q
  obtain ⟨p, rfl⟩ := By.exists_hom_eq B' (f := CommAlgCat.ofHom (Polynomial.aeval (0 : k))) φ
  obtain ⟨j, rfl⟩ := By.exists_hom_eq Bz (f := CommAlgCat.ofHom f) ψ
  obtain ⟨i, rfl⟩ := B.exists_hom_eq Bz (f := CommAlgCat.ofHom (Algebra.ofId k K)) χ
  have : Nontrivial ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj
    (⟨CommAlgCat.of k k, E'⟩ : BunPoint X _)) := inferInstanceAs (Nontrivial k)
  refine h.of_degeneration hG (ζ := lF.covector hμ) (η := lQ.covector hμ) (e := AlgEquiv.refl)
    (p := ⟨CommAlgCat.ofHom (Polynomial.aeval (0 : k)), p⟩)
    (j := ⟨CommAlgCat.ofHom f, j⟩) (i := ⟨CommAlgCat.ofHom (Algebra.ofId k K), i⟩)
    (fun c ↦ ⟨c, rfl⟩) ?_ ?_ c hf ?_ ?_
  · exact Polynomial.aeval_X (0 : k)
  · exact AdjointForm.isMap_covector _ hμ hφ
  · have h' := covector_eq_smul (b := ⟨CommAlgCat.of k K, z⟩) (B := Bz) hμ hc
    exact Eq.mp (congrArg (Covector.IsMap _ _) h') (AdjointForm.isMap_covector _ hμ hψ)
  · exact AdjointForm.isMap_covector _ hμ hχ

variable {ι Λ Y : Type u} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] [Module.Finite ℤ Λ]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **Contraction of covectors**: the limit of a covector under the torus. -/
theorem IsCovectorOf.of_contraction (hG : HopfAlgebra.IsReductive k H)
    {E E' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) _}
    {B : Restriction C (⟨CommAlgCat.of k k, E⟩ : BunPoint X _)}
    {B' : Restriction C (⟨CommAlgCat.of k k, E'⟩ : BunPoint X _)}
    {s : B.family.P →ₐ[k] k ⊗[k] C.toTwoChartCurve.A}
    {s' : B'.family.P →ₐ[k] k ⊗[k] C.toTwoChartCurve.A}
    {m : Points k H (k ⊗[k] C.toTwoChartCurve.A)} (hm : m ∈ D.rootSubgroup {i | ¬ b.IsPos i})
    {t : Multiplicative Λ →* k ⊗[k] C.toTwoChartCurve.A}
    (hs : B.family.IsGluedFrame s (m * D.tor t))
    (hs' : B'.family.IsGluedFrame s' (D.tor t)) {l : B.family.AdjointForm}
    {l' : B'.family.AdjointForm} {ℓ : ι → Module.Dual k C.toTwoChartCurve.A}
    (hℓ : ∀ i, ¬ b.IsPos i → ℓ i = 0)
    (hl : ∀ κ, l.toFun κ = D.contractedForm b ℓ (1 : k) (AffineTorsor.verticalValue s κ))
    (hl' : ∀ κ, l'.toFun κ = D.contractedForm b ℓ (0 : k) (AffineTorsor.verticalValue s' κ))
    (h : IsCovectorOf α (l.covector hμ)) : IsCovectorOf α (l'.covector hμ) := by
  let K := FractionRing (Polynomial k)
  let f : Polynomial k →ₐ[k] K := IsScalarTower.toAlgHom k (Polynomial k) K
  obtain ⟨F, Q, lF, lQ, lQ', c, φ, ψ, χ, hφ, hψ, hχ, hc⟩ := hs.exists_contraction hs' hm hℓ hl hl'
    (f := f) (IsFractionRing.injective (Polynomial k) K)
  have hK : f.toRingHom.toAlgebra = (inferInstance : Algebra (Polynomial k) K) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  exact h.of_isMap_adjointForm hμ hG (hK ▸ inferInstance) hφ hψ hχ hc

end SatakeTheory.MainEquivalence
