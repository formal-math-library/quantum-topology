import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.BunUnipotentCoefficientExists
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.Groups.DualQuotients
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.MainEquivalence.Lines.Transformations
import Canon.Lemmas.MainEquivalence.VacuumUnique.Dimension
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.CommonAtlas
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MatchedAtlases
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct
import Canon.MainEquivalence.GerbePullback

/-!
# The vacuum coefficient is unique and compatible with isogenies

For an isogeny of pinned groups the inverse image of half-twisted crystals followed by a vacuum
coefficient for the first group is a vacuum coefficient for the second.  In particular all vacuum
coefficients for one line are naturally equivalent, whatever torus bundle, character, exponential
crystal and square root they are made from.  This holds for all root characters, not only for those
of an identification with the torus bundle `ρ(ω)`.

## Main definitions and results

* `MainEquivalence.VacuumUnique.IsRootCoefficient`: twisted cohomology for a root character.
* `MainEquivalence.VacuumUnique.areNaturallyEquivalent_pullback_coefficient`: isogenies.
* `MainEquivalence.VacuumUnique.areNaturallyEquivalent_coefficient`: uniqueness.
* `MainEquivalence.VacuumUnique.IsRootCoefficient.areNaturallyEquivalent`: all root characters.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry ClassicalLanglands HopfAlgebra
  DerivedGeometry LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open ClassicalPrestack (deRhamMap)
open Prestack (underlyingPullback)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

/-- The inverse image of a line along the identity of the group. -/
theorem nonempty_iso_pullback_id {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    (L : StackLine (bunStack X (hopfGroup k H))) :
    Nonempty (StackLine.Iso L (L.pullback (bunStackMap X (isogenyHom (BialgHom.id k H))))) := by
  have h (π : hopfGroup k H ⟶ hopfGroup k H) [IsMonHom π] (hπ : π = 𝟙 _) : Nonempty
      (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory ⟶ bunStackMap X π) := by
    subst hπ
    exact SatakeTheory.Tori.nonempty_hom_bunStackMap_id X (hopfGroup k H)
  obtain ⟨t⟩ := h (isogenyHom (BialgHom.id k H)) algHomEquivSpec_id
  exact ⟨L.pullbackIdIso.symm.trans (L.pullbackTransform t)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ : Type u}
  [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {θ : X.left.Modules}

/-- Crystals on the stack of bundles with fixed torus bundle have small mapping spaces. -/
theorem hasSmallFillers_bunUnipotentStack (h₁ : IsReductive k H₁)
    (F : SchemeTorsor P₁.toBorelTorus.torusGroup X) : HasSmallFillers.{u}
      (Prestack.QCoh (bunUnipotentStack P₁.toBorelTorus X F).deRham : SSet.{u + 1}) :=
  have ⟨hN, hp⟩ := bunUnipotent_points_small_contractible h₁ P₁.toBorelTorus X F
  (bunUnipotentStack P₁.toBorelTorus X F).hasSmallFillers_qcoh_deRham hN hp

/-- The functor `coeff` is cohomology on the stack of bundles with a torus bundle `ρ(ω)`, twisted by
the exponential crystal of a root character. -/
def IsRootCoefficient (P₁ : Pinning k H₁ X₁) (θ : X.left.Modules)
    {L : StackLine (bunStack X (hopfGroup k H₁))}
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  ∃ (F : SchemeTorsor P₁.toBorelTorus.torusGroup X)
    (χ : (bunUnipotentStack P₁.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory)
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) (d : ℤ)
    (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P₁.toBorelTorus X F) V).tensor
        (StackLine.constant (bunUnipotentStack P₁.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P₁.toBorelTorus X F))),
    IsRhoTorsor P₁.toBorelTorus θ F ∧ IsRootCharacter P₁ F χ ∧ IsExponentialCrystal e ∧
      (BorelTorus.BunFixedTorus.toBase (P := P₁.toBorelTorus) (C := X)
        (F := F)).IsSmoothOfDimension d ∧
      IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
          (deRhamMap (rootSection (bunUnipotentToBunGroup P₁.toBorelTorus X F) i)))
        ((underlyingPullback (deRhamMap χ)).app _ e) (2 * d) coeff

omit [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] in
/-- Vacuum coefficients are those of the character of an identification with `ρ(ω)`. -/
theorem _root_.SatakeTheory.CoarseFunctor.IsVacuumCoefficient.isRootCoefficient
    {L : StackLine (bunStack X (hopfGroup k H₁))}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsVacuumCoefficient P₁ θ coeff) : IsRootCoefficient P₁ θ coeff :=
  let ⟨F, χ, e, d, V, hV, i, hF, hχ, he, hd, hc⟩ := hc
  ⟨F, χ, e, d, V, hV, i, hF, hχ.isRootCharacter, he, hd, hc⟩

/-- **Coefficients of root characters are compatible with isogenies.** -/
theorem IsRootCoefficient.areNaturallyEquivalent_pullback {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ))))
    {coeff₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {coeff₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc₁ : IsRootCoefficient P₁ θ coeff₁) (hc₂ : IsRootCoefficient P₂ θ coeff₂) :
    AreNaturallyEquivalent (halfTwistedPullback
      (squareRootGerbeMap (bunStackMap X (isogenyHom φ)) e) (squareRootGerbeMap_negHom _ e) ≫
        coeff₁) coeff₂ := by
  have (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨F₁, χ₁, e₁, d, V₁, _, i₁, hF₁, hχ₁, he₁, hd₁, hc₁⟩ := hc₁
  obtain ⟨F₂, χ₂, e₂, d₂, V₂, _, i₂, hF₂, hχ₂, he₂, hd₂, hc₂⟩ := hc₂
  obtain ⟨q⟩ := nonempty_torusBundleMap h₁ h₂ h hF₁ hF₂
  obtain rfl := q.dimension_eq h₁ h₂ h hd₁ hd₂
  obtain ⟨a₁, a₂, n, ε, μ, ⟨σ⟩, ha₁, ha₂, hμ, hε⟩ :=
    q.exists_atlases h₁ h₂ h hχ₁ hχ₂
  let B := bunStack X (hopfGroup k H₂)
  let N₁ := bunUnipotentStack P₁.toBorelTorus X F₁
  let N₂ := bunUnipotentStack P₂.toBorelTorus X F₂
  let Φ := squareRootGerbeMap (bunStackMap X (isogenyHom φ)) e
  let r := rootSection (bunUnipotentToBunGroup P₁.toBorelTorus X F₁) i₁
  let Ψ₁ := BasedFunctor.comp r Φ
  let Ψ₂ := rootSection (bunUnipotentToBunGroup P₂.toBorelTorus X F₂) i₂
  -- the atlases have isomorphic images in the gerbe
  let β : N₁.p.obj a₁ ⟶ N₂.p.obj a₂ := CommAlgCat.ofHom ε.toAlgHom
  have : IsIso β := (CommAlgCat.isoMk ε).isIso_hom
  let ν : (Ψ₁.obj a₁).point ⟶ (Ψ₂.obj a₂).point := μ
  have : IsIso (B.p.map ν) := (congrArg (fun t => IsIso t) hμ).mpr (CommAlgCat.isoMk ε).isIso_hom
  have := B.isStronglyCocartesian ν
  have : IsIso ν := Functor.IsStronglyCocartesian.isIso_of_base_isIso B.p (B.p.map ν) ν
  obtain ⟨m, hm⟩ := exists_rootIso (P := Ψ₁.obj a₁) (Q := Ψ₂.obj a₂)
    (CommAlgCat.isoMk (ε.trans σ.symm)) (asIso ν)
  have hm' : (squareRootGerbe L₂).p.map m = β := (congrArg B.p.map hm).trans hμ
  -- the atlases are affine spaces
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (N₁.p.obj a₁) := Algebra.Smooth.of_equiv (σ.trans ε.symm)
  have : Algebra.Smooth k (N₂.p.obj a₂) := Algebra.Smooth.of_equiv σ
  -- the first coefficient after inverse image
  have hc₁' := isTwistedCohomology_comp hc₁ (halfTwistedPullback Φ (squareRootGerbeMap_negHom _ e))
  have hΦ : halfTwistedPullback Φ (squareRootGerbeMap_negHom _ e) ≫ (halfTwisted L₁).ι ≫
      underlyingPullback (deRhamMap r) =
        (halfTwisted L₂).ι ≫ underlyingPullback (deRhamMap Ψ₁) := by
    rw [LanglandsTheory.Hecke.deRhamMap_comp, Prestack.underlyingPullback_comp, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Subcomplex.lift_ι _ _)
  rw [hΦ] at hc₁'
  exact areNaturallyEquivalent_of_atlases (hasSmallFillers_bunUnipotentStack h₁ F₁)
    (hasSmallFillers_bunUnipotentStack h₂ F₂) ha₁ ha₂ (CoordinateSystem.ofMvPolynomial σ) Ψ₁ Ψ₂
    χ₁ χ₂ β m hm' hε he₁ he₂ hc₁' hc₂

/-- **All root characters give the same coefficient** up to natural equivalence. -/
theorem IsRootCoefficient.areNaturallyEquivalent (h₁ : IsReductive k H₁)
    {L : StackLine (bunStack X (hopfGroup k H₁))}
    {coeff coeff' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsRootCoefficient P₁ θ coeff) (hc' : IsRootCoefficient P₁ θ coeff') :
    AreNaturallyEquivalent coeff coeff' := by
  have := (Prestack.isStableCategory_qcoh (Prestack.point k)).quasicategory
  obtain ⟨e⟩ := nonempty_iso_pullback_id L
  exact (areNaturallyEquivalent_pullback h₁ h₁ (.refl P₁) e hc hc).symm.trans
    (areNaturallyEquivalent_pullback h₁ h₁ (.refl P₁) e hc hc')

/-- **Vacuum coefficients are compatible with isogenies.** -/
theorem areNaturallyEquivalent_pullback_coefficient {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f)
    {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (e : StackLine.Iso L₁ (L₂.pullback (bunStackMap X (isogenyHom φ))))
    {coeff₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {coeff₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc₁ : IsVacuumCoefficient P₁ θ coeff₁) (hc₂ : IsVacuumCoefficient P₂ θ coeff₂) :
    AreNaturallyEquivalent (halfTwistedPullback
      (squareRootGerbeMap (bunStackMap X (isogenyHom φ)) e) (squareRootGerbeMap_negHom _ e) ≫
        coeff₁) coeff₂ :=
  hc₁.isRootCoefficient.areNaturallyEquivalent_pullback h₁ h₂ h e hc₂.isRootCoefficient

/-- **The vacuum coefficient is unique** up to natural equivalence. -/
theorem areNaturallyEquivalent_coefficient (h₁ : IsReductive k H₁)
    {L : StackLine (bunStack X (hopfGroup k H₁))}
    {coeff coeff' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsVacuumCoefficient P₁ θ coeff) (hc' : IsVacuumCoefficient P₁ θ coeff') :
    AreNaturallyEquivalent coeff coeff' :=
  hc.isRootCoefficient.areNaturallyEquivalent h₁ hc'.isRootCoefficient

end MainEquivalence.VacuumUnique

end
