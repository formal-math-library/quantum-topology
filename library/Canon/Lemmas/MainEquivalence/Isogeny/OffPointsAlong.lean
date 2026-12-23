import Canon.Lemmas.MainEquivalence.Hecke.InducedModifications
import Canon.Lemmas.MainEquivalence.Isogeny.InducedActions

/-!
# Bundles off moving points along a map of groups

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  Then bundles with a root of the first line give such bundles for the second group,
bundles off moving points do so too, and this commutes with restriction and with modifications.

## Main definitions and results

* `MainEquivalence.inducedOffPoints`: the map of prestacks of bundles off moving points.
* `MainEquivalence.inducedOffRestriction`: it commutes with restriction.
* `MainEquivalence.map_ofIso_offAlong`: modifications of bundles and of induced ones.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  DerivedGeometry LanglandsStatement LanglandsSpectral SatakeTheory.Tori SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι σ : Type u} [Fintype ι] {l : ι → σ}

variable (φ X l) in
/-- **Bundles off moving points along a map of groups.** -/
def inducedOffPoints : (offPoints X (hopfGroup k H₁) l).toBasedCategory ⥤ᵇ
    (offPoints X (hopfGroup k H₂) l).toBasedCategory :=
  haveI : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := flat_hopfGroup k H₂
  haveI := locallyOfFinitePresentation_hopfGroup k H₂
  haveI := BorelTorus.isMonHom_algHomEquivSpec φ
  offPointsMap X (algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) l

/-- The restriction of an induced bundle is induced from the restriction. -/
def offAlong {P : BunPoint X (hopfGroup k H₁)}
    {F : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme P.algebra)}
    (v : TorsorMapAlong φ P.torsor F) (x : σ → (testScheme P.algebra ⟶ X)) :
    (inducedOffPoints φ X l).obj (OffPoint.restriction l P x) ⟶
      OffPoint.restriction l ⟨P.algebra, F⟩ x :=
  haveI : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := flat_hopfGroup k H₂
  haveI := locallyOfFinitePresentation_hopfGroup k H₂
  haveI := BorelTorus.isMonHom_algHomEquivSpec φ
  OffPoint.inducedRestriction (algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) P
    (fun i => OffPoint.eq_map_id_comp (x i)) ≫
      OffPoint.restrictionMap (fromBunImage v) fun i => OffPoint.eq_map_id_comp (x i)

/-- **Modifications of bundles and of induced ones** are compatible. -/
theorem map_ofIso_offAlong {R : CommAlgCat.{u} k} {x : σ → (testScheme R ⟶ X)}
    {S Q : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme R)}
    {S' Q' : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
    {β : S.pullback (graphsComplementι fun i => x (l i)) ≅
      Q.pullback (graphsComplementι fun i => x (l i))}
    {β' : S'.pullback (graphsComplementι fun i => x (l i)) ≅
      Q'.pullback (graphsComplementι fun i => x (l i))} (p : TorsorMapAlong φ S S')
    (q : TorsorMapAlong φ Q Q')
    (h : β.hom.hom ≫ (q.pullback _).hom = (p.pullback _).hom ≫ β'.hom.hom) :
    (inducedOffPoints φ X l).map (OffPoint.ofIso β) ≫ offAlong (P := ⟨R, Q⟩) q x =
      offAlong (P := ⟨R, S⟩) p x ≫ OffPoint.ofIso β' :=
  have : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := flat_hopfGroup k H₂
  have := locallyOfFinitePresentation_hopfGroup k H₂
  have := BorelTorus.isMonHom_algHomEquivSpec φ
  OffPoint.map_ofIso_comp_eq (π := algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) rfl
    (q.pullback _).hom_proj (q.pullback _).act_hom
    (OffPoint.comp_inducedRestriction_restrictionMap rfl _ _ (hom_fromBunImage (P := ⟨R, S⟩) p)
      (p.pullback_hom_pullbackFst _).symm (p.pullback _).hom_proj)
    (OffPoint.comp_inducedRestriction_restrictionMap rfl _ _ (hom_fromBunImage (P := ⟨R, Q⟩) q)
      (q.pullback_hom_pullbackFst _).symm (q.pullback _).hom_proj) h

section

variable {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} [Fintype σ]

variable (l) in
/-- **Restriction off moving points commutes with induction** for bundles with roots. -/
def inducedOffRestriction (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) :
    (restrictRooted l L₁).comp (inducedOffPoints φ X l) ⟶
      (inducedTuples i σ).comp (restrictRooted l L₂) :=
  haveI : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := flat_hopfGroup k H₂
  haveI := locallyOfFinitePresentation_hopfGroup k H₂
  haveI := BorelTorus.isMonHom_algHomEquivSpec φ
  BasedCategory.whiskerLeft (ClassicalPrestack.prodLift
    ((ClassicalPrestack.fiberProductFst _ _).comp (squareRootGerbeProj L₁))
      (ClassicalPrestack.fiberProductSnd _ _))
        (restrictInduced X (algHomEquivSpec (φ : H₂ →ₐ[k] H₁)) l)

end

end MainEquivalence
