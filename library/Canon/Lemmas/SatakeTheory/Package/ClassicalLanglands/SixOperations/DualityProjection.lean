import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionAssembly
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionClass
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionUnit

/-!
# Duality commutes with inverse images along smooth morphisms

Let `f : X ⟶ Y` be smooth of relative dimension `d`. Comparing the two lifts of the resolutions
of `D ⊗ ω⁻¹[dim]` gives a pairing of two copies of `D_{X→Y}` with them. The map it defines from
the inverse image of the dual to the dual of the inverse image is invertible at the free module of
rank one, hence at every bounded complex with coherent cohomology, in particular at the holonomic
ones, where duality therefore commutes with `Lf^*`.

## Main results

* `ClassicalLanglands.nonempty_duality_derivedInverseImage_iso`
* `ClassicalLanglands.nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace Opposite
  SheafOfModules

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

namespace RelativeBimodule

section Congr

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒞] [HasZeroMorphisms 𝒞] [CategoryWithHomology 𝒞]

/-- Quasi-isomorphisms between the values of two functors, however these are written. -/
theorem exists_quasiIso_congr {o o' : 𝒜 → CochainComplex 𝒞 ℤ} {p p' : ℬ → CochainComplex 𝒞 ℤ}
    {J : 𝒜} {I : ℬ} (h : ∃ g : o J ⟶ p I, QuasiIso g) (ho : o = o') (hp : p = p') :
    ∃ g : o' J ⟶ p' I, QuasiIso g := by
  subst ho hp
  exact h

end Congr

/-- The images of two maps of sheaves of rings commute. -/
def CommuteWith {X : TopCat.{u}} {R S E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (φ : R ⟶ E) (ψ : S ⟶ E) : Prop :=
  ∀ W r s, φ.hom.app W r * ψ.hom.app W s = ψ.hom.app W s * φ.hom.app W r

section Factors

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

theorem commuteWith_factors : CommuteWith (firstFactor X) (secondFactor X) :=
  fun W => firstFactor_mul_secondFactor X W.unop

theorem functor_commuteWith_factors [CharZero k] [Smooth X.hom]
    (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) :
    SheafHomComplex.functor (commuteWith_factors X) I = dualComplexFunctor X I :=
  rfl

end Factors

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T : RelativeBimodule f A.obj R.obj}
  {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  {hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf}
  (hc : (T.overInverseImage hT).HasConstants γ (α.pullback f))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)
  {Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀' ψ₀' : A.obj ⟶ Q'} {toE' : Q' ⟶ E'.obj} {φ' ψ' : A ⟶ E'}
  (h' : IsTensorPair γ.toRingHom γ.toRingHom φ₀' ψ₀')
  (hφ' : φ'.hom = φ₀' ≫ toE') (hψ' : ψ'.hom = ψ₀' ≫ toE')
  (hcomm : CommuteWith φ ψ) (hcomm' : CommuteWith φ' ψ')
  {J : CochainComplex (SheafOfModules.{u} E) ℤ} {I : CochainComplex (SheafOfModules.{u} E') ℤ}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- A quasi-isomorphism of lifts gives a natural map which is a quasi-isomorphism on bounded
complexes of locally generated modules. -/
theorem exists_isQuasiIsoOn {P : ObjectProperty (SheafOfModules.{u} R)}
    [P.IsClosedUnderIsomorphisms] (hP : IsLocallyGenerated P) (hf : T.IsStalkFlat)
    (hJ : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J))
    (hI : CochainComplex.IsKInjective
      (((SheafOfModules.restrictScalars φ').mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (hg : ∃ g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
      (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I, QuasiIso g)
    {F : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} R) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} R) ℤ} (hF : SheafHomComplex.functor hcomm J = F)
    {F' : Opposite.{u + 2} (CochainComplex (SheafOfModules.{u} A) ℤ) ⥤
      CochainComplex (SheafOfModules.{u} A) ℤ} (hF' : SheafHomComplex.functor hcomm' I = F') :
    ∃ τ : F ⋙ onComplexes T.sheafTensorOnSheaves ⟶ (onComplexes T.sheafTensorOnSheaves).op ⋙ F',
      IsQuasiIsoOn (fun K : CochainComplex (SheafOfModules.{u} R) ℤ =>
        DerivedCategory.boundedHomologyIn P (DerivedCategory.Q.obj K)) τ := by
  subst hF hF'
  obtain ⟨g, _⟩ := hg
  exact ⟨_, TensorPairing.isQuasiIsoOn_tensorDual (T.pairingOfHom @hc h hφ hψ h' hφ' hψ' g)
    hcomm hcomm' hP hf
      (T.quasiIso_tensorDual_app_unitComplex @hc h hφ hψ h' hφ' hψ' hcomm hcomm' g)⟩

end RelativeBimodule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

include d in
/-- **Duality commutes with the inverse image along a smooth morphism** on bounded complexes with
coherent cohomology. -/
theorem nonempty_duality_derivedInverseImage_iso
    {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))}
    (hP : P ≤ DerivedCategory.boundedHomologyIn (IsCoherentDModule (X := Y))) :
    Nonempty (P.ι.op ⋙ duality Y ⋙ derivedInverseImage f ≅
      P.ι.op ⋙ (derivedInverseImage f).op ⋙ duality X) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  obtain ⟨τ, hτ⟩ := RelativeBimodule.exists_isQuasiIsoOn (hasConstants_transferBimodule f)
    (isTensorPair_biOperators Y) (toE := toBiOperatorSheaf Y) (φ := firstFactor Y)
    (ψ := secondFactor Y) rfl rfl (isTensorPair_biOperators X) (toE' := toBiOperatorSheaf X)
    (φ' := firstFactor X) (ψ' := secondFactor X) rfl rfl
    (RelativeBimodule.commuteWith_factors Y) (RelativeBimodule.commuteWith_factors X)
    (RelativeBimodule.isLocallyGenerated_isCoherentDModule Y) (isStalkFlat_transferBimodule f)
    (RelativeBimodule.isKInjective_congr (isKInjective_firstFactor Y (dualityResolution Y)) rfl)
    (RelativeBimodule.isKInjective_congr (isKInjective_firstFactor X (dualityResolution X)) rfl)
    (RelativeBimodule.exists_quasiIso_congr
      (exists_quasiIso_transferLiftTensor_transferLiftHom f d) rfl rfl)
    (RelativeBimodule.functor_commuteWith_factors Y (dualityResolution Y))
    (RelativeBimodule.functor_commuteWith_factors X (dualityResolution X))
  exact RelativeBimodule.nonempty_iso_of_isQuasiIsoOn (dualityDerivedInverseImageQIso f)
    (derivedInverseImageDualityQIso f) rfl rfl HEq.rfl HEq.rfl hτ hP

include d in
/-- **Duality commutes with the inverse image along a smooth morphism** on holonomic complexes. -/
theorem nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension :
    Nonempty ((holonomicComplexes Y).ι.op ⋙ duality Y ⋙ derivedInverseImage f ≅
      (holonomicComplexes Y).ι.op ⋙ (derivedInverseImage f).op ⋙ duality X) :=
  nonempty_duality_derivedInverseImage_iso f d fun _ h => ⟨h.1, fun i => (h.2 i).1⟩

end SatakePackage.ClassicalLanglands

end
