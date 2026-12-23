import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.FieldEigenobjects
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.IrregularEigenobjects
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.IrregularIntegrals
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledLocalizing

/-!
# Half-twisted crystals that a Langlands functor kills

A Langlands functor kills a half-twisted crystal on the stack of bundles only if this crystal has no
Whittaker coefficients. The action of sheaves on local systems reduces this to eigenobjects. If the
functor kills one of these, then it has no vacuum coefficient, so that its covectors are irregular.

## Main results

* `SatakeTheory.MainEquivalence.prop_of_isZero_langlands`: localizing subcategories that contain all
  irregular crystals.
* `SatakeTheory.MainEquivalence.killedAt_of_isZero_langlands`: Whittaker coefficients.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  ClassicalLanglands Limits HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b b' : D.P.Base}

variable (L D b) in
/-- The crystals without Whittaker coefficients at a point form a localizing subcategory. -/
instance isLocalizing_killedAt {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) (m : ι → ℤ) :
    (killedAt L ht D b m).IsLocalizing.{u} where
  of_iso e h P _ c _ := (h P _ c _).of_iso (Functor.mapIso _ e.symm)
  isClosedUnderCoproducts J := isClosedUnderCoproducts_killedAt L ht D b m J

variable [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})} {θ : X.left.Modules}
  (hθ : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff) [D.P.IsReduced]
  {F : RootDecomposition P.torus D.P} (hF : D.root = F.rootCurve) (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb : P.HasBasedRootDatum D.P b) (hcorep : IsCompactlyCorepresented coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {T : StableHomotopy (isStableCategory_halfTwisted L)}
  (hT : IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh _) c).obj T))

include hθ hG hGd hdual hη hL hS hcoeff hF hD hev hlpos hb hcorep hc hc' hT

set_option maxHeartbeats 1000000 in
/-- **What a Langlands functor kills** lies in each localizing subcategory that contains all
irregular half-twisted crystals. -/
theorem prop_of_isZero_langlands (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    (Z : ObjectProperty (StableHomotopy (isStableCategory_halfTwisted L))) [Z.IsLocalizing.{u}]
    (hZ : ∀ (N : StableHomotopy (isStableCategory_halfTwisted L)) (K : Type u) [Field K]
      [Algebra k K] (α : K →ₐ[k] End ((ofHalfTwisted L).obj N)), IsIrregular D b' α → Z N) :
    Z T :=
  prop_of_isEigenobject hG hGd hη hL hS hcorep hc hc' Z (fun N K _ _ α hN hN' => hZ N K α
    (hN.isIrregular hθ hG hGd hdual hη hS hcoeff hF hD hev hlpos hb hb'
      (isZero_coeff_of_isZero_langlands hGd hη hc hc' hN'))) hT

/-- **What a Langlands functor kills** has no Whittaker coefficients. -/
theorem killedAt_of_isZero_langlands {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {μ : Λ →+ ℤ}
    (hμ : ∀ i ∈ b.support, 0 < D.P.root' i μ) :
    killedAt L ht D b (fun i => D.P.root' i μ) T := by
  obtain ⟨b', hb'⟩ := b.exists_isPos_iff_not
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FinitePresentation k H := hG.1.finitePresentation
  obtain ⟨θ₀⟩ := nonempty_canonicalSquareRoot X
  exact prop_of_isZero_langlands hθ hG hGd hdual hη hL hS hcoeff hF hD hev hlpos hb hcorep hc hc' hT
    hb' _ fun _ _ _ _ _ hα => killedAt_of_isIrregular hG hF hD hev hlpos hb' hμ
      (fun _ c₀ => exists_isBundleFamily θ₀ hG hL c₀) hα

end SatakeTheory.MainEquivalence

end
