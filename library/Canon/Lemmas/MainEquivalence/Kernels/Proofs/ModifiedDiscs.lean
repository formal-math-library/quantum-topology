import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepRoots
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# The discs of changed bundles

A point of the affine Grassmannian with its canonical root changes a bundle on a curve that has a
section over a disc and a square root of a line.  The roots on the disc of the change are canonical.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasCanonicalDiscs`: the roots of a family of actions are canonical.
* `SatakeTheory.MainEquivalence.hasCanonicalDiscs_of_modified`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel
  SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Elements

variable {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  {η : κ ⋙ RootedChainPoint.toChain k H X ≅ G.ι} {D E : Type*} [Category* D] [Category* E]
  {T : D ⥤ RootedChainPoint.{u, u + 1} k H X} {hT : ∀ d, G (T.obj d).chain}

/-- Chains with an isomorphism from their canonical root have canonical roots. -/
theorem isCanonical_elements (J : E ⥤ (canonicalRoots hH η T hT).Elements) :
    IsCanonical η (J ⋙ CategoryOfElements.π _ ⋙ T) fun e => hT (J.obj e).1 :=
  ⟨{ app e := (J.obj e).2.1
     naturality e e' f := by
       have h := (J.obj e).2.comp_map (factorsUniquely_toChain hH) (J.map f).1
       rw [show (J.obj e).2.map (factorsUniquely_toChain hH) (J.map f).1 = (J.obj e').2 from
         (J.map f).2] at h
       exact h }, fun e => (J.obj e).2.2⟩

end Elements

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {Z : ClassicalPrestack k} {s : ℕ} {e : Fin 1 → Fin s}

/-- The discs of the colour of chains by which it acts. -/
abbrev actedDiscs (V : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory) :
    Z.toBasedCategory ⥤ᵇ (discFibre hL).toBasedCategory :=
  V.comp ((chainColour hG e).comp (discChain hL hG s))

/-- Their roots are canonical. -/
def HasCanonicalDiscs (V : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory) : Prop :=
  ∃ h : ∀ z, hasSpinorChart 𝒜 F ((actedDiscs hG hL V).obj z).1.chain,
    IsCanonical (spinorRootChain hH 𝒜 F)
      ((actedDiscs hG hL V).toFunctor ⋙ Functor.Fiber.fiberInclusion) h

variable {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {V : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory}
  {p : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  (i : V ⟶ p.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))

include i in
/-- **Bundles changed by points with canonical roots** have canonical discs. -/
theorem hasCanonicalDiscs_of_modified : HasCanonicalDiscs hH 𝒜 F hG hL V := by
  obtain ⟨β⟩ := nonempty_modifiedChain_hom hH 𝒜 F hG σ hL
  let J : Z.obj ⥤ (canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).obj := (p.comp (fiberProductFst _ _)).toFunctor
  let g : (grassmannianGerbeAt (H := H) (x ⟨e 0⟩)).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
    { obj a := a.obj.obj.point, map f := f.hom.hom.hom }
  let A := invTransformation (BasedCategory.whiskerRight i
    ((chainColour hG e).comp (discChain hL hG s)))
  let B := invTransformation (BasedCategory.whiskerLeft p
    (BasedCategory.whiskerRight β (fiberProductSnd _ _)))
  let φ : J ⋙ CategoryOfElements.π _ ⋙ chartedRoots hH 𝒜 F (x ⟨e 0⟩) ⟶
      (actedDiscs hG hL V).toFunctor ⋙ Functor.Fiber.fiberInclusion :=
    Functor.whiskerRight B.toNatTrans g ≫
      Functor.whiskerRight A.toNatTrans Functor.Fiber.fiberInclusion
  have h (z) : hasSpinorChart 𝒜 F ((actedDiscs hG hL V).obj z).1.chain :=
    hasSpinorChart_of_hom hH hasOneLabel_identity ((RootedChainPoint.toChain k H X).map (φ.app z))
      (.inl ((actedDiscs hG hL V).obj z).2) (J.obj z).1.property
  exact ⟨h, (isCanonical_elements hH J).map hH φ⟩

end SatakeTheory.MainEquivalence

end
