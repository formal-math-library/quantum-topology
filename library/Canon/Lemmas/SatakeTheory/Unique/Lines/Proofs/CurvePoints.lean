import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.AutomorphicTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LocalHecke
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ProductEquivalences

/-!
# The points of the curve under the local Hecke spaces

A chain of modifications over an operation has a point of the curve for each label.  These points
give maps of the local Hecke spaces to the de Rham prestack of the curve, which transport along maps
of operations keeps.

## Main definitions and results

* `SatakeTheory.LocalHecke.pointTransport`: transport of points.
* `SatakeTheory.LocalHecke.toCurve`: the point with a label.
* `SatakeTheory.LocalHecke.pointTransport_toCurve`: transport keeps these points.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap Label)

noncomputable section

namespace SatakeTheory.LocalHecke

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

/-- The point of the curve with a label, for chains over an operation. -/
def curvePoint (i : Label σ) : (localFibre hL σ).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)).toBasedCategory :=
  ClassicalPrestack.toFunctor (labelPoint hL i) (labelPoint_map hL i)

/-- Transport of chains keeps these points. -/
theorem localTransport_comp_curvePoint (o : ρ ⟶ σ) (i : Label σ) :
    (localTransport hL o).comp (curvePoint hL i) = curvePoint hL (labelMap o i) := by
  refine ClassicalPrestack.ext_of_valueAt fun a => ?_
  have h := labelPoint_of_isMapOver hL (a := a) (b := (localTransport hL o).obj a)
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o a) i
  have hv : ∀ {τ : FactorisationOperation.{u + 1}} (j : Label τ) (b : (localFibre hL τ).obj),
      ClassicalPrestack.valueAt (curvePoint hL j) b = labelPoint hL j b := fun j b =>
    ClassicalPrestack.valueAt_toFunctor (F := (Scheme.schemePoints (CommRingCat.of k)).obj X)
      (labelPoint hL j) (labelPoint_map hL j) b
  refine (ClassicalPrestack.valueAt_comp _ _ a).trans (Eq.trans ?_ (hv _ a).symm)
  refine (congrArg _ ((hv i _).trans h.symm)).trans ?_
  have key : ∀ {A B : CommAlgCat.{u} k} (m : A ⟶ B) (e : B = A) (_ : m = eqToHom e.symm)
      (x : testScheme A ⟶ X), testHom (eqToHom e) ≫ testHom m ≫ x = x := by
    rintro _ B m rfl rfl x
    have h : testHom (𝟙 B) = 𝟙 _ := (algSpec (CommRingCat.of k)).map_id (op B)
    rw [eqToHom_refl, h, Category.id_comp, Category.id_comp]
  exact key _ ((localTransport hL o).w_obj a) (congrArg Prod.snd (map_transportHom
    (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o a)) _

/-- The points of the local Hecke spaces over an operation are its chains. -/
abbrev chainsIso (ρ : FactorisationOperation.{u + 1}) :
    (localFibre hL ρ).deRham ≅ operationPrestack _ _ (leftFibrations_localPoints hL) ρ :=
  operationFibreIso (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X) _ ρ

/-- Transport of points along a map of operations. -/
def pointTransport (o : ρ ⟶ σ) : operationPrestack _ _ (leftFibrations_localPoints hL) ρ ⟶
    operationPrestack _ _ (leftFibrations_localPoints hL) σ :=
  (chainsIso hL ρ).inv ≫ ClassicalPrestack.deRhamMap (localTransport hL o) ≫ (chainsIso hL σ).hom

theorem isOperationMap_pointTransport (o : ρ ⟶ σ) :
    IsOperationMap (leftFibrations_localPoints hL) o (pointTransport hL o) :=
  exists_operationPrestackMap_transport (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) o

/-- The point of the curve with a label, for points of the local Hecke spaces. -/
def toCurve (i : Label σ) :
    operationPrestack _ _ (leftFibrations_localPoints hL) σ ⟶ schemeDeRham X :=
  (chainsIso hL σ).inv ≫ ClassicalPrestack.deRhamMap (curvePoint hL i)

/-- **Transport keeps the points of the curve.** -/
theorem pointTransport_toCurve (o : ρ ⟶ σ) (i : Label σ) :
    pointTransport hL o ≫ toCurve hL i = toCurve hL (labelMap o i) := by
  have key : ∀ {A A' B B' C : Prestack k} (e : A ≅ A') (e' : B ≅ B') {f : A ⟶ B} {g : B ⟶ C}
      {h : A ⟶ C}, f ≫ g = h → (e.inv ≫ f ≫ e'.hom) ≫ e'.inv ≫ g = e.inv ≫ h := by
    rintro _ _ _ _ _ e e' f g h rfl
    simp
  exact key _ _ ((LanglandsSpectral.deRhamMap_comp' _ _).symm.trans
    (congrArg ClassicalPrestack.deRhamMap (localTransport_comp_curvePoint hL o i)))

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ σ : FactorisationOperation.{u + 1}}

include hH in
/-- Transport to a part with the same labels, nodes and runs is an equivalence. -/
theorem isPointwiseEquivalence_pointTransport {o : ρ ⟶ σ} (ho : IsBijectivePart o) :
    Prestack.IsPointwiseEquivalence (pointTransport hL o) := by
  have key : ∀ R : CommAlgCat.{u} k, (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (localTransport hL o) R)).IsEquivalence := fun R =>
    Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
      (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
      (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ho R
  exact (Prestack.isPointwiseEquivalence_of_isIso _).comp (Prestack.IsPointwiseEquivalence.comp
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ fun R _ => key R)
    (Prestack.isPointwiseEquivalence_of_isIso _))

end SatakeTheory.LocalHecke

end
