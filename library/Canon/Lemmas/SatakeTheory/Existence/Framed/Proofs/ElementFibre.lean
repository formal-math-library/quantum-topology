import Canon.Lemmas.LanglandsTheory.Hecke.TransportAlong
import Canon.Lemmas.SatakeTheory.Existence.Framed.FramedSpace
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist

/-!
# The chains over an operation with an element of a functor

Let a functor of sets be given on the chains of modifications with roots.  The chains over one
operation with an element form a prestack in groupoids, with transport along maps of operations.
Its de Rham prestack has the points of the local Hecke spaces with an element.

## Main definitions and results

* `SatakeTheory.elementFibre`: the prestack, with `SatakeTheory.elementTransport`.
* `SatakeTheory.isPullback_elementChains`: the points with an element.
* `SatakeTheory.elementForget`: forgetting the element, with `SatakeTheory.elementForgetTransport`.
* `SatakeTheory.elementCentre`: the change of the signs of the roots, when it keeps the elements.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1))

/-- The operation and the algebra of a chain with an element. -/
@[reducible] def elementBase : F.Elements ⥤ OperationWithAlgebra k :=
  CategoryOfElements.π F ⋙ RootedChainPoint.toBase k H X

include hL in
/-- Chains with an element move along maps of operations and algebras. -/
theorem leftFibrations_elementBase : leftFibrations (nerveMap (elementBase F)) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp (nerveMap (CategoryOfElements.π F))
    (nerveMap (RootedChainPoint.toBase k H X)) (leftFibrations_nerveMap_π F) hL

/-- **The chains over an operation with an element.** -/
@[reducible] def elementFibre (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (elementBase F)
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F)) ρ

/-- Transport of chains with an element along a map of operations. -/
@[reducible] def elementTransport {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    (elementFibre hL F ρ).toBasedCategory ⥤ᵇ (elementFibre hL F σ).toBasedCategory :=
  operationTransport (elementBase F)
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F)) o

/-- The operation of a point with an element. -/
@[reducible] def elementOperation : (nerveElements (automorphicPoints.toChains k H X) F).left ⟶
    nerve FactorisationOperation.{u + 1} :=
  (nerveElements (automorphicPoints.toChains k H X) F).hom ≫ automorphicPoints.toOperation k H X

/-- The algebra of a point with an element. -/
@[reducible] def elementAlgebras : (nerveElements (automorphicPoints.toChains k H X) F).left ⟶
    animatedAlgebras k :=
  (nerveElements (automorphicPoints.toChains k H X) F).hom ≫ automorphicPoints.toAlgebras k H X

/-- The points of the local Hecke spaces with an element are the chains with an element over the
reduced algebras. -/
theorem isPullback_elementChains :
    IsPullback (pullback.snd (automorphicPoints.toChains k H X) (nerveMap (CategoryOfElements.π F)))
      (lift (elementOperation F) (elementAlgebras F))
      (lift (smallNerveMap (elementBase F ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (elementBase F ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) := by
  have h := (IsPullback.of_hasPullback (automorphicPoints.toChains k H X)
    (nerveMap (CategoryOfElements.π F))).flip.paste_vert (isPullback_localChains k H X)
  rw [comp_lift] at h
  exact h

/-- Forgetting the element. -/
@[reducible] def elementForget (ρ : FactorisationOperation.{u + 1}) :
    (elementFibre hL F ρ).toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory :=
  fibreFunctor (CategoryOfElements.π F) (𝟭 _) rfl
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F))
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ρ

variable {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **Forgetting the element commutes with transport.** -/
def elementForgetTransport : (elementTransport hL F o).comp (elementForget hL F σ) ≅
    (elementForget hL F ρ).comp (localTransport hL o) :=
  BasedNatIso.mkNatIso (fibreTransportIso (CategoryOfElements.π F) (𝟭 _) rfl _
      (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F)) _
      (existsUnique_factor_of_leftFibrations hL) o) fun a =>
    IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj ((elementTransport hL F o).comp
      (elementForget hL F σ)) a) (BasedFunctor.w_obj ((elementForget hL F ρ).comp
        (localTransport hL o)) a) ((map_fibreTransportIso_hom (CategoryOfElements.π F) (𝟭 _) rfl _
          (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F)) _
          (existsUnique_factor_of_leftFibrations hL) o a).trans (by simp))

section Signs

variable {a : Fin ρ.src.index.card} (ha : (ρ.src.colour a).isHecke = true)
  (hF : ∀ (A : RootedChainPoint.{u, u + 1} k H X) (m : ℕ), F.map (markNeg A m) = 𝟙 _)

include hF in
/-- The change of the signs of the roots of a chain with an element. -/
def elementNeg (A : F.Elements) (m : ℕ) : A ⟶ A :=
  CategoryOfElements.homMk A A (markNeg A.1 m) (ConcreteCategory.congr_hom (hF A.1 m) A.2)

/-- **The change of the signs of the roots at an input**, when it keeps the elements. -/
def elementCentre : (elementFibre hL F ρ).baseCenter :=
  fibreSign (elementBase F) (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F))
    (fun b => elementNeg F hF b.1 a) (fun b => toBase_map_markNeg b.1.1 a) fun φ =>
      CategoryOfElements.ext _ _ _ (markNeg_fibre_naturality a ha ((elementForget hL F ρ).map φ))

theorem elementCentre_mul_self :
    elementCentre hL F ha hF * elementCentre hL F ha hF = 1 :=
  Subtype.ext (NatTrans.ext (funext fun b => Functor.Fiber.hom_ext
    (CategoryOfElements.ext _ _ _ (markNeg_comp_self b.1.1 a))))

/-- Transport takes it to the change of the signs at the image of the input. -/
theorem elementTransport_map_elementCentre {b : Fin σ.src.index.card}
    (hb : (σ.src.colour b).isHecke = true) (h : o.pre.index a = some b)
    (P : (elementFibre hL F ρ).obj) :
    (elementTransport hL F o).map ((elementCentre hL F ha hF).1.app P) =
      (elementCentre hL F hb hF).1.app ((elementTransport hL F o).obj P) :=
  Functor.Fiber.hom_ext (transport_map_fibreEnd (hfac := existsUnique_factor_of_leftFibrations
    (leftFibrations_elementBase hL F)) o P (elementNeg F hF P.1 a) (toBase_map_markNeg P.1.1 a)
    (elementNeg F hF _ b) (toBase_map_markNeg _ b) (CategoryOfElements.ext _ _ _
      (markNeg_naturality_of_operation _ P.2 (transportObj _ _ o P).2 o
        (congrArg Prod.fst (map_transportHom (elementBase F) (exists_isHomLift_of_leftFibrations
          (leftFibrations_elementBase hL F)) o P)) ha h).symm))

end Signs

end SatakeTheory

end
