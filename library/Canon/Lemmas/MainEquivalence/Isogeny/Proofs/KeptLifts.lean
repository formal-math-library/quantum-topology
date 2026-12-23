import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterLifts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedEquivalences

/-!
# Lifts of chains along maps that keep the colours

An isogeny of groups maps the chains of the first group to those of the second.  Images of chains
along a map of operations that keeps the colours are equivalences, so a chain of the second group
lifts over a field to the first if and only if its image does.

## Main results

* `MainEquivalence.nonempty_hom_of_map`: morphisms of points from those of their images.
* `MainEquivalence.localTransport_mem_pointsOff_iff`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke
  ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace MainEquivalence

/-- A morphism of the images of two points gives one of the points, if the functor is full over the
algebra of the second. -/
theorem nonempty_hom_of_map {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {a b : X.obj}
    [(Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F (X.p.obj b))).Full]
    (g : F.obj a ⟶ F.obj b) : Nonempty (a ⟶ b) := by
  let w : X.p.obj a ⟶ X.p.obj b :=
    eqToHom (F.w_obj a).symm ≫ Y.p.map g ≫ eqToHom (F.w_obj b)
  have : Y.p.IsHomLift w g := IsHomLift.of_fac' _ _ _ (F.w_obj a) (F.w_obj b) (by simp [w])
  obtain ⟨c, φ, _⟩ := X.exists_lift a w
  have := Y.isStronglyCocartesian_of_isHomLift w (F.map φ)
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property Y.p w (F.map φ) (𝟙 _)
    w (Category.comp_id w).symm g
  let c' : X.p.Fiber (X.p.obj b) := ⟨c, IsHomLift.codomain_eq X.p w φ⟩
  let b' : X.p.Fiber (X.p.obj b) := ⟨b, rfl⟩
  let T := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq F (X.p.obj b))
  let m : c' ⟶ b' := T.preimage ⟨χ, hχ⟩
  exact ⟨φ ≫ m.1⟩

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- **Images along maps that keep the colours keep and reflect the chains that do not lift** over
any field. -/
theorem localTransport_mem_pointsOff_iff (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ} (h : KeepsColours o.pre)
    (h' : KeepsColours o.post) {b : (localFibre hL₂ ρ).obj} :
    (localTransport hL₂ o).obj b ∈ pointsOff (localFibreMap hφ hL₁ hL₂ σ) ↔
      b ∈ pointsOff (localFibreMap hφ hL₁ hL₂ ρ) := by
  let ε := (BasedNatTrans.forgetful _ _).mapIso (localTransportAlong hφ hL₁ hL₂ o)
  refine ⟨fun hb e he => ⟨fun m => ?_⟩, fun hb e' he' => ⟨fun m => ?_⟩⟩
  · refine (hb ((localTransport hL₁ o).obj e) ?_).false
      ((localTransport hL₂ o).map m ≫ (ε.app e).inv)
    exact ((localTransport hL₁ o).w_obj e).symm ▸ he
  · have h₁ := isEquivalence_fiber_operationTransport_of_backLift
      (exists_isHomLift_of_leftFibrations hL₁) (existsUnique_factor_of_leftFibrations hL₁) o
        ((localFibre hL₁ σ).p.obj e') fun _ hb _ => exists_chainBackLift hL₁ hH₁ h h' hb
    have h₂ := fun R => isEquivalence_fiber_operationTransport_of_backLift
      (exists_isHomLift_of_leftFibrations hL₂) (existsUnique_factor_of_leftFibrations hL₂) o
        R fun _ hb _ => exists_chainBackLift hL₂ hH₂ h h' hb
    let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (localTransport hL₁ o)
      ((localFibre hL₁ σ).p.obj e'))
    have : E.IsEquivalence := h₁
    let e := E.objPreimage ⟨e', rfl⟩
    let i : e' ⟶ (localTransport hL₁ o).obj e.1 := (E.objObjPreimageIso ⟨e', rfl⟩).inv.1
    have := h₂ ((localFibre hL₂ ρ).p.obj ((localFibreMap hφ hL₁ hL₂ ρ).obj e.1))
    obtain ⟨n⟩ := nonempty_hom_of_map (localTransport hL₂ o)
      (m ≫ (localFibreMap hφ hL₁ hL₂ σ).map i ≫ (ε.app e.1).hom)
    exact (hb e.1 (e.2.symm ▸ he')).false n

end MainEquivalence
