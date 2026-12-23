import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementPushes
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourLifts

/-!
# Framed chains over operations with the same colours

Maps of operations that forget inputs and keep the colours of the others keep the chains of
modifications with roots and their frames.  So transport of framed chains along them is an
equivalence.

## Main results

* `SatakeTheory.exists_elementBackLift`, `SatakeTheory.exists_chainBackLift`: backward lifts.
* `SatakeTheory.isEquivalence_hoPullback_localTransport`: chains with roots.
* `SatakeTheory.isEquivalence_fiber_framedTransport`: framed chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback fiberInclusion_comp_eq)

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)} {ρ σ : FactorisationOperation.{u + 1}}
  {o : ρ ⟶ σ}

/-- **Chains with elements lift backwards** where the chains do and the elements of a chain are
those of its image. -/
theorem exists_elementBackLift (hF : ∀ ⦃a b : RootedChainPoint.{u, u + 1} k H X⦄ (m : a ⟶ b),
      IsMapOver (RootedChainPoint.toBase k H X) o m → Function.Bijective (F.map m))
    {b : F.Elements} (hb : ∃ (a : RootedChainPoint.{u, u + 1} k H X) (m : a ⟶ b.1),
      IsMapOver (RootedChainPoint.toBase k H X) o m ∧
        ∀ (a' : RootedChainPoint.{u, u + 1} k H X) (g : a' ⟶ b.1),
          IsMapOver (RootedChainPoint.toBase k H X) o g →
            ∃! χ : a' ⟶ a, IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) χ ∧ χ ≫ m = g) :
    ∃ (a : F.Elements) (m : a ⟶ b), IsMapOver (elementBase F) o m ∧
      ∀ (a' : F.Elements) (g : a' ⟶ b), IsMapOver (elementBase F) o g →
        ∃! χ : a' ⟶ a, IsMapOver (elementBase F) (𝟙 ρ) χ ∧ χ ≫ m = g := by
  obtain ⟨a, m, hm, hu⟩ := hb
  obtain ⟨s, hs⟩ := (hF m hm).2 b.2
  refine ⟨⟨a, s⟩, CategoryOfElements.homMk _ _ m hs, hm, fun a' g hg => ?_⟩
  obtain ⟨χ, ⟨hχ, h⟩, hχu⟩ := hu a'.1 g.1 hg
  refine ⟨CategoryOfElements.homMk _ _ χ ((hF m hm).1 ?_), ⟨hχ, CategoryOfElements.ext _ _ _ h⟩,
    fun χ' h' => CategoryOfElements.ext _ _ _ (hχu χ'.1 ⟨h'.1, congrArg Subtype.val h'.2⟩)⟩
  exact (Functor.map_comp_apply F _ _ _).symm.trans
    ((congrArg (fun g => F.map g a'.2) h).trans (g.2.trans hs.symm))

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
  (h : KeepsColours o.pre) (h' : KeepsColours o.post)

include hL hH h h'

/-- **Chains with roots lift backwards** along maps that keep the colours. -/
theorem exists_chainBackLift {b : RootedChainPoint.{u, u + 1} k H X}
    (hb : ((RootedChainPoint.toBase k H X).obj b).1 = σ) :
    ∃ (a : RootedChainPoint.{u, u + 1} k H X) (m : a ⟶ b),
      IsMapOver (RootedChainPoint.toBase k H X) o m ∧
        ∀ (a' : RootedChainPoint.{u, u + 1} k H X) (g : a' ⟶ b),
          IsMapOver (RootedChainPoint.toBase k H X) o g →
            ∃! χ : a' ⟶ a, IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) χ ∧ χ ≫ m = g := by
  obtain ⟨x, m, hm⟩ := exists_isStronglyCartesian_of_keepsColours hH hL b (Arrow.mk o) ⟨h, h'⟩ hb
  refine ⟨x, m, KeepsSteps.isMapOver_of_isHomLift hm.toIsHomLift, fun a' g hg => ?_⟩
  let w : ((ρ, b.chain.algebra) : OperationWithAlgebra k) ⟶ (σ, b.chain.algebra) :=
    (o, 𝟙 b.chain.algebra)
  have hg' : (RootedChainPoint.toBase k H X).IsHomLift w g :=
    KeepsSteps.isHomLift_of_isMapOver hg rfl
  have hm' : (RootedChainPoint.toBase k H X).IsStronglyCartesian w m := hm
  have hR := IsHomLift.domain_eq (RootedChainPoint.toBase k H X) w m
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := Functor.IsCartesian.universal_property
    (p := RootedChainPoint.toBase k H X) (f := w) (φ := m) g
  exact ⟨χ, ⟨KeepsSteps.isMapOver_of_isHomLift h₁, h₂⟩, fun χ' ⟨h₁', h₂'⟩ =>
    hu χ' ⟨KeepsSteps.isHomLift_of_isMapOver h₁' (congrArg Prod.snd hR), h₂'⟩⟩

/-- **Pullback of crystals along transport of chains** is an equivalence for maps that keep the
colours. -/
theorem isEquivalence_hoPullback_localTransport :
    (hoPullback (localTransport hL o)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap _
    fun R _ => isEquivalence_fiber_operationTransport_of_backLift
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) o R
        fun _ hb _ => exists_chainBackLift hL hH h h' hb)

/-- **Transport of framed chains** along maps that keep the colours is an equivalence. -/
theorem isEquivalence_fiber_framedTransport (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (elementTransport hL (startFrames k H X) o) R)).IsEquivalence :=
  isEquivalence_fiber_operationTransport_of_backLift
    (exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL _))
    (existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL _)) o R fun _ hb _ =>
      exists_elementBackLift (fun {_ _} _ hm => bijective_startFrames_map
        (keepsFrames_of_keepsColours h h') hm) (exists_chainBackLift hL hH h h' hb)

end SatakeTheory

end
