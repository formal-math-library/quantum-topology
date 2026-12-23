import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKeptOnCurve
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.SignKept
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.NegationHomotopy
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.NegatedPullback
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationSpace

/-!
# The half twist on the curve over an operation

The change of the signs of all roots on the curve is an involution of the chains over an operation
with the module as output.  Its loops are those at which the half twist on the curve is asked.

## Main results

* `SatakeTheory.ModuleFibre.mem_automorphismLoops_curveCentre_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (ρ : ModuleOperation.{u + 1})

/-- The change of the signs of all roots on the curve, on the chains over an operation. -/
def curveCentre : (chainFibre hG ρ).baseCenter :=
  fibreSign (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (fun b => (curveSign χ hχ).app b.1)
    (fun b => toBase_map_curveSign χ hχ b.1) fun φ => ((curveSign χ hχ).naturality φ.1).symm

theorem curveCentre_mul_self : curveCentre hG ρ * curveCentre hG ρ = 1 :=
  Subtype.ext (NatTrans.ext (funext fun a =>
    Functor.Fiber.hom_ext (curveSign_comp_self χ hχ a.1)))

/-- **The loops of the involution are those where the half twist on the curve is asked.** -/
theorem mem_automorphismLoops_curveCentre_iff
    (e : (Prestack.dgPoints (chainFibre hG ρ).deRham : SSet.{u + 1}) _⦋1⦌) :
    e ∈ automorphismLoops (curveCentre hG ρ).1.app ↔
      IsGlobalNegationLoop χ hχ ((pullback.snd _ (globalOperations χ hχ)).app _
        ((chainSpaceIso hG ρ).hom.app _ e)) := by
  have hchains := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) (ModuleOperation.toOperation.obj ρ)) (op ⦋1⦌)) e
  have halg := ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
      (leftFibrations_globalPoints hG) (ModuleOperation.toOperation.obj ρ)) (op ⦋1⦌)) e
  constructor
  · rintro ⟨P, a, R, h₁, h₂⟩
    obtain ⟨A, hA⟩ := exists_eq_left χ hχ P.1 (by
      rw [show ((HeckeChain.toBase χ hχ).obj P.1).1 = ModuleOperation.toOperation.obj ρ from P.2]
      rfl)
    refine isGlobalNegationLoop_of_chains χ hχ (globalOperations_operationPoints χ hχ _)
      (halg.trans h₂) (A := A) (hchains.trans ?_)
    refine (congrArg (fun z => z.1 ⋙ Functor.Fiber.fiberInclusion) h₁).trans ?_
    rw [← hA]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · intro h
    obtain ⟨⟨R, hR⟩, A, hA⟩ := exists_dgPointChains_eq_curveSign χ hχ h
    have h₂ : e.1.2 = (DGAlgebra k).σ 0 R := halg.symm.trans hR
    have h₁ : e.1.1.1.2 = (animatedAlgebras k).σ 0 ((toAnimated k).app _ R) :=
      (e.2 : (fst _ _ ≫ (chainFibre hG ρ).deRham.proj).app _ e.1 =
        (snd _ _ ≫ toAnimated k).app _ e.1).trans
          ((congrArg ((toAnimated k).app _) h₂).trans (σ_naturality_apply (toAnimated k) 0 R))
    let τ : ComposableArrows (chainFibre hG ρ).obj 1 := e.1.1.1.1
    have hτ : τ ⋙ Functor.Fiber.fiberInclusion =
        ComposableArrows.mk₁ ((curveSign χ hχ).app (Collage.left A)) := hchains.symm.trans hA
    refine ⟨τ.obj 0, (toAnimated k).app _ R, R, Prod.ext ?_ h₁, h₂⟩
    refine eq_mk₁_of_comp_eq Functor.Fiber.fiberInclusion
      (fun _ _ h => Functor.Fiber.fiberInclusion_obj_inj h) τ _ hτ _ fun h => ?_
    have key : ∀ (b : (chainFibre hG ρ).obj) (h : b.1 = Collage.left A),
        (curveSign χ hχ).app (Collage.left A) =
          eqToHom h.symm ≫ ((curveCentre hG ρ).1.app b).1 ≫ eqToHom h := by
      rintro ⟨b, hb⟩ h
      change b = _ at h
      subst h
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact key _ h

variable [CharZero k] {ρ} {Z : ClassicalPrestack k}
  {Φ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- **The half twist on the curve in a prestack that the chains are equivalent to**: a crystal is
negated at the loops that change the signs of the roots exactly when it is negated by their
image. -/
theorem isNegatedBy_operationMap_iff
    (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
    (γ : Z.baseCenter) (hγ : γ * γ = 1)
    (h : ∀ (a : (rootedCurveFibre L ρ).obj) (f : a ⟶ a), RootedGlobalChain.IsNegation f.1 →
      Φ.map f = γ.1.app (Φ.obj a))
    (N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ e : (operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ)) _⦋1⦌,
      IsGlobalNegationLoop χ hχ ((pullback.snd _ (globalOperations χ hχ)).app _ e) →
        Prestack.IsNegatedBy Z.deRham N ((operationMap hG Φ).app _ e)) ↔
      ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy Z.deRham N e := by
  have hβ : ∀ P, ((chainProjection hG ρ).comp Φ).map ((curveCentre hG ρ).1.app P) =
      γ.1.app (((chainProjection hG ρ).comp Φ).obj P) := by
    rintro ⟨A | B | s, hP⟩
    · exact h _ _ (isNegation_curveNeg A)
    · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom hP)).elim
    · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom hP)).elim
  have hΨ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq ((chainProjection hG ρ).comp Φ) R)).IsEquivalence :=
    fun R hR => isEquivalence_fibre_curveProjection_comp χ hχ _
      (existsUnique_factor_of_leftFibrations hG) ρ Φ R (hΦ R hR)
  refine Iff.trans ?_ (isNegatedBy_underlyingPullback_iff hΨ (curveCentre hG ρ) γ
    (curveCentre_mul_self hG ρ) hγ hβ N)
  constructor
  · intro H e he
    rw [NegationHomotopy.isNegatedBy_underlyingPullback, ← operationMap_app_chainSpaceIso]
    exact H _ ((mem_automorphismLoops_curveCentre_iff hG ρ e).1 he)
  · intro H e he
    obtain ⟨e, rfl⟩ : ∃ e', (chainSpaceIso hG ρ).hom.app (op ⦋1⦌) e' = e :=
      ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app (chainSpaceIso hG ρ).inv_hom_id _) e⟩
    rw [operationMap_app_chainSpaceIso, ← NegationHomotopy.isNegatedBy_underlyingPullback]
    exact H e ((mem_automorphismLoops_curveCentre_iff hG ρ e).2 he)

end SatakeTheory.ModuleFibre

end
