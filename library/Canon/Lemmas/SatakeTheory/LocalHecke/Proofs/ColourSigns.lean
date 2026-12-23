import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptChains
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.NegationHomotopy
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LocalTwistKept
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts
import Canon.Lemmas.SatakeTheory.LocalHecke.FibreMap
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.NegatedPullback

/-!
# The half twist at a colour of Hecke kind

Over the identity of a colour of Hecke kind a chain has one root.  Changing its sign is an
involution of the chains over this identity, and its loops are those at which the half twist is
asked.

## Main definitions and results

* `SatakeTheory.LocalHecke.colourCentre`: the involution.
* `SatakeTheory.LocalHecke.mem_automorphismLoops_colourCentre_iff`: its loops.
* `SatakeTheory.LocalHecke.isNegatedBy_localMap_iff`: the half twist in a prestack that the chains
  are equivalent to.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The prestack of chains with roots over an operation. -/
abbrev localFibre (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) ρ

/-- The dg points of the chains over an operation are those of the local spaces over it. -/
abbrev localSpaceIso [CharZero k] (ρ : FactorisationOperation.{u + 1}) :
    (Prestack.dgPoints (localFibre hL ρ).deRham : SSet.{u + 1}) ≅
      operationPoints (localOperations k H X) ρ :=
  fibreSpaceIso (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    (isPullback_localChains k H X) (leftFibrations_localPoints hL) ρ

variable {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}

/-- The identity of a tuple of colours at one of them. -/
abbrev colourIdentity (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    FactorisationOperation.{u + 1} :=
  ⟨Y, Y, 𝟙 Y, r⟩

variable (hr : (Y.colour r).isHecke = true)

/-- The change of the sign of the root of the chains over the identity of a colour. -/
def colourCentre : (localFibre hL (colourIdentity Y r)).baseCenter :=
  fibreSign (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (fun b => markNeg b.1 r)
    (fun b => toBase_map_markNeg b.1 r) fun φ => markNeg_fibre_naturality r hr φ

theorem colourCentre_mul_self : colourCentre hL hr * colourCentre hL hr = 1 :=
  Subtype.ext (NatTrans.ext (funext fun b =>
    Functor.Fiber.hom_ext (markNeg_comp_self b.1 r)))

variable [CharZero k]

/-- **The loops of the involution are those where the half twist is asked.** -/
theorem mem_automorphismLoops_colourCentre_iff
    (e : (Prestack.dgPoints (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋1⦌) :
    e ∈ automorphismLoops (colourCentre hL hr).1.app ↔
      IsNegationLoop ((pullback.snd _ (localOperations k H X)).app _
        ((localSpaceIso hL (colourIdentity Y r)).hom.app _ e)) := by
  constructor
  · intro he
    rw [exists_eq_pointLoop _ _ (colourCentre_mul_self hL hr) he]
    exact isNegationLoop_signLoop hL rfl hr rfl (fun φ => markNeg_fibre_naturality r hr φ) _
  · rintro ⟨-, hR, A, g, hg, hA⟩
    have hchains := ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
        (leftFibrations_localPoints hL) (colourIdentity Y r)) (op ⦋1⦌)) e
    have hop : A.chain.operation = colourIdentity Y r := by
      rw [← show (e.1.1.1.1.obj 0).1 = A from
        CategoryTheory.Functor.congr_obj (hchains.symm.trans hA) 0]
      exact (e.1.1.1.1.obj 0).2
    rw [eq_markNeg_of_isNegation hg fun D => hasMark_of_hom_eq_id hop D] at hA
    obtain ⟨v, hv⟩ := exists_signLoop_eq (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) (colourIdentity Y r) (fun b => toBase_map_markNeg b.1 r)
      (fun φ => markNeg_fibre_naturality r hr φ) (fun b => markNeg_comp_self b.1 r) _ hR A _ hA
      (fun b h => by
        obtain ⟨b, hb⟩ := b
        change b = _ at h
        subst h
        simp)
    have he := congrArg ((localSpaceIso hL (colourIdentity Y r)).inv.app _) hv
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Iso.hom_inv_id] at he
    exact (show _ = e from he) ▸
      pointLoop_mem_automorphismLoops _ _ (colourCentre_mul_self hL hr) v

variable {Z : ClassicalPrestack k}
  (Φ : (localFibre hL (colourIdentity Y r)).toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The dg points over an operation in a prestack that its chains map to. -/
abbrev localMap {ρ : FactorisationOperation.{u + 1}}
    (Φ : (localFibre hL ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    operationPoints (localOperations k H X) ρ ⟶ (Prestack.dgPoints Z.deRham : SSet.{u + 1}) :=
  fibreMap (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) Φ

/-- **The half twist in a prestack that the chains are equivalent to**: a crystal is negated at the
loops that change the sign of the root exactly when it is negated by their image. -/
theorem isNegatedBy_localMap_iff
    (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
    (γ : Z.baseCenter) (hγ : γ * γ = 1)
    (h : ∀ P, Φ.map ((colourCentre hL hr).1.app P) = γ.1.app (Φ.obj P))
    (N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    (∀ e : (operationPoints (localOperations k H X) (colourIdentity Y r)) _⦋1⦌,
      IsNegationLoop ((pullback.snd _ (localOperations k H X)).app _ e) →
        Prestack.IsNegatedBy Z.deRham N ((localMap hL Φ).app _ e)) ↔
      ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy Z.deRham N e := by
  have key : ∀ e, (localMap hL Φ).app (op ⦋1⦌) ((localSpaceIso hL (colourIdentity Y r)).hom.app _ e)
      = (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Φ)).app _ e := fun e => by
    rw [← NatTrans.comp_app_apply, localMap, fibreSpaceIso_hom_fibreMap]
  refine Iff.trans ?_ (ModuleFibre.isNegatedBy_underlyingPullback_iff hΦ (colourCentre hL hr) γ
    (colourCentre_mul_self hL hr) hγ h N)
  constructor
  · intro H e he
    rw [NegationHomotopy.isNegatedBy_underlyingPullback, ← key]
    exact H _ ((mem_automorphismLoops_colourCentre_iff hL hr e).1 he)
  · intro H e he
    obtain ⟨e, rfl⟩ : ∃ e', (localSpaceIso hL (colourIdentity Y r)).hom.app (op ⦋1⦌) e' = e :=
      ⟨_, ConcreteCategory.congr_hom
        (NatTrans.congr_app (localSpaceIso hL (colourIdentity Y r)).inv_hom_id _) e⟩
    rw [key, ← NegationHomotopy.isNegatedBy_underlyingPullback]
    exact H e ((mem_automorphismLoops_colourCentre_iff hL hr e).2 he)

end SatakeTheory.LocalHecke

end
