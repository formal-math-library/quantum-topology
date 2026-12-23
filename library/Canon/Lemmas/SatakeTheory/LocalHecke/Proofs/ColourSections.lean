import Canon.Lemmas.LanglandsTheory.Family.RetractedPosition
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSigns
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# Sections of the local family at a colour of Hecke kind

Let the chains over the identity of a colour be equivalent to a prestack.  At this colour of any
tuple the crystals on the prestack are then the sections of the family of all sheaves on the local
Hecke spaces, and a sheaf over a tuple is half-twisted exactly when at each colour of Hecke kind its
crystal is negated by the change of the sign of the root.

## Main definitions and results

* `SatakeTheory.LocalHecke.colourSections`: the functor from crystals to sections, with
  `isEquivalence_colourSections`.
* `SatakeTheory.LocalHecke.isHalfTwisted_toFamily_iff`: the half twist at the positions of a tuple.
* `SatakeTheory.LocalHecke.isHalfTwistedAt_iff_isNegatedBy`: the half twist of a crystal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open LanglandsTheory.Sections (positionPoints positionBase toParts toParts_bijective)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- The algebra of a dg point of the local spaces. -/
abbrev localAlgebras : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ DGAlgebra k :=
  pullback.snd _ _

section HalfTwist

variable {σ₀ : ComposableArrows FactorisationOperad.{u + 1} 0}
  (v : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    σ₀) _⦋0⦌)

/-- The values of the sections at a position are negated at the loops that change the sign of the
root. -/
def IsHalfTwistedAt (r : Fin (FactorisationOperad.toFinPtd.obj (σ₀.obj 0)).card) : Prop :=
  ∀ e : (positionPoints (localOperations k H X) σ₀ r) _⦋1⦌,
    IsNegationLoop ((pullback.snd _ _ : positionPoints (localOperations k H X) σ₀ r ⟶ _).app _ e) →
      Prestack.IsNegationEdge
        ((operationPoints.base (localOperations k H X) (localAlgebras k H X) _).app _
          ((positionPoints (localOperations k H X) σ₀ r).δ 1 e))
        ((toParts (localOperations k H X) σ₀ r ≫ sectionValue v).app _
          ((positionPoints (localOperations k H X) σ₀ r).δ 1 e))
        ((toParts (localOperations k H X) σ₀ r ≫ sectionValue v).app _ e)

/-- **A sheaf over a tuple is half-twisted exactly when it is at every position.** -/
theorem isHalfTwisted_toFamily_iff :
    IsHalfTwisted ((toFamily (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) σ₀).app _ v) ↔ ∀ r, IsHalfTwistedAt v r := by
  let P := partPoints (localOperations k H X) (constantChain σ₀ 0)
  let Q : P ⟶ _ := pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ 0)))
    (localOperations k H X)
  let R : P ⟶ dgPointsOver _ := pullback.snd
    (nerveMap (SubOperation.toOperation (constantChain σ₀ 0))) (localOperations k H X)
  let M := fun (s : P ⟶ moduleFamily k) (e : P _⦋1⦌) =>
    Prestack.IsNegationEdge ((R ≫ localAlgebras k H X).app _ (P.δ 1 e)) (s.app _ (P.δ 1 e))
      (s.app _ e)
  refine (Iff.of_eq (congrArg (fun s => ∀ e, Q.app _ e = (nerve (SubOperation
      FactorisationOperad.toFinPtd (constantChain σ₀ 0))).σ 0 ((nerve _).δ 1 (Q.app _ e)) →
    IsNegationLoop (R.app _ e) → M s e) (LanglandsSpectral.toFibre_app_vertex v)) :
      IsHalfTwisted ((toFamily (localOperations k H X) (localAlgebras k H X)
        (moduleFamilyProj k) σ₀).app _ v) ↔ _).trans ?_
  have hR : ∀ r (e : (positionPoints (localOperations k H X) σ₀ r) _⦋1⦌),
      R.app _ ((toParts (localOperations k H X) σ₀ r).app _ e) =
        (pullback.snd _ _ : positionPoints (localOperations k H X) σ₀ r ⟶ _).app _ e :=
    fun r e => ConcreteCategory.congr_hom (NatTrans.congr_app (show
      toParts (localOperations k H X) σ₀ r ≫ R = pullback.snd _ _ from pullback.lift_snd _ _ _) _) e
  have key : ∀ r (e : (positionPoints (localOperations k H X) σ₀ r) _⦋1⦌),
      M (sectionValue v) ((toParts (localOperations k H X) σ₀ r).app _ e) ↔
        Prestack.IsNegationEdge
        ((operationPoints.base (localOperations k H X) (localAlgebras k H X) _).app _
          ((positionPoints (localOperations k H X) σ₀ r).δ 1 e))
        ((toParts (localOperations k H X) σ₀ r ≫ sectionValue v).app _
          ((positionPoints (localOperations k H X) σ₀ r).δ 1 e))
        ((toParts (localOperations k H X) σ₀ r ≫ sectionValue v).app _ e) := fun r e => by
    rw [← toParts_snd_base]
    dsimp only [M]
    rw [← δ_naturality_apply (toParts (localOperations k H X) σ₀ r) 1 e]
    rfl
  constructor
  · intro h r e he
    have hQ : toParts (localOperations k H X) σ₀ r ≫ Q =
        SSet.const (nerveEquiv.symm (Sections.positionPart σ₀ r)) :=
      (pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)
    let c : (nerve (SubOperation FactorisationOperad.toFinPtd (constantChain σ₀ 0))) _⦋0⦌ :=
      nerveEquiv.symm (Sections.positionPart σ₀ r)
    have hc : Q.app _ ((toParts (localOperations k H X) σ₀ r).app _ e) =
        (nerve (SubOperation FactorisationOperad.toFinPtd (constantChain σ₀ 0))).σ 0 c :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hQ (op ⦋1⦌)) e).trans
        (const_app_one_eq_σ _ _)
    exact (key r e).1 (h _ (Hecke.eq_σ_δ_of_eq_σ hc) ((hR r e).symm ▸ he))
  · intro h e hq he
    obtain ⟨⟨⟨r⟩, e⟩, rfl⟩ := (toParts_bijective (localOperations k H X) σ₀ (op ⦋1⦌)).2 e
    exact (key r e).2 (h r e ((hR r e) ▸ he))

end HalfTwist

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} {Z : ClassicalPrestack k}
  (Φ : (localFibre hL (colourIdentity Y r)).toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- **Crystals on a prestack that the chains over a colour map to, as sections at the colour.** -/
def colourSections :
    (Prestack.QCoh Z.deRham : SSet.{u + 1}) ⟶ sectionsOver (moduleFamilyProj k)
      (positionBase (localOperations k H X) (localAlgebras k H X) (ComposableArrows.mk₀ Y) r) :=
  positionSections (moduleFamilyProj k) (localMap hL Φ) (fibreMap_algebra _ _ Φ)

variable {Φ} (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
  (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)

include hΦ in
/-- **The sections at a colour are crystals** on a prestack that its chains are equivalent to. -/
theorem isEquivalence_colourSections : IsEquivalence (colourSections hL Φ) := by
  have := quasicategory_moduleBase k
  exact isEquivalence_positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
    (σ₀ := ComposableArrows.mk₀ Y) (r := r) (localMap hL Φ) (fibreMap_algebra _ _ Φ)
    (innerFibration_moduleFamilyProj k)
    (descends_fibreMap _ _ Φ (innerFibration_moduleFamilyProj k) hΦ)

variable (Φ) in
/-- The values of the sections at a colour are those of the crystal. -/
theorem sectionValue_colourSections (N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    sectionValue ((colourSections hL Φ).app _ N) =
      localMap hL Φ ≫ Prestack.sectionMap _ N :=
  (sectionValue_positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
    (σ₀ := ComposableArrows.mk₀ Y) (r := r) (localMap hL Φ) (fibreMap_algebra _ _ Φ) N).trans
      (_ ≫= (Prestack.sectionMap_eq_qcohFamily N).symm)

include hΦ in
/-- **Sections are half-twisted at a colour exactly when their crystal there is.** -/
theorem isHalfTwistedAt_iff_isNegatedBy (hr : (Y.colour r).isHecke = true) (γ : Z.baseCenter)
    (hγ : γ * γ = 1) (h : ∀ P, Φ.map ((colourCentre hL hr).1.app P) = γ.1.app (Φ.obj P))
    (v : (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)) _⦋0⦌)
    (N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌)
    (hv : (valueAt _ _ _ _ r).app _ v = (colourSections hL Φ).app _ N) :
    IsHalfTwistedAt v r ↔ ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy _ N e := by
  refine Iff.trans ?_ (isNegatedBy_localMap_iff hL hr Φ hΦ γ hγ h N)
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  have hs : toParts (localOperations k H X) (ComposableArrows.mk₀ Y) r ≫ sectionValue v =
      localMap hL Φ ≫ Prestack.sectionMap _ N := by
    rw [← sectionValue_colourSections, ← hv]
    exact (sectionValue_restriction _ rfl v).symm
  refine Iff.trans (Iff.of_eq ?_) (ModuleFibre.isNegationEdge_comp_iff (localMap hL Φ)
    (fibreMap_algebra _ _ Φ) N e)
  exact congrArg (fun s : operationPoints (localOperations k H X) (colourIdentity Y r) ⟶
      moduleFamily k => Prestack.IsNegationEdge
        ((operationPoints.base (localOperations k H X) (localAlgebras k H X)
          (colourIdentity Y r)).app _ ((operationPoints (localOperations k H X)
            (colourIdentity Y r)).δ 1 e))
        (s.app _ ((operationPoints (localOperations k H X) (colourIdentity Y r)).δ 1 e))
        (s.app _ e)) hs

end SatakeTheory.LocalHecke

end
