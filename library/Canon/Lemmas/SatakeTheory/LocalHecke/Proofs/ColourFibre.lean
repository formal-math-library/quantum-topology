import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleObjectFibre

/-!
# Negated crystals as the fibre over a colour of Hecke kind

Let the chains over the identity of a colour of Hecke kind be equivalent to a prestack with an
involution that corresponds to the change of the sign of the root.  The crystals on the prestack
negated by the involution are then the fibre of the family of half-twisted sheaves over the tuple
with this colour alone.

## Main definitions and results

* `SatakeTheory.LocalHecke.colourToFibre`: the functor from negated crystals to the fibre.
* `SatakeTheory.LocalHecke.isEquivalence_colourToFibre`: it is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open LanglandsTheory.Sections (positionPoints positionBase)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, r = s)
  {Z : ClassicalPrestack k}
  (Φ : (localFibre hL (colourIdentity Y r)).toBasedCategory ⥤ᵇ Z.toBasedCategory)

variable (k H X r) in
/-- The value at a colour of the sections over a tuple. -/
abbrev colourValue : vertexSections (localOperations k H X) (localAlgebras k H X)
    (moduleFamilyProj k) (ComposableArrows.mk₀ Y) ⟶ sectionsOver (moduleFamilyProj k)
      (positionBase (localOperations k H X) (localAlgebras k H X) (ComposableArrows.mk₀ Y) r) :=
  valueAt (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) r

include hY in
/-- Sections over a tuple with one colour are those at it. -/
theorem isIso_colourValue : IsIso (colourValue k H X r) :=
  isIso_valueAt (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) (r := r) hY

/-- **Crystals on a prestack that the chains over a colour map to, as sections over the tuple with
this colour alone.** -/
def aloneSections : (Prestack.QCoh Z.deRham : SSet.{u + 1}) ⟶
    vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y) :=
  have := isIso_colourValue (k := k) (H := H) (X := X) hY
  colourSections hL Φ ≫ inv (colourValue k H X r)

/-- Their values at the colour are those of the crystals. -/
@[reassoc]
theorem aloneSections_colourValue :
    aloneSections hL hY Φ ≫ colourValue k H X r = colourSections hL Φ :=
  have := isIso_colourValue (k := k) (H := H) (X := X) hY
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id (colourValue k H X r))).trans (Category.comp_id _))

variable {Φ} (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
  (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)

include hΦ

/-- **They are all sections** when the chains are equivalent to the prestack. -/
theorem isEquivalence_aloneSections : IsEquivalence (aloneSections hL hY Φ) := by
  have := quasicategory_moduleBase k
  have := isIso_colourValue (k := k) (H := H) (X := X) hY
  have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
    (vertexBase (localOperations k H X) (localAlgebras k H X) (ComposableArrows.mk₀ Y))
  have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
    (positionBase (localOperations k H X) (localAlgebras k H X) (ComposableArrows.mk₀ Y) r)
  exact (isEquivalence_colourSections hL hΦ).comp
    (isEquivalence_of_isIso (inv (colourValue k H X r)))

variable (hr : (Y.colour r).isHecke = true) (γ : Z.baseCenter) (hγ : γ * γ = 1)
  (h : ∀ P, Φ.map ((colourCentre hL hr).1.app P) = γ.1.app (Φ.obj P))

include hr hγ h

/-- A crystal gives a half-twisted sheaf exactly when the involution negates it. -/
theorem isHalfTwisted_aloneSections_iff (N : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    IsHalfTwisted ((toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
        (ComposableArrows.mk₀ Y)).app _ ((aloneSections hL hY Φ).app _ N)) ↔
      ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy _ N e := by
  refine (isHalfTwisted_toFamily_iff _).trans (Iff.trans ⟨fun H => H r, fun H s => ?_⟩
    (isHalfTwistedAt_iff_isNegatedBy hL hΦ hr γ hγ h _ N ?_))
  · obtain rfl := hY s
    exact H
  · rw [← NatTrans.comp_app_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (aloneSections_colourValue hL hY Φ) _) N

omit hΦ hr hγ h in
variable (k H X) in
/-- The objects of the family of half-twisted sheaves among all. -/
abbrev halfTwistedObjects : Set ((localHeckeSheaves k H X) _⦋0⦌) :=
  {x | IsHalfTwisted x}

/-- **Negated crystals as half-twisted sheaves** over the tuple with a colour alone. -/
def colourToFibre : (Prestack.negatedSheaves Z.deRham (automorphismLoops γ.1.app) : SSet.{u + 1}) ⟶
    fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ Y) :=
  InfinityCat.fullMap (aloneSections hL hY Φ)
      (fun N hN => (isHalfTwisted_aloneSections_iff hL hY hΦ hr γ hγ h N).2 hN) ≫
    toFullFibre (halfTwistedObjects k H X) (ComposableArrows.mk₀ Y)

/-- **They are the fibre.** -/
theorem isEquivalence_colourToFibre : IsEquivalence (colourToFibre hL hY hΦ hr γ hγ h) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have hP := isClosedUnderEquivalences_isHalfTwisted (k := k) (H := H) (X := X)
  refine ((isEquivalence_aloneSections hL hY hΦ).fullMap (Set.ext fun N => ?_)
    fun _ _ g hg hb => hP.mem_of_sectionEdge hp.1 (ComposableArrows.mk₀ Y) _ _ g hg hb).comp
      (isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Y) hp)
  exact (isHalfTwisted_aloneSections_iff hL hY hΦ hr γ hγ h N).symm

end SatakeTheory.LocalHecke

end
