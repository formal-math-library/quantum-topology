import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistAtTuple
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections

/-!
# Half-twisted crystals as the fibre over the module

Half-twisted crystals on bundles with a root and a tuple of points are the fibre of the automorphic
family over the module with as many labels.

## Main definitions and results

* `SatakeTheory.ModuleFibre.tupleSections`: crystals as sections over the module.
* `SatakeTheory.ModuleFibre.crystalsToFibre`: half-twisted crystals in the fibre.
* `SatakeTheory.ModuleFibre.isEquivalence_crystalsToFibre`: they are equivalent to it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open LanglandsTheory.Sections (positionPoints positionBase)

namespace SatakeTheory

/-- Sections over a tuple with one position are those at the position. -/
theorem isIso_valueAt {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {B E W : SSet.{u}}
    (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{u}) (σ₀ : ComposableArrows O 0)
    {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ s, r = s) : IsIso (valueAt ω β p σ₀ r) := by
  obtain ⟨G, hG⟩ := exists_hom_vertexSections (ω := ω) (β := β) (p := p) (σ₀ := σ₀) fun s =>
    eqToHom (congrArg (fun s => (sectionsOver p (positionBase ω β σ₀ s) : SSet.{u})) (hr s))
  have h : G ≫ valueAt ω β p σ₀ r = 𝟙 _ := hG r
  refine ⟨G, vertexSections_hom_ext fun s => ?_, h⟩
  obtain rfl := hr s
  rw [Category.assoc, h, Category.id_comp, Category.comp_id]

namespace ModuleFibre

/-- The tuple of the module with a number of labels alone. -/
abbrev moduleTuple (m : ℕ) : ComposableArrows HeckeActionOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (HeckeActionOperad.moduleObject m)

/-- Its position. -/
abbrev tuplePosition (m : ℕ) :
    Fin (HeckeActionOperad.toFinPtd.obj ((moduleTuple.{u} m).obj 0)).card :=
  ModuleOperation.modulePosition (HeckeActionOperad.moduleObject.{u + 1} m)

/-- It has no other. -/
theorem eq_tuplePosition {m : ℕ}
    (s : Fin (HeckeActionOperad.toFinPtd.obj ((moduleTuple.{u} m).obj 0)).card) :
    tuplePosition.{u} m = s :=
  Subsingleton.elim (α := Fin 1) _ s

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (m : ℕ)

/-- The value at the module of the sections over it. -/
abbrev moduleValue (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (m : ℕ) :
    vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (moduleTuple m) ⟶
      sectionsOver (moduleFamilyProj k) (positionBase (globalOperations χ hχ)
        (globalAlgebras χ hχ) (moduleTuple m) (tuplePosition.{u} m)) :=
  valueAt _ _ _ _ (tuplePosition.{u} m)

/-- Sections over the module are those at its position. -/
instance isIso_moduleValue (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    IsIso (moduleValue χ hχ m) :=
  isIso_valueAt _ _ _ _ eq_tuplePosition

variable [CharZero k]

/-- **Crystals on bundles with a root and a tuple of points as sections over the module.** -/
def tupleSections : (Prestack.QCoh (rootedTuples L m).deRham : SSet.{u + 1}) ⟶
    vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (moduleTuple m) :=
  moduleSections hG (HeckeActionOperad.moduleObject m) ≫ inv (moduleValue χ hχ m)

/-- Their values at the module are the crystals. -/
@[reassoc]
theorem tupleSections_moduleValue :
    tupleSections hG m ≫ moduleValue χ hχ m =
      moduleSections hG (HeckeActionOperad.moduleObject m) :=
  (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (IsIso.inv_hom_id (moduleValue χ hχ m))).trans (Category.comp_id _))

/-- **They are all sections over the module.** -/
theorem isEquivalence_tupleSections : IsEquivalence (tupleSections hG m) := by
  have := quasicategory_moduleBase k
  have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
    (vertexBase (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleTuple m))
  have := quasicategory_sectionsOver (innerFibration_moduleFamilyProj k)
    (positionBase (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleTuple m)
      (tuplePosition.{u} m))
  exact (isEquivalence_moduleSections hG _).comp (isEquivalence_of_isIso (inv (moduleValue χ hχ m)))

/-- The objects of the automorphic family among all sheaves. -/
abbrev automorphicObjects (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    Set ((globalHeckeSheaves χ hχ) _⦋0⦌) :=
  {x | IsHalfTwistedOnCurve χ hχ x ∧
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x)}

/-- A crystal gives an object of the automorphic family exactly when it is half-twisted. -/
theorem toFamily_tupleSections_mem_iff
    (N : (Prestack.QCoh (rootedTuples L m).deRham : SSet.{u + 1}) _⦋0⦌) :
    (toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (moduleTuple m)).app _ ((tupleSections hG m).app _ N) ∈ automorphicObjects χ hχ ↔
      ∀ e ∈ automorphismLoops (prodNeg L (pointsStack X (ULift.{u} (Fin m)))),
        Prestack.IsNegatedBy _ N e := by
  refine Iff.trans ⟨And.left, fun h => ⟨h, isHalfTwisted_keepColours_moduleObject χ hχ rfl⟩⟩
    (isHalfTwistedOnCurve_toFamily_iff_isNegatedBy hG (HeckeActionOperad.moduleObject m) _ N ?_)
  rw [← NatTrans.comp_app_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (tupleSections_moduleValue hG m) _) N

/-- **Half-twisted crystals on bundles with a tuple of points** as objects of the automorphic
family over the module with their labels. -/
def crystalsToFibre : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin m))) : SSet.{u + 1}) ⟶
    fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple m) :=
  InfinityCat.fullMap (tupleSections hG m)
      (fun N h => (toFamily_tupleSections_mem_iff hG m N).2 h) ≫
    toFullFibre (automorphicObjects χ hχ) (moduleTuple m)

/-- Among all sheaves they are the sections over the module. -/
theorem crystalsToFibre_ι :
    crystalsToFibre hG m ≫ (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple m)).ι ≫
        (globalAutomorphicFamily χ hχ).ι =
      (halfTwistedProd L (pointsStack X (ULift.{u} (Fin m)))).ι ≫ tupleSections hG m ≫
        toFamily _ _ _ (moduleTuple m) :=
  rfl

/-- **They are the fibre.** -/
theorem isEquivalence_crystalsToFibre : IsEquivalence (crystalsToFibre hG m) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_globalOperations χ hχ hG) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have hP := isClosedUnderEquivalences_globalAutomorphic χ hχ
  refine ((isEquivalence_tupleSections hG m).fullMap (Set.ext fun N => ?_)
    fun _ _ g hg hb => hP.mem_of_sectionEdge hp.1 (moduleTuple m) _ _ g hg hb).comp
      (isEquivalence_toFullFibre hP (moduleTuple m) hp)
  exact (toFamily_tupleSections_mem_iff hG m N).symm

end ModuleFibre

end SatakeTheory
end
