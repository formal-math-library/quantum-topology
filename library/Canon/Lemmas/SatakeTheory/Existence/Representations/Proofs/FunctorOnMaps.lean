import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.WholeTuples
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# The one-label functor of representations on maps

The monoidal functor from representations to the sheaves over one label takes representations to
their sheaves, with their maps, and restricts these to the points over the label.

## Main definitions

* `SatakeTheory.repObjects`: representations as objects over the set with one point.

## Main results

* `SatakeTheory.nonempty_toFiber_iso`: the functor from representations to the objects over one label.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral LanglandsStatement DerivedGeometry
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} {g : nerve (ComoduleTuple k H) ⟶ Q}

/-- The objects over the set with one point that representations give. -/
def repObjects (hg : g ≫ q = ComoduleTuple.proj k H) :
    nerve (FDComod.{u, u} k H) ⟶ (fibre q (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (StepTuple.ofRepFunctor ⋙ StepTuple.toTuple) ≫ g)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hg).trans
      (by ext; exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl))))

/-- These objects among the tuples. -/
theorem repObjects_ι (hg : g ≫ q = ComoduleTuple.proj k H) : repObjects hg ≫ (fibre q _).ι =
    nerveMap (StepTuple.ofRepFunctor ⋙ StepTuple.toTuple) ≫ g :=
  Subcomplex.lift_ι _ _

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {V : W.Subcomplex}
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto ω V).obj (op ⦋n⦌))

/-- **Representations over one step** as tuples over constant chains. -/
theorem nerveMap_ofRepFunctor_toChainObjects (hg : g ≫ q = ComoduleTuple.proj k H) :
    nerveMap StepTuple.ofRepFunctor ≫ StepTuple.toChainObjects hV g hg =
      repObjects hg ≫ wholeTuples ω V q (hV (σ := wholeVertex 0) fun _ _ => rfl) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, StepTuple.toChainObjects_toChain, Category.assoc, wholeTuples_toChain]
    refine Eq.trans ?_ (SSet.comp_const _ _).symm
    refine (cancel_mono (chainsInto ω V).ι).1 (Eq.trans ?_ (SSet.const_comp _ _).symm)
    ext
    exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl
  · rw [Category.assoc, StepTuple.toChainObjects_toObject, Category.assoc, wholeTuples_toObject,
      repObjects_ι]
    rfl

/-- The functor to the objects over one label is known from its values. -/
theorem OneLabelFunctor.toFiber_eq {C 𝒳 : Type*} [Category* C] [MonoidalCategory C] [Category* 𝒳]
    {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {F : OneLabelFunctor C P} {Ψ : C ⥤ P.Fiber (steps 1)}
    (h : F.toFunctor = Ψ ⋙ Functor.Fiber.fiberInclusion) : F.toFiber = Ψ := by
  obtain ⟨T⟩ := F
  subst h
  rfl

variable {B E Z : SSet.{u + 1}} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}} {b : Z ⟶ B}
  (ev : (V : SSet.{u + 1}) ⟶ Z) [Quasicategory (B ⊗ NFin.{u + 1})] (hp : IsCoCartesianFibration p)
  (hq : IsCoCartesianFibration (coCartesianSectionsProj p (b ▷ NFin.{u + 1})))
  (hev : ev ≫ b = V.ι ≫ β)
  {g : nerve (ComoduleTuple k H) ⟶ (coCartesianSections p (b ▷ NFin.{u + 1}) : SSet.{u + 1})}
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) g)
  [Quasicategory (correspondenceFamily ω β p)]
  (hEc : ∀ x : (chainObjects ω V (coCartesianSectionsProj p (b ▷ NFin.{u + 1}))) _⦋1⦌,
    IsCoCartesianEdge (coCartesianSectionsProj p (b ▷ NFin.{u + 1}))
      ((chainObjects.toObject _).app _ x) → IsCoCartesianEdge (correspondenceFamily.proj ω β p)
        ((evaluatedFamily ev (leafRestriction hq) hp hev (leafRestriction_comp hq)
          (isCoCartesianEdge_leafRestriction hq)).app _ x))
  (ha : HasStepTuples (indexFunctor (correspondenceFamily.proj ω β p)))

/-- **The functor to the objects over one label**, on maps: objects over the set with one point
are restricted to the points over the label. -/
theorem nonempty_toFiber_iso {R : (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1}))
      (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶ vertexSections ω β p (wholeVertex 0)}
    (hR : partPoints ω (constantChain (wholeVertex 0) 0) ◁ R ≫ vertexFamily ω β p (wholeVertex 0) =
      (partPoints.toPart (hV (σ := wholeVertex 0) fun _ _ => rfl) ≫ ev) ▷ _ ≫
        MarkedPair.sectionFamily p (b ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) :
    Nonempty ((StepTuple.toFamily hV hg (evaluatedFamily ev (leafRestriction hq) hp hev
        (leafRestriction_comp hq) (isCoCartesianEdge_leafRestriction hq)) rfl hEc ha).toFiber ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map (repObjects hg.1)) ⋙
        mapHomotopyCategory ((truncation 2).map (R ≫ toFibre ω β p (wholeVertex 0))) ⋙
          fibreToFiber (correspondenceFamily.proj ω β p) (nerveEquiv.symm (steps.{u + 1} 1))) := by
  have := hq.1
  have : Quasicategory (fibre (coCartesianSectionsProj p (b ▷ NFin.{u + 1})) (NFin.pt.{u + 1} 1) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  let T := R ≫ toFibre ω β p (wholeVertex 0)
  obtain ⟨i⟩ := (areNaturallyEquivalent_leafSelf hq 0).symm.nonempty_iso_hoFunctor
  let K := fibreToFiber (correspondenceFamily.proj ω β p) (nerveEquiv.symm (steps.{u + 1} 1))
  let M := mapHomotopyCategory ((truncation 2).map (repObjects hg.1))
  let N := mapHomotopyCategory ((truncation 2).map T)
  have e := OneLabelFunctor.toFiber_eq (F := StepTuple.toFamily hV hg (evaluatedFamily ev
    (leafRestriction hq) hp hev (leafRestriction_comp hq) (isCoCartesianEdge_leafRestriction hq))
      rfl hEc ha) (Ψ := nerveToHo ⋙ M ⋙ (hoFunctor.map (leafSelf hq 0)).toFunctor ⋙ N ⋙ K) ?_
  · exact ⟨eqToIso e ≪≫ Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerLeft M
      (Functor.isoWhiskerRight (i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
        (N ⋙ K) ≪≫ Functor.leftUnitor _))⟩
  have h := (reassoc_of% nerveMap_ofRepFunctor_toChainObjects hV hg.1)
    (evaluatedFamily ev (leafRestriction hq) hp hev (leafRestriction_comp hq)
      (isCoCartesianEdge_leafRestriction hq))
  have h' := wholeTuples_evaluatedFamily ev (leafRestriction hq) hp hev
    (leafRestriction_comp hq) (isCoCartesianEdge_leafRestriction hq)
      (hV (σ := wholeVertex 0) fun _ _ => rfl) (leafSelf_ι hq 0) hR
  have hT : T ≫ (fibre _ _).ι = R ≫ toFamily ω β p (wholeVertex 0) :=
    (Category.assoc _ _ _).trans (congrArg (R ≫ ·) (Subcomplex.lift_ι _ range_toFamily_le))
  have hM := (mapHomotopyCategory_comp (repObjects hg.1) (leafSelf hq 0 ≫ T ≫ (fibre _ _).ι)).trans
    (congrArg (M ⋙ ·) ((mapHomotopyCategory_comp (leafSelf hq 0) (T ≫ (fibre _ _).ι)).trans
      (congrArg (mapHomotopyCategory ((truncation 2).map (leafSelf hq 0)) ⋙ ·)
        (mapHomotopyCategory_comp T (fibre _ _).ι))))
  have hF := h.trans (congrArg (repObjects hg.1 ≫ ·) (h'.trans
    (congrArg (leafSelf hq 0 ≫ ·) hT.symm)))
  exact (comp_nerveToHo_map StepTuple.ofRepFunctor _).trans (congrArg (nerveToHo ⋙ ·)
    ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f)) hF).trans hM))

end SatakeTheory
