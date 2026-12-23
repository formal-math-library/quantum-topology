import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.CorrespondenceFibre

/-!
# Pullback of the objects given by sections along a space

Sections along a space with a map from the points over the identity of a tuple with one position are
objects of the fibre over the tuple.  Pullback of the family along a map of spaces over the
operations takes them to the objects given by the same sections and the composed map.

## Main results

* `SatakeTheory.ofSections_pullback`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' K : SSet.{w}} {X : O}
  {r : Fin (π.obj X).card}

variable (hr : ∀ s, s = r) (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {ω' : W' ⟶ nerve (Operation π)}
  {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β) (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
  {q : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω' ⟶ pullback (SSet.const _) ω}
  (hq : q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g)

include hβ hj hq in
/-- The composed map lies over the base. -/
theorem pulledPoints_base : (q ≫ j) ≫ a = pullback.snd _ _ ≫ β' := by
  rw [Category.assoc, hj, ← Category.assoc, hq, Category.assoc, hβ]

/-- The value of the pullback at a simplex. -/
theorem correspondencePullback_app {d : SimplexCategoryᵒᵖ} (σ : ComposableArrows O d.unop.len)
    {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s) :
    (correspondenceFamily.pullback p g hω hβ).app d ⟨σ, s, hs⟩ =
      ⟨σ, partPoints.map g hω σ ≫ s, hs.comp_map p g hω hβ⟩ :=
  rfl

/-- The simplices given by sections. -/
theorem ofSections_app {d : SimplexCategoryᵒᵖ}
    (x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}).obj d) :
    (correspondenceFamily.ofSections hr ω β p a j hj).app d x =
      ⟨constChain X d.unop.len, sectionsToSimplex hr ω p a j x,
        isCorrespondenceSection_sectionsToSimplex hr ω β p a j hj x⟩ :=
  rfl

include hq in
/-- The points with their levels under a map of spaces. -/
theorem map_toSpace (n : ℕ) :
    partPoints.map g hω _ ≫ partPoints.toSpace hr ω j n = partPoints.toSpace hr ω' (q ≫ j) n := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ (pullback.lift_fst_assoc _ _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (pullback.hom_ext
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)).trans (Category.assoc _ _ _))
  rw [Category.assoc, Category.assoc, hq, partPoints.toIdentity, partPoints.toIdentity,
    pullback.lift_snd, pullback.lift_snd_assoc, partPoints.map, pullback.lift_snd]

/-- **Pullback takes objects given by sections to objects given by these sections.** -/
theorem ofSections_pullback :
    correspondenceFamily.ofSections hr ω β p a j hj ≫ correspondenceFamily.pullback p g hω hβ =
      correspondenceFamily.ofSections hr ω' β' p a (q ≫ j)
        (pulledPoints_base ω β a j hj g hβ hq) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rw [NatTrans.comp_app_apply, ofSections_app, ofSections_app, correspondencePullback_app]
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_toSpace hr ω j g hω hq _))

end SatakeTheory

end
