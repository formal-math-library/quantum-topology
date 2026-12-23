import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.LoopsGroupNerve
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Two points over the nerve of a group

The nerve of a group `G` has one vertex, and the homotopy fibre product of this vertex with itself
is the space of loops, whose path components correspond to the elements of `G`. So the pullback
square of the vertex with itself, whose corner is a point, is a homotopy pullback square only if `G`
is trivial.

## Main results

* `Supplements.GroupNerve.subsingleton_of_isHomotopyPullback_groupNerve`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Supplements.GroupNerve

open HigherCat HigherCat.GroupNerve

variable {G : Type u} [Group G] (p q : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G))

/-- The element of the group that a loop of its nerve carries. -/
noncomputable def loopElt (v : (hoPullback p q) _⦋0⦌) : G :=
  pathElt (MonoidalClosed.uncurry (hoPullback.path p q)) v

/-- The loops at the two ends of an edge of the space of loops carry the same element. -/
theorem loopElt_δ (α : (hoPullback p q) _⦋1⦌) :
    loopElt p q ((hoPullback p q).δ 1 α) = loopElt p q ((hoPullback p q).δ 0 α) := by
  refine pathElt_eq_of_incl ?_ ?_ α
  · intro β
    rw [show pathSpace.incl _ 0 ≫ MonoidalClosed.uncurry (hoPullback.path p q) =
        hoPullback.fst p q ≫ p by rw [← pathSpace.comp_ev, hoPullback.condition₀]]
    exact elt_app_of_factors _ _ _
  · intro β
    rw [show pathSpace.incl _ 1 ≫ MonoidalClosed.uncurry (hoPullback.path p q) =
        hoPullback.snd p q ≫ q by rw [← pathSpace.comp_ev, hoPullback.condition₁]]
    exact elt_app_of_factors _ _ _

/-- The point of the space of loops given by an element `g` of the group. -/
noncomputable def loopOf (g : G) : (hoPullback p q) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (𝟙 _) (𝟙 _)
    (pathSpace.ofHom (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star G)
      (X₁ := SingleObj.star G) g))) (hom_point_ext _ _) (hom_point_ext _ _))

/-- The loop given by `g` carries the element `g`. -/
theorem loopElt_loopOf (g : G) : loopElt p q (loopOf p q g) = g := by
  rw [loopElt, loopOf, pathElt_yonedaEquiv, ← MonoidalClosed.uncurry_natural_left,
    hoPullback.mk_path, pathSpace.ofHom, MonoidalClosed.uncurry_curry, lift_fst_assoc,
    Category.id_comp]
  exact (congrArg elt (Equiv.apply_symm_apply _ _)).trans (elt_mk₁ g)

/-- **Two points over the nerve of a group.**  If the square with a point as its corner, over two
points of the nerve of `G`, is a homotopy pullback square, then `G` is trivial. -/
theorem subsingleton_of_isHomotopyPullback_groupNerve
    (h : IsHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) p q) : Subsingleton G := by
  have := kanComplex_nerve_of_groupoid (SingleObj G)
  have := kanComplex_stdSimplex_zero.{u}
  have hb := h.isWeakEquivalence_lift.bijective_mapπ₀.2
  have hs : ∀ x y : SSet.π₀ (hoPullback p q), x = y := by
    intro x y
    obtain ⟨x, rfl⟩ := hb x
    obtain ⟨y, rfl⟩ := hb y
    induction x with | _ x
    induction y with | _ y
    rw [SSet.yonedaEquiv.symm.injective (SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))]
  let c : SSet.π₀ (hoPullback p q) → G := SSet.π₀.lift (loopElt p q) fun _ _ e =>
    (congrArg (loopElt p q) e.src_eq).symm.trans
      ((loopElt_δ p q e.edge).trans (congrArg (loopElt p q) e.tgt_eq))
  refine ⟨fun g g' => ?_⟩
  rw [← loopElt_loopOf p q g, ← loopElt_loopOf p q g']
  exact congrArg c (hs (SSet.π₀.mk (loopOf p q g)) (SSet.π₀.mk (loopOf p q g')))

end Supplements.GroupNerve
