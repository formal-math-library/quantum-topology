/-
Mapping spaces out of the point, and their homotopy categories.
-/
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Mapping spaces out of the point

The mapping space `sHom Δ[0] X` of simplicial sets is isomorphic to `X`, so the homotopy category
of `sHom Δ[0] (nerve C)` is the category `C`. This file records the isomorphisms and reads off
which morphisms of these homotopy categories are isomorphisms.

## Main results

* `SSet.sHomStdSimplexZeroIso`: the isomorphism `sHom Δ[0] X ≅ X`.
* `SSet.hoSHomStdSimplexZeroNerveIso`: the isomorphism of categories between the homotopy category
  of `sHom Δ[0] (nerve C)` and `C`.
* `SSet.isIso_of_hoSHomStdSimplexZeroNerve`: over a category all of whose morphisms are
  invertible, every morphism of that homotopy category is an isomorphism.
* `SSet.exists_not_isIso_hoSHomStdSimplexZeroNerve`: a morphism of `C` with no morphism back
  gives a morphism of that homotopy category which is not an isomorphism.
* `SSet.isPullback_walkingIsoEdge`: the nerve of `[1]` is the intersection of the two copies of
  the coherent isomorphism in their union along the edge `zero ⟶ one`.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

/-- Restriction along an isomorphism `A ≅ A'` is an isomorphism of mapping spaces. -/
noncomputable def sHomIsoOfIso {A A' : SSet.{u}} (i : A ≅ A') (X : SSet.{u}) :
    sHom A' X ≅ sHom A X where
  hom := eHomWhiskerRight SSet i.hom X
  inv := eHomWhiskerRight SSet i.inv X
  hom_inv_id := by rw [← eHomWhiskerRight_comp, i.inv_hom_id, eHomWhiskerRight_id]
  inv_hom_id := by rw [← eHomWhiskerRight_comp, i.hom_inv_id, eHomWhiskerRight_id]

/-- The mapping space out of the point `Δ[0]` is the target. -/
noncomputable def sHomStdSimplexZeroIso (X : SSet.{u}) : sHom Δ[0] X ≅ X :=
  sHomIsoOfIso (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀) X ≪≫
    (MonoidalClosed.unitNatIso.app X).symm

/-- The homotopy category of the mapping space from the point to the nerve of `C` is `C`. -/
noncomputable def hoSHomStdSimplexZeroNerveIso (C : Type u) [Category.{u} C] :
    hoFunctor.obj (sHom Δ[0] (nerve C)) ≅ Cat.of C :=
  hoFunctor.mapIso (sHomStdSimplexZeroIso (nerve C)) ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of C)

/-- Over a category in which every morphism is invertible, every morphism of the homotopy
category of `sHom Δ[0] (nerve C)` is an isomorphism. -/
theorem isIso_of_hoSHomStdSimplexZeroNerve {C : Type u} [Category.{u} C]
    (hC : ∀ {c c' : C} (f : c ⟶ c'), IsIso f) {z z' : hoFunctor.obj (sHom Δ[0] (nerve C))}
    (w : z ⟶ z') : IsIso w :=
  have : IsIso ((Cat.equivOfIso (hoSHomStdSimplexZeroNerveIso C)).functor.map w) := hC _
  isIso_of_reflects_iso w (Cat.equivOfIso (hoSHomStdSimplexZeroNerveIso C)).functor

/-- A morphism `c ⟶ c'` of `C` with no morphism `c' ⟶ c` gives a morphism of the homotopy
category of `sHom Δ[0] (nerve C)` that is not an isomorphism. -/
theorem exists_not_isIso_hoSHomStdSimplexZeroNerve {C : Type u} [Category.{u} C] {c c' : C}
    (f : c ⟶ c') (h : IsEmpty (c' ⟶ c)) :
    ∃ (z z' : hoFunctor.obj (sHom Δ[0] (nerve C))) (w : z ⟶ z'), ¬ IsIso w := by
  let Θ := hoSHomStdSimplexZeroNerveIso C
  have hΘ (d : C) : Θ.hom.toFunctor.obj (Θ.inv.toFunctor.obj d) = d :=
    congr($(Θ.inv_hom_id).toFunctor.obj d)
  refine ⟨Θ.inv.toFunctor.obj c, Θ.inv.toFunctor.obj c', Θ.inv.toFunctor.map f, fun hw ↦ ?_⟩
  exact h.false (eqToHom (hΘ c').symm ≫ Θ.hom.toFunctor.map (inv (Θ.inv.toFunctor.map f)) ≫
    eqToHom (hΘ c))

/-- The functor `[1] ⥤ WalkingIso` picking out the isomorphism from `zero` to `one`. -/
def walkingIsoEdge : Fin 2 ⥤ WalkingIso.{0} :=
  Codiscrete.functor fun i ↦ ULift.up (decide (i = 1))

/-- The edge `zero ⟶ one` of the coherent isomorphism is a monomorphism from the nerve of
`[1]`. -/
instance mono_nerveMap_walkingIsoEdge : Mono (nerveMap walkingIsoEdge) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((nerveMap walkingIsoEdge).app n) := by
    refine (mono_iff_injective _).2 fun x y hxy ↦ ?_
    have hobj (i) : x.obj i = y.obj i := by
      have h := congrArg (fun a : ComposableArrows WalkingIso.{0} _ ↦ (a.obj i).as.down) hxy
      have h' : decide (x.obj i = 1) = decide (y.obj i = 1) := h
      generalize x.obj i = a at h' ⊢
      generalize y.obj i = b at h' ⊢
      revert a b
      decide
    exact CategoryTheory.Functor.ext hobj fun _ _ _ ↦ Subsingleton.elim _ _
  exact NatTrans.mono_of_mono_app _

/-- The union of two copies of the coherent isomorphism along the edge `zero ⟶ one`: the two
copies meet exactly in the nerve of `[1]`, that is, the square is a pullback of simplicial
sets. -/
theorem isPullback_walkingIsoEdge :
    IsPullback (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge)
      (pushout.inl (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge))
      (pushout.inr (nerveMap walkingIsoEdge) (nerveMap walkingIsoEdge)) :=
  Adhesive.isPullback_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)

end SSet
