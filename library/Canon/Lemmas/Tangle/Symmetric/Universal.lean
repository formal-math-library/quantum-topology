/-
The universal property of the presented symmetric category.
-/
import Canon.Lemmas.CategoryTheory.MonoidalQuotientFunctors
import Canon.Lemmas.Tangle.Ribbon.Universal
import Canon.Lemmas.Tangle.Symmetric.Dagger

/-!
# The presented symmetric category is free on one object

Let `D` be a dagger tortile category with symmetric braiding.  Then a braided functor from the
presented ribbon category to `D` does not distinguish a crossing from the opposite one.  So the
presented symmetric category has the universal property of the ribbon category among these `D`.

## Main definitions

* `TangleB.SymCat.daggerEval X`: the evaluation of diagrams at `X`.

## Main results

* `TangleB.SymCat.isUnitaryPivotal_daggerEval`: existence.
* `TangleB.SymCat.existsUnique_iso`: uniqueness.
-/

universe v u

open CategoryTheory MonoidalCategory PivotalCategory MonoidalQuotient
open PlaneTangle (IsUnitaryPivotal)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TangleB.SymCat

instance : IsDaggerTortile SymCat where
  isUnitary_braiding := isUnitary_braiding
  isUnitary_braidedTwist := isUnitary_braidedTwist

/-- A braided functor to a symmetric category carries opposite crossings to the same morphism. -/
theorem map_eq_of_flip {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    (F : RibbonCat ⥤ D) [F.Braided] ⦃v w : RibbonCat⦄ (f g : v ⟶ w) (h : Flip f g) :
    F.map f = F.map g := by
  cases h with | mk s t =>
  rw [← cancel_mono (F.map (RibbonCat.X t s).hom), ← F.map_comp, ← F.map_comp, Iso.inv_hom_id,
    F.map_id, ← RibbonCat.braiding_pt_pt, ← RibbonCat.braiding_pt_pt, F.map_comp,
    Functor.map_braiding, Functor.map_braiding]
  simp

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [LeftRigidCategory D]
  [PivotalCategory D] [DaggerCategory D] [SymmetricCategory D] [IsDaggerTortile D]

/-- The evaluation of diagrams, with a given object for the strands that point up and its dual for
those that point down. -/
def daggerEval (X : D) : SymCat ⥤ D :=
  lift (RibbonCat.daggerEval X) (map_eq_of_flip (RibbonCat.daggerEval X))

instance (X : D) : (daggerEval X).Braided where
  toMonoidal := inferInstanceAs
    (lift (RibbonCat.daggerEval X) (map_eq_of_flip (RibbonCat.daggerEval X))).Monoidal
  braided v w := Functor.LaxBraided.braided (F := RibbonCat.daggerEval X) v.as w.as

/-- The evaluation is a pivotal functor that respects adjoints. -/
theorem isUnitaryPivotal_daggerEval (X : D) : IsUnitaryPivotal (daggerEval X) where
  isPivotal := (daggerEval X).isPivotal_iff_map_braidedTwist.mpr fun w =>
    RibbonCat.map_braidedTwist X w.as
  map_dagger f := by
    induction f using hom_induction with | _ f =>
    exact RibbonCat.map_dagger X f
  isUnitary_ε := IsUnitary.id _
  isUnitary_μ v w := RibbonCat.isUnitary_μ X v.as w.as

/-- The composite of the projection with a braided pivotal functor that respects adjoints is again
one. -/
theorem isUnitaryPivotal_proj_comp {F : SymCat ⥤ D} [F.Braided] (h : IsUnitaryPivotal F) :
    IsUnitaryPivotal (proj ⋙ F) where
  isPivotal := (proj ⋙ F).isPivotal_iff_map_braidedTwist.mpr fun w =>
    F.isPivotal_iff_map_braidedTwist.mp h.isPivotal (proj.obj w)
  map_dagger f := h.map_dagger (proj.map f)
  isUnitary_ε := by
    rw [ε_functor_comp]
    exact h.isUnitary_ε
  isUnitary_μ v w := by
    rw [μ_functor_comp]
    exact h.isUnitary_μ _ _

variable {F G : SymCat ⥤ D} [F.Braided] [G.Braided]

/-- A unitary isomorphism between the values of two functors at the strand that points up extends to
exactly one unitary monoidal isomorphism of the functors. -/
theorem existsUnique_iso (hF : IsUnitaryPivotal F) (hG : IsUnitaryPivotal G)
    (e : F.obj (proj.obj (RibbonCat.pt true)) ≅ G.obj (proj.obj (RibbonCat.pt true)))
    (he : IsUnitary e.hom) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ (∀ w, IsUnitary (α.hom.app w)) ∧
      α.hom.app (proj.obj (RibbonCat.pt true)) = e.hom := by
  obtain ⟨α, ⟨h₁, h₂, h₃⟩, h⟩ := RibbonCat.existsUnique_iso (isUnitaryPivotal_proj_comp hF)
    (isUnitaryPivotal_proj_comp hG) e he
  refine ⟨isoOfFunctorComp α, ⟨isMonoidal_isoOfFunctorComp α, fun w => h₂ w.as, h₃⟩,
    fun β ⟨h₁', h₂', h₃'⟩ => ?_⟩
  have h' := h (Functor.isoWhiskerLeft proj β)
    ⟨inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft proj β.hom)),
      fun w => h₂' (proj.obj w), h₃'⟩
  ext w
  exact congrArg (fun γ : proj ⋙ F ≅ proj ⋙ G => γ.hom.app w.as) h'

end TangleB.SymCat
