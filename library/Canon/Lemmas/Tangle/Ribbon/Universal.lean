/-
The universal property of the presented ribbon category among dagger tortile categories.
-/
import Canon.Lemmas.Tangle.Ribbon.Dagger
import Canon.Lemmas.Tangle.Ribbon.Functor
import Canon.Lemmas.Tangle.Ribbon.TortileFunctors
import Canon.Lemmas.Tangle.Ribbon.UniquenessIso

/-!
# The presented ribbon category is the free dagger tortile category on one object

Let `D` be a dagger tortile category.  For each object `X` of `D` the diagrams of crossings, cups
and caps are evaluated in `D`, with `X` for the strands that point up and its dual for those that
point down.  This evaluation is a braided pivotal functor that respects adjoints.  A unitary
isomorphism between the values of two such functors at the strand that points up extends to exactly
one unitary monoidal isomorphism of the functors.

## Main definitions

* `TangleB.RibbonCat.daggerEval X`: the evaluation of diagrams at `X`.

## Main results

* `TangleB.RibbonCat.isUnitaryPivotal_daggerEval`: existence.
* `TangleB.RibbonCat.existsUnique_iso`: uniqueness.
-/

universe v u

open CategoryTheory MonoidalCategory PivotalCategory IsDaggerMonoidal
open PlaneTangle (IsUnitaryPivotal isUnitary_appIso)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TangleB.RibbonCat

instance : IsDaggerTortile RibbonCat where
  isUnitary_braiding := isUnitary_braiding
  isUnitary_braidedTwist := isUnitary_braidedTwist

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [LeftRigidCategory D]
  [PivotalCategory D] [DaggerCategory D] [BraidedCategory D] [IsDaggerTortile D]

attribute [local instance] PivotalCategory.pairing rightDuals

/-- The pairing of the dual of an object with the object, twisted by the twist, is the original
one. -/
theorem twistedPairing_twistIso (X : D) :
    TensorCat.twistedPairing (twistIso D) X = (inferInstance : ExactPairing (ᘁX : D) X) := by
  refine Checks.PivotalCategory.exactPairing_ext ?_
  have h := Pivotal.rightPartialTrace_braiding_hom_comp_evaluation X (ᘁX : D)
  rw [← braidedTwist_eq_rightPartialTrace] at h
  exact h

/-- The evaluation of diagrams, with a given object for the strands that point up and its dual for
those that point down. -/
def daggerEval (X : D) : RibbonCat ⥤ D := eval (isRibbon_twistIso D) X

variable (X : D)

instance : (daggerEval X).Braided where
  toMonoidal := inferInstanceAs (eval (isRibbon_twistIso D) X).Monoidal
  braided := braided_of_pt _ (μ_comp_eval_map_X _ X)

/-- The comparison isomorphisms of the evaluation are unitary. -/
theorem isUnitary_μ (v w : RibbonCat) : IsUnitary (μ (daggerEval X) v w) :=
  (isUnitary_appIso (valuationObj X) v.as.as w.as.as).inv

/-- The evaluation respects the adjoints of the cups. -/
theorem map_dagger_cup (s : Bool) :
    (daggerEval X).map (cup s)† = ((daggerEval X).map (cup s))† := by
  rw [dagger_cup]
  cases s
  · refine (valuation_map_cap'_false (twistIso D) X).trans ?_
    refine Eq.trans ?_ (congrArg (·†) (valuation_map_cup_false (twistIso D) X)).symm
    rw [twistedPairing_twistIso]
    change (ᘁX : D) ◁ (ρ_ X).hom ≫ ε_ X (ᘁX : D) = (η_ (ᘁX : D) X ≫ (ᘁX : D) ◁ (ρ_ X).inv)†
    rw [DaggerCategory.dagger_comp, dagger_whiskerLeft, (isUnitary_rightUnitor _).dagger_inv,
      IsDaggerPivotal.dagger_coevaluation]
    rfl
  · refine (valuation_map_cap'_true (twistIso D) X).trans ?_
    refine Eq.trans ?_ (congrArg (·†) (valuation_map_cup_true (twistIso D) X)).symm
    rw [twistedPairing_twistIso]
    change X ◁ (ρ_ (ᘁX : D)).hom ≫ ε_ (ᘁX : D) X = (η_ X (ᘁX : D) ≫ X ◁ (ρ_ (ᘁX : D)).inv)†
    rw [DaggerCategory.dagger_comp, dagger_whiskerLeft, (isUnitary_rightUnitor _).dagger_inv,
      ← dagger_evaluation, DaggerCategory.dagger_dagger]

/-- The evaluation respects the adjoints of the crossings. -/
theorem map_dagger_X (s t : Bool) :
    (daggerEval X).map (RibbonCat.X s t).hom† = ((daggerEval X).map (RibbonCat.X s t).hom)† := by
  have h : IsUnitary ((daggerEval X).mapIso (RibbonCat.X s t)).hom :=
    (congrArg IsUnitary (eval_map_X (isRibbon_twistIso D) X s t)).mpr
      ((isUnitary_μ X _ _).inv (e := Functor.Monoidal.μIso (daggerEval X) _ _) |>.comp
        ((IsDaggerBraided.isUnitary_braiding _ _).comp (isUnitary_μ X _ _)))
  exact (congrArg (daggerEval X).map (isUnitary_X s t).dagger_hom).trans h.dagger_hom.symm

/-- The evaluation respects adjoints. -/
theorem map_dagger {v w : RibbonCat} (f : v ⟶ w) :
    (daggerEval X).map f† = ((daggerEval X).map f)† := by
  let F := daggerEval X
  have hμ : ∀ v w, (μ F v w)† = δ F v w := fun v w =>
    (isUnitary_μ X v w).dagger_hom (e := Functor.Monoidal.μIso F v w)
  have hδ : ∀ v w, (δ F v w)† = μ F v w := fun v w =>
    (isUnitary_μ X v w).dagger_inv (e := Functor.Monoidal.μIso F v w)
  induction f using hom_induction_gen with
  | id w => simp
  | cross s t => exact map_dagger_X X s t
  | crossInv s t =>
    have h := congrArg (·†) (map_dagger_X X s t)
    rw [(isUnitary_X s t).dagger_hom, DaggerCategory.dagger_dagger] at h
    rw [(isUnitary_X s t).dagger_inv, h]
  | cup s => exact map_dagger_cup X s
  | cap s =>
    have h := congrArg (·†) (map_dagger_cup X (!s))
    rw [DaggerCategory.dagger_dagger] at h
    cases s <;> exact h.symm
  | whiskerLeft u f h =>
    change F.map _ = (F.map _)†
    rw [dagger_whiskerLeft, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft]
    simp only [DaggerCategory.dagger_comp, dagger_whiskerLeft, hμ, hδ, Category.assoc]
    rw [h]
  | whiskerRight f u h =>
    change F.map _ = (F.map _)†
    rw [dagger_whiskerRight, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight]
    simp only [DaggerCategory.dagger_comp, dagger_whiskerRight, hμ, hδ, Category.assoc]
    rw [h]
  | comp f g hf hg =>
    rw [DaggerCategory.dagger_comp, Functor.map_comp, Functor.map_comp, hf, hg,
      DaggerCategory.dagger_comp]

/-- The evaluation respects the twists. -/
theorem map_braidedTwist (w : RibbonCat) :
    (daggerEval X).map (braidedTwist w) = braidedTwist ((daggerEval X).obj w) := by
  have h := preservesTwist_of_pt (𝟭 RibbonCat) (isRibbon_twistIso RibbonCat).1
    (fun s => (braidedTwist_pt s).symm) w
  have h' := preservesTwist_of_pt (daggerEval X) (isRibbon_twistIso D).1
    (eval_map_curlR (isRibbon_twistIso D) X) w
  exact (congrArg (daggerEval X).map h.symm).trans h'

/-- The evaluation is a pivotal functor that respects adjoints. -/
theorem isUnitaryPivotal_daggerEval : IsUnitaryPivotal (daggerEval X) where
  isPivotal := (daggerEval X).isPivotal_iff_map_braidedTwist.mpr (map_braidedTwist X)
  map_dagger := map_dagger X
  isUnitary_ε := IsUnitary.id _
  isUnitary_μ := isUnitary_μ X

variable {F G : RibbonCat ⥤ D} [F.Braided] [G.Braided]

/-- A unitary isomorphism between the values of two functors at the strand that points up extends to
exactly one unitary monoidal isomorphism of the functors. -/
theorem existsUnique_iso (hF : IsUnitaryPivotal F) (hG : IsUnitaryPivotal G)
    (e : F.obj (pt true) ≅ G.obj (pt true)) (he : IsUnitary e.hom) :
    ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ (∀ w, IsUnitary (α.hom.app w)) ∧
      α.hom.app (pt true) = e.hom := by
  have hX (H : RibbonCat ⥤ D) [H.Braided] (s t : Bool) : H.map (RibbonCat.X s t).hom =
      δ H (pt s) (pt t) ≫ (β_ (H.obj (pt s)) (H.obj (pt t))).hom ≫ μ H (pt t) (pt s) := by
    rw [← braiding_pt_pt, Functor.map_braiding]
  have hθ (H : RibbonCat ⥤ D) [H.Braided] (hH : IsUnitaryPivotal H) :
      H.map (twistPt true).hom = braidedTwist (H.obj (pt true)) := by
    rw [← braidedTwist_pt]
    exact H.isPivotal_iff_map_braidedTwist.mp hH.isPivotal (pt true)
  let α : F ≅ G := isoNatIso e (hX F) (hX G) ((congrArg (· ≫ e.hom) (hθ F hF)).trans
    (((twistIso D).hom.naturality e.hom).symm.trans (congrArg (e.hom ≫ ·) (hθ G hG).symm)))
  have h : NatTrans.IsMonoidal α.hom := isoNatIso_isMonoidal e (hX F) (hX G) _
  exact ⟨α, ⟨h, hF.isUnitary_app hG (fun β γ _ _ => natTrans_ext_of_pt_true β γ) α he, rfl⟩,
    fun β ⟨_, _, hβ⟩ => Iso.ext (natTrans_ext_of_pt_true _ _ hβ)⟩

end TangleB.RibbonCat
