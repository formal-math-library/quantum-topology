import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.RightComplete.CompletionSuspension
import Canon.Lemmas.InfinityCat.Stable.SquaresOpposite
import Canon.Lemmas.InfinityTwo.CoreCompleteness
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletionInvariance
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FullyFaithfulChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMap

/-!
# The objects of a lift to chains

A lift of a family of diagrams to chains has objects in the fibre at the start of the shape. Up to
equivalence they depend only on the path component of the lift, and every object of the fibre
occurs.

## Main definition

* `Supplements.chainObject`

## Main results

* `Supplements.nonempty_iso_chainObject`, `Supplements.exists_chainObject`
* `Supplements.IsFreeCocompletion.op_fullSubcomplex_ι`: a full subcategory on the values of a free
  cocompletion of opposites.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat
open SSet (hoObj)

noncomputable section

namespace Supplements

section Chains

variable {A : Type (u + 1)} [Category.{u} A] {V W : SSet.{u + 1}} [SSet.Quasicategory V]
  (F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V) {w : W ⟶ V} (hw : IsCoCartesianFibration w)
  (x : (nerve A).Elements) (K : Fin 3 → SimplexCategory)
  (i : (SSet.stdSimplex.{u + 1}.obj (K 2)) _⦋0⦌)

/-- The object at the vertex `i` of a lift to chains, in the fibre at the start of the shape. -/
def chainObject (z : (((chainLifts F w).obj x).obj (op K)) _⦋0⦌) :
    (fibre w (startValue F x (op K)) : SSet.{u + 1}) _⦋0⦌ :=
  (SSet.evalAt (fibre w (startValue F x (op K)) : SSet.{u + 1}) i).app _
    ((chainAtStart F x (op K) hw).app _ z).1

/-- It is the value of the lift. -/
theorem chainObject_val (z : (((chainLifts F w).obj x).obj (op K)) _⦋0⦌) :
    (chainObject F hw x K i z).1 = chainValue F w x K i z := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (chainAtStart_comp F x (op K) hw) (op ⦋0⦌)) z
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.NerveCube.ihom_map_evalAt (fibre w _).ι i) _) _).symm.trans
      ((congrArg (fun c => (SSet.evalAt W i).app _ c.1.1) h).trans ?_)
  exact congrArg (fun t => (SSet.evalAt W i).app _
    (z.1.app (op ⦋0⦌) (shapeStart (x, (initFunctor 2).op.obj (op K)), t)).1.1)
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

/-- Lifts in one path component have equivalent objects. -/
theorem nonempty_iso_chainObject {z z' : (((chainLifts F w).obj x).obj (op K)) _⦋0⦌}
    (h : SSet.π₀.mk z = SSet.π₀.mk z') :
    Nonempty (hoObj (chainObject F hw x K i z) ≅ hoObj (chainObject F hw x K i z')) := by
  have := hw.1
  exact nonempty_iso_hoObj_app (SSet.evalAt _ i) ((AdditionalLemmas.InfinityTwo.vertexIso_iff _ _).2
    (congrArg (SSet.mapπ₀ (chainAtStart F x (op K) hw)) h))

/-- Every object of the fibre is equivalent to that of a lift. -/
theorem exists_chainObject (c : (fibre w (startValue F x (op K)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ z, Nonempty (hoObj (chainObject F hw x K i z) ≅ hoObj c) := by
  have := hw.1
  let d := (MonoidalClosed.curry (snd (SSet.stdSimplex.{u + 1}.obj (K 2))
    (fibre w (startValue F x (op K)) : SSet.{u + 1}))).app _ c
  obtain ⟨z, hz⟩ := (isWeakEquivalence_chainAtStart F x (op K) hw).bijective_mapπ₀.2
    (SSet.π₀.mk ⟨d, vertex_mem_core _ _⟩)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  have hd : (SSet.evalAt (fibre w (startValue F x (op K)) : SSet.{u + 1}) i).app _ d = c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show MonoidalClosed.curry (snd _ _) ≫
      SSet.evalAt (fibre w (startValue F x (op K)) : SSet.{u + 1}) i = 𝟙 _ by
        rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]) (op ⦋0⦌)) c
  have h := nonempty_iso_hoObj_app (SSet.evalAt _ i)
    ((AdditionalLemmas.InfinityTwo.vertexIso_iff ((chainAtStart F x (op K) hw).app _ z) ⟨d, _⟩).2 hz)
  exact ⟨z, hd ▸ h⟩

end Chains

/-- Equivalent objects are equivalent in the opposite. -/
theorem nonempty_iso_op {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (h : Nonempty (hoObj x ≅ hoObj y)) : Nonempty
      (hoObj (SSet.opObjEquiv.symm x : X.op _⦋0⦌) ≅ hoObj (SSet.opObjEquiv.symm y)) := by
  have : SSet.Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨e⟩ := h
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq e.hom
  have h := (isInvertibleEdge_opEdge_iff f).2
    ((isInvertibleEdge_iff_isIso_class f).2 (hf ▸ e.isIso_hom))
  exact ⟨(@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class (opEdge f)).1 h)).symm⟩

/-- If a fully faithful functor is a free cocompletion of opposites, so is the inclusion of a full
subcategory whose objects are its values up to equivalence. -/
theorem IsFreeCocompletion.op_fullSubcomplex_ι {C X : SSet.{u}} [SSet.Quasicategory C]
    [SSet.Quasicategory X] {j : C ⟶ X} (h : IsFreeCocompletion.{w} (SSet.opFunctor.map j))
    (hj : InfinityCat.IsFullyFaithful j) {O : Set (X _⦋0⦌)}
    (hO : ∀ x ∈ O, ∃ c : C _⦋0⦌, Nonempty (hoObj (j.app _ c) ≅ hoObj x))
    (hC : ∀ c : C _⦋0⦌, ∃ x ∈ O, Nonempty (hoObj (j.app _ c) ≅ hoObj x)) :
    IsFreeCocompletion.{w} (SSet.opFunctor.map (InfinityCat.fullSubcomplex X O).ι) := by
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have h' : IsFreeCocompletion.{w} (InfinityCat.fullSubcomplex X.op
      {y | SSet.opObjEquiv y ∈ O}).ι := by
    refine h.fullSubcomplex_ι hj.op (fun y hy => ?_) fun c => ?_
    · obtain ⟨c, e⟩ := hO _ hy
      exact ⟨SSet.opObjEquiv.symm c, nonempty_iso_op e⟩
    · obtain ⟨x, hx, e⟩ := hC (SSet.opObjEquiv c)
      exact ⟨SSet.opObjEquiv.symm x, hx, nonempty_iso_op e⟩
  obtain ⟨e, he, hι⟩ := exists_isIso_opFullSubcomplex (Iso.refl X.op) (P := O)
    (Q := {y | SSet.opObjEquiv y ∈ O}) fun _ => Iff.rfl
  have : SSet.Quasicategory (InfinityCat.fullSubcomplex X O : SSet.{u}).op :=
    have := quasicategory_fullSubcomplex (X := X) O
    SSet.JoyalHorn.quasicategory_op
  have key := (comp_left_iff (isEquivalence_of_isIso e)).2 h'
  rwa [hι, Iso.refl_hom, Category.comp_id] at key

end Supplements

end
