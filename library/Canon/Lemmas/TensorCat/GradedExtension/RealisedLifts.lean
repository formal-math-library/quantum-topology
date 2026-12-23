/-
The lifts that a graded extension realises.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.RealisationLift
import Canon.Lemmas.TensorCat.GradedExtension.ExistsRealisation

/-!
# The lifts that a graded extension realises

A `G`-extension of `C` determines a monoidal functor from `G` to the categorical group `BrPic(C)`
up to isomorphism, by the components `E_g`: the functors that it realises are those isomorphic to
one of them, and each takes `g` to the class of `E_g`.

## Main results

* `TensorCat.GradedExtension.Realisation.classifyingHom_eq`: the classes of the objects.
* `TensorCat.GradedExtension.exists_forall_nonempty_realisation_iff`: the functors.
-/

namespace TensorCat.GradedExtension

open CategoryTheory FurtherTheory.GradedExtension

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {P : Type u} [Category.{v} P] [MonoidalCategory P] {S : BrauerPicardPresentation k C P}

/-- A realised functor takes `g` to the class of the component `E_g`. -/
theorem Realisation.classifyingHom_eq {T : MonoidalFunctor (Discrete G) P}
    {E : GradedExtension C G} (R : E.Realisation S T) (g : G) :
    classifyingHom E g = BrauerPicardClasses.mk (S.obj (T.obj ⟨g⟩)) := by
  have hf : (intoTotal (R.comp g)).Full := R.comp_full g
  have hf' : (intoTotal (R.comp g)).Faithful := R.comp_faithful g
  obtain ⟨F, ⟨i⟩⟩ := exists_comp_componentIncl_iso (R.comp g) fun x =>
    (R.comp_essImage g _).2 (Functor.obj_mem_essImage (intoTotal (R.comp g)) x)
  have h : BrauerPicardClasses.mk (S.obj (T.obj ⟨g⟩)) =
      BrauerPicardClasses.mk ⟨E.component g, E.isInvertible_component g⟩ :=
    Quot.sound ⟨F, isEquivalence_of_comp_componentIncl i fun x => (R.comp_essImage g x).1⟩
  exact h.symm

variable (S) in
/-- **An extension realises exactly one monoidal functor to `BrPic(C)`** up to isomorphism. -/
theorem exists_forall_nonempty_realisation_iff [IsCategoricalGroup P] (E : GradedExtension C G) :
    ∃ T : MonoidalFunctor (Discrete G) P,
      (∀ g, BrauerPicardClasses.mk (S.obj (T.obj ⟨g⟩)) = classifyingHom E g) ∧
        ∀ T', Nonempty (E.Realisation S T') ↔ Nonempty (T' ≅ T) := by
  obtain ⟨T, ⟨R⟩⟩ := E.exists_realisation S
  exact ⟨T, fun g => (R.classifyingHom_eq g).symm, fun T' =>
    ⟨fun ⟨R'⟩ => nonempty_iso_of_realisation R' R, fun ⟨e⟩ => nonempty_realisation_of_iso e R⟩⟩

end TensorCat.GradedExtension
