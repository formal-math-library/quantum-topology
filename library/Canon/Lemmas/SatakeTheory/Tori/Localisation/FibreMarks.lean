import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReadings
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Labels under those of the module, as marks

The labelled operators over the module alone with `n` labels are the maps from these labels to
non-empty finite sets.  Their modules have `n` marked labels, and the operations between them keep
all labels.

## Main definitions

* `SatakeTheory.LabelledOperator.underModule`: the modules.
* `SatakeTheory.LabelledOperator.underMarks`: their marks.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.LabelledOperator

variable (n : ℕ)

/-- The modules whose labels are under those of the module alone. -/
abbrev underModule :
    proj.{u + 1}.Fiber (PlainOperator.moduleObject n) ⥤ HeckeActionOperad.{u + 1} :=
  Functor.Fiber.fiberInclusion ⋙ relabel ⋙ PlainOperator.toHecke

/-- The labels of the module mark labels under them. -/
def underMarks : ModuleMarks (underModule.{u} n) (ULift.{u} (Fin n)) where
  card_points S := congrArg (fun P : PlainOperator.{u + 1} => P.points.index.card) S.2
  card_scalars _ := rfl
  mark S i := S.1.label (Fin.cast (congrArg PlainOperator.size S.2).symm i.down)
  label_mark {S S'} f i := by
    have key : ∀ {P Q R : PlainOperator.{u + 1}} (hP : P = R) (hQ : Q = R) (φ : P ⟶ Q),
        φ = eqToHom hP ≫ 𝟙 R ≫ eqToHom hQ.symm → ∀ j : Fin R.size,
          HeckeActionOperad.Hom.label φ (Fin.cast (congrArg PlainOperator.size hP).symm j) =
            Fin.cast (congrArg PlainOperator.size hQ).symm j := by
      rintro _ Q _ rfl rfl φ h j
      obtain rfl : φ = 𝟙 Q := h.trans ((Category.id_comp _).trans (Category.id_comp _))
      rfl
    have := f.2
    exact (Hom.comm f.1 _).trans (congrArg S'.1.label
      (key S.2 S'.2 (proj.map f.1) (IsHomLift.fac' proj (𝟙 _) f.1) i.down))

/-- The operations keep all labels. -/
theorem keepsLabels_underModule :
    KeepsAllLabels (Operation.along (underModule.{u} n) HeckeActionOperad.toFinPtd) :=
  (underMarks n).keepsLabels (fun _ => Nat.succ_pos _) fun f => Hom.surjective f.1

end SatakeTheory.LabelledOperator

end
