/-
The dual category is a fusion category when its monoidal opposite is.
-/
import Canon.Lemmas.TensorCat.Dual.MonoidalOppositeCat
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.TensorCat.ModuleEnd

/-!
# The dual category and its monoidal opposite

* `TensorCat.GroupTheoretical.isFusion_moduleEnd_of_mop`: the dual category of a module category
  is a fusion category when its monoidal opposite is one.
* `TensorCat.GroupTheoretical.isPointed_mop`: the monoidal opposite of a pointed category is
  pointed.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

universe w v₁ u₁ v₂ u₂ v u

namespace TensorCat.GroupTheoretical

section Pairing

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- An exact pairing of the monoidal opposite, read in the category with the factors exchanged. -/
@[instance_reducible]
def unmopPairing (X Y : Dᴹᵒᵖ) [ExactPairing X Y] : ExactPairing (unmop Y) (unmop X) where
  coevaluation' := (η_ X Y).unmop
  evaluation' := (ε_ X Y).unmop
  coevaluation_evaluation' := by
    exact congrArg Quiver.Hom.unmop (ExactPairing.evaluation_coevaluation X Y)
  evaluation_coevaluation' := by
    exact congrArg Quiver.Hom.unmop (ExactPairing.coevaluation_evaluation X Y)

/-- A category is rigid when its monoidal opposite is. -/
theorem nonempty_rigidCategory_of_mop (h : Nonempty (RigidCategory Dᴹᵒᵖ)) :
    Nonempty (RigidCategory D) := by
  obtain ⟨r⟩ := h
  exact ⟨{ rightDual := fun X =>
             { rightDual := unmop (ᘁ(mop X))
               exact := unmopPairing (ᘁ(mop X)) (mop X) }
           leftDual := fun X =>
             { leftDual := unmop ((mop X)ᘁ)
               exact := unmopPairing (mop X) ((mop X)ᘁ) } }⟩

end Pairing

section Fusion

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- The dual category of a module category is a fusion category when its monoidal opposite is
one. -/
theorem isFusion_moduleEnd_of_mop [h : IsFusion k (ModuleEnd k C M)ᴹᵒᵖ] :
    IsFusion k (ModuleEnd k C M) := by
  let e : (ModuleEnd k C M)ᴹᵒᵖ ≌ ModuleEnd k C M := unmopEquiv _
  have : e.functor.Additive := ⟨fun {_ _ _ _} => rfl⟩
  have : e.functor.Linear k := ⟨fun {_ _} _ _ => rfl⟩
  have hfa : IsFiniteAbelian k (ModuleEnd k C M) := IsFiniteAbelian.of_equivalence k e
  have hss : IsSemisimple (ModuleEnd k C M) := IsSemisimple.of_isEquivalence e.functor
  refine
    { toIsMultifusion :=
        { toIsMultitensor :=
            { toIsLocallyFinite := hfa.toIsLocallyFinite
              rigid := nonempty_rigidCategory_of_mop h.rigid
              monoidalPreadditiveB := inferInstance
              monoidalLinear := inferInstance }
          toIsSemisimple := hss
          enoughProjectives := hfa.enoughProjectives
          finite_simples := hfa.finite_simples }
      unit_end := ?_ }
  have hb := h.unit_end
  have hcomp : ∀ a : k,
      Quiver.Hom.unmop (X := 𝟙_ (ModuleEnd k C M)ᴹᵒᵖ) (Y := 𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)
        (algebraMap k (End (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)) a) =
      algebraMap k (End (𝟙_ (ModuleEnd k C M))) a := fun a => rfl
  constructor
  · intro a b hab
    apply hb.1
    apply Quiver.Hom.unmop_inj
    exact (hcomp a).trans (hab.trans (hcomp b).symm)
  · intro f
    obtain ⟨a, ha⟩ := hb.2 (Quiver.Hom.mop f)
    exact ⟨a, (hcomp a).symm.trans (congrArg Quiver.Hom.unmop ha)⟩

/-- The monoidal opposite of a pointed dual category is pointed. -/
theorem isPointed_mop (h : IsPointed (ModuleEnd k C M)) : IsPointed (ModuleEnd k C M)ᴹᵒᵖ := by
  intro X hX
  have : Simple (unmop X) := simple_obj (unmopEquiv (ModuleEnd k C M)).functor X
  obtain ⟨Y, _, hε, hη⟩ := h (unmop X) this
  exact IsInvertible.of_tensorIso (X := X) (Y := mop Y)
    ((mopEquiv (ModuleEnd k C M)).functor.mapIso (asIso (ε_ (unmop X) Y)))
    ((mopEquiv (ModuleEnd k C M)).functor.mapIso (asIso (η_ (unmop X) Y)).symm)

end Fusion

end TensorCat.GroupTheoretical
