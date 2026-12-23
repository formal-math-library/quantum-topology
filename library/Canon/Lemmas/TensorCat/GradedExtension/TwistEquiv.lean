/-
The identity twisted equivalence of a realised extension.
-/
import Canon.TensorCat.GradedExtension.Realisation

/-!
# Twisted equivalences

* `TensorCat.RealisedExtension.comp_obj_mem`: the identifications land in the components.
* `TensorCat.RealisedExtension.TwistEquiv.refl`: the identity, with trivial twist.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

theorem RealisedExtension.comp_obj_mem (R : RealisedExtension S T) (g : G)
    (m : ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))).carrier) :
    R.extension.grading.component g ((R.realisation.comp g).toFunctor.obj m) :=
  (R.realisation.comp_essImage g _).2 (Functor.obj_mem_essImage _ m)

namespace RealisedExtension.TwistEquiv

/-- The identity is a twisted equivalence with trivial twist. -/
def refl (R : RealisedExtension S T) : TwistEquiv (fun _ _ _ => 1) R R where
  functor := 𝟭 R.extension.total.carrier
  isRightExactLinear := isRightExactLinear_id
  isEquivalence := inferInstance
  map_component _ _ h := h
  tensorIso x y := Iso.refl (x ⊗ y)
  tensorIso_naturality f f' := (Category.comp_id _).trans (Category.id_comp _).symm
  tensorIso_assoc _ _ _ := by simp
  exists_unitIso := ⟨Iso.refl _, fun x => by
    constructor <;> simp⟩
  inclIso := R.extension.incl.rightUnitor
  inclIso_tensor c c' := by simp
  exists_compIso g := ⟨(R.realisation.comp g).toFunctor.rightUnitor,
    fun c m => by
      erw [Category.id_comp, Category.id_comp, id_tensorHom_id, Category.comp_id]
      rfl,
    fun m d => by
      erw [Category.id_comp, Category.id_comp, id_tensorHom_id, Category.comp_id]
      rfl⟩
  isNormalised := ⟨fun _ _ _ _ => by simp, fun _ _ => rfl⟩

end RealisedExtension.TwistEquiv

end TensorCat

end
