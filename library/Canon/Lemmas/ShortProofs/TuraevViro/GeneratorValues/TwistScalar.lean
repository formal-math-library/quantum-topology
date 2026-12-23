/-
The scalar of the inverse twist at the colour of a leaf.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistCentre

/-!
# The inverse twist at the colour of a leaf

The colour of the leaf of a disc that carries the left dual of `y` is `y`.  So where the twist
multiplies `y` by a scalar, the inverse twist multiplies this leaf by the inverse scalar.

## Main results

* `exists_iso_treeColour_leftDual`: the colour of the leaf.
* `inv_app_treeColour_leftDual`: the scalar.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The leaf of a disc that carries the left dual of `y` has the colour `y`. -/
theorem exists_iso_treeColour_leftDual (y : DrinfeldCenter C) :
    Nonempty (y ≅ (treeColour (some (ᘁy : DrinfeldCenter C)) : DrinfeldCenter C) ⊗
      𝟙_ (DrinfeldCenter C)) :=
  ⟨rightDualIso (HasLeftDual.exact (Y := y))
      (HasRightDual.exact (X := DrinfeldCenter.mk (discSource (some (ᘁy : DrinfeldCenter C)))
        (sourceBraiding (some (ᘁy : DrinfeldCenter C))))) ≪≫
    (ρ_ _).symm⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- **The inverse twist at the leaf of a disc.** -/
theorem inv_app_treeColour_leftDual [MonoidalPreadditive C] [MonoidalLinear k C]
    (θ : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C)) {y : DrinfeldCenter C} {s : k} (hs : s ≠ 0)
    (h : θ.hom.app y = s • 𝟙 y) :
    θ.inv.app ((treeColour (some (ᘁy : DrinfeldCenter C)) : DrinfeldCenter C) ⊗
        𝟙_ (DrinfeldCenter C)) = s⁻¹ • 𝟙 _ := by
  obtain ⟨e⟩ := exists_iso_treeColour_leftDual y
  have hy : θ.inv.app y = s⁻¹ • 𝟙 y := by
    have h' : (s • 𝟙 y) ≫ θ.inv.app y = 𝟙 y := h ▸ θ.hom_inv_id_app y
    have h'' : s • θ.inv.app y = 𝟙 y :=
      ((Linear.smul_comp _ _ _ s _ _).trans (congrArg (s • ·) (Category.id_comp _))).symm.trans h'
    rw [← h'', smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hn := θ.inv.naturality e.hom
  simp only [Functor.id_map, hy, Linear.smul_comp] at hn
  refine (cancel_epi e.hom).1 (hn.trans ?_)
  simp

end ShortProofs.TuraevViroExtended
