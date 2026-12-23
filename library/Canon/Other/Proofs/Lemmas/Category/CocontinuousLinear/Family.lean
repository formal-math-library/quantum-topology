import Canon.Other.Proofs.Category.DeligneKellyProduct
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Families of cocontinuous linear functors

A pointwise colimit of cocontinuous linear functors is cocontinuous and linear. Consequently a
family of cocontinuous linear functors, parametrised by a linear category, is cocontinuous and
linear in the parameter at every object as soon as it is so at the members of a collection of
objects which detects isomorphisms between cocontinuous linear functors and separates their
transformations.
-/

open CategoryTheory Limits

namespace Canon

universe w v u u₁ u₂ t

variable {k : Type w} [CommRing k]
  {P : Type u₁} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A pointwise colimit of cocontinuous linear functors is cocontinuous and linear. -/
theorem IsCocontinuousLinear.colim {J : Type v} [SmallCategory J] [HasColimitsOfShape J L]
    (K : J ⥤ P ⥤ L) (hK : ∀ j, IsCocontinuousLinear k (K.obj j)) :
    IsCocontinuousLinear k (K.flip ⋙ Limits.colim) := by
  have : PreservesColimitsOfSize.{v, v} K.flip :=
    preservesColimits_of_evaluation.{v, v} _ fun j ↦ (hK j).preservesColimits
  refine ⟨⟨fun {X Y f g} ↦ colimit.hom_ext fun j ↦ ?_⟩,
    ⟨fun {X Y} f r ↦ colimit.hom_ext fun j ↦ ?_⟩, inferInstance⟩
  · have := (hK j).additive
    simp [Preadditive.comp_add]
  · have := (hK j).additive
    have := (hK j).linear
    simp [Linear.comp_smul]

variable [HasColimitsOfSize.{v, v} L]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]

/-- A family of cocontinuous linear functors is cocontinuous and linear in the parameter at every
object if it is so at the objects `pts i`, these detecting isomorphisms and separating
transformations of cocontinuous linear functors. -/
theorem isCocontinuousLinear_flip_obj {T : Z ⥤ P ⥤ L}
    (hT : ∀ z, IsCocontinuousLinear k (T.obj z)) {ι : Sort t} {pts : ι → P}
    (hext : ∀ {G G' : P ⥤ L}, IsCocontinuousLinear k G → IsCocontinuousLinear k G' →
      ∀ {α β : G ⟶ G'}, (∀ i, α.app (pts i) = β.app (pts i)) → α = β)
    (hiso : ∀ {G G' : P ⥤ L}, IsCocontinuousLinear k G → IsCocontinuousLinear k G' →
      ∀ φ : G ⟶ G', (∀ i, IsIso (φ.app (pts i))) → IsIso φ)
    (h : ∀ i, IsCocontinuousLinear k (T.flip.obj (pts i))) (p : P) :
    IsCocontinuousLinear k (T.flip.obj p) := by
  refine ⟨⟨fun {z z' f g} ↦ ?_⟩, ⟨fun {z z'} f r ↦ ?_⟩,
    ⟨fun {J _} ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩⟩
  · exact congr_app (hext (hT z) (hT z') (α := T.map (f + g)) (β := T.map f + T.map g)
      fun i ↦ haveI := (h i).additive; (T.flip.obj (pts i)).map_add) p
  · exact congr_app (hext (hT z) (hT z') (α := T.map (r • f)) (β := r • T.map f)
      fun i ↦ haveI := (h i).additive; haveI := (h i).linear
        (T.flip.obj (pts i)).map_smul r f) p
  · -- the comparison from the pointwise colimit is invertible at every `pts i`, hence everywhere
    have hG := IsCocontinuousLinear.colim (K ⋙ T) fun j ↦ hT (K.obj j)
    let φ : (K ⋙ T).flip ⋙ Limits.colim ⟶ T.obj c.pt :=
      { app := fun q ↦ colimit.desc ((K ⋙ T).flip.obj q) ((T.flip.obj q).mapCocone c)
        naturality := fun q q' u ↦ colimit.hom_ext fun j ↦ by simp }
    have : IsIso φ := hiso hG (hT c.pt) φ fun i ↦ by
      have := (h i).preservesColimits
      exact ((colimit.isColimit ((K ⋙ T).flip.obj (pts i))).coconePointUniqueUpToIso
        (isColimitOfPreserves (T.flip.obj (pts i)) hc)).isIso_hom
    have : IsIso ((colimit.isColimit ((K ⋙ T).flip.obj p)).desc
        ((T.flip.obj p).mapCocone c)) := ((asIso φ).app p).isIso_hom
    exact ⟨IsColimit.ofPointIso (colimit.isColimit ((K ⋙ T).flip.obj p))⟩

end Canon
