import Canon.Lemmas.Supergeometry.Line.BordismOver

/-!
# Bordisms over the one-point manifold

Every supermanifold has exactly one smooth map to the manifold with one point, so that bordisms over
this manifold are bordisms without further structure.

## Main definitions

* `Supermanifold.LineObject.overPoint`, `Supermanifold.LineBordism.overPoint`: objects and bordisms
  with their map to the one-point manifold.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {M N S' S : Supermanifold.{u}}

/-- There is one smooth map to the one-point manifold. -/
instance : Unique (MapToManifold 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} M) where
  default :=
    { pullback :=
        { toFun := fun f => algebraMap ℝ _ (f ⟨⟩)
          map_one' := map_one _
          map_mul' := fun _ _ => map_mul _ _ _
          map_zero' := map_zero _
          map_add' := fun _ _ => map_add _ _ _
          commutes' := fun _ => rfl }
      parity_pullback := fun _ => (M.functions ⊤).parity.commutes _ }
  uniq v := MapToManifold.ext (AlgHom.ext fun f => by
    have h : f = algebraMap ℝ _ (f ⟨⟩) := DFunLike.ext _ _ fun _ => rfl
    exact (congrArg v.pullback h).trans (v.pullback.commutes _))

theorem Germ.isOver_point {A : Set M.space} {B : Set N.space} (φ : Germ A B)
    (v' : MapToManifold 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} M)
    (v : MapToManifold 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} N) : φ.IsOver v' v := by
  obtain ⟨ψ, rfl⟩ := Quot.exists_rep φ
  exact ⟨ψ, rfl, Subsingleton.elim _ _⟩

/-- An object, with its map to the one-point manifold. -/
def LineObject.overPoint (Y : LineObject S) :
    LineObject.Over 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} S :=
  ⟨Y, default⟩

/-- A bordism, with its map to the one-point manifold. -/
def LineBordism.overPoint {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) :
    LineBordism.Over Y₀.overPoint Y₁.overPoint :=
  ⟨B, default, Germ.isOver_point _ _ _, Germ.isOver_point _ _ _⟩

end Supermanifold

end
