import Canon.Lemmas.Supergeometry.GermOver
import Canon.Lemmas.Supergeometry.Line.EmptyObject
import Canon.Lemmas.Supergeometry.LineMaps

/-!
# Constant maps to a manifold

## Main results

* `Supermanifold.Germ.isOver_constant`: germs are compatible with constant maps.
* A supermanifold without points has one smooth map to every manifold.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open LineWitness (constant)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {M N : Supermanifold.{u}}

theorem constant_comp (f : Hom M N) (x : X) : (constant I N x).comp f = constant I M x :=
  MapToManifold.ext (AlgHom.ext fun a => f.onGlobal.toAlgHom.commutes (a x))

/-- Germs are compatible with constant maps. -/
theorem Germ.isOver_constant {A : Set M.space} {B : Set N.space} (φ : Germ A B) (x : X) :
    φ.IsOver (constant I M x) (constant I N x) := by
  obtain ⟨ψ, rfl⟩ := Quot.exists_rep φ
  exact ⟨ψ, rfl, (constant_comp _ x).trans (constant_comp _ x).symm⟩

/-- There is one smooth map from a supermanifold without points to a manifold. -/
instance [IsEmpty M.space] : Unique (MapToManifold I X M) where
  default :=
    { pullback :=
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _ }
      parity_pullback := fun _ => Subsingleton.elim _ _ }
  uniq _ := MapToManifold.ext (AlgHom.ext fun _ => Subsingleton.elim _ _)

/-- A germ along the empty set is compatible with all maps to a manifold. -/
theorem Germ.isOver_of_isEmpty {A : Set M.space} {B : Set N.space} [IsEmpty A] (φ : Germ A B)
    (v' : MapToManifold I X M) (v : MapToManifold I X N) : φ.IsOver v' v := by
  obtain rfl := Subsingleton.elim default φ
  exact ⟨_, rfl, Subsingleton.elim _ _⟩

end Supermanifold

end
