import Canon.HigherCat.VertexFibre
import Canon.Lemmas.HigherCat.DiscreteHom

/-!
# Chains through given objects of a simplicial space with discrete levels

For a simplicial set, its sets of simplices regarded as discrete spaces, the homotopy fibre over
given vertices is the set of the simplices with these vertices.

## Main results

* `Published3.SegalSpace.vertexFibreEquiv`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

/-- Points of a power are equal when their components are. -/
theorem nestedPower_ext {n : ℕ} {Z : NUpleSimplicialSpace.{u} n}
    {k : (Fin n → SimplexCategory)ᵒᵖ} : ∀ {m : ℕ} {p q : ((nestedPower m Z).obj k) _⦋0⦌},
      (∀ i, ((nestedPower.proj m i).app k).app (op ⦋0⦌) p =
        ((nestedPower.proj m i).app k).app (op ⦋0⦌) q) → p = q
  | 0, _, _, h => h 0
  | _ + 1, _, _, h => Prod.ext (h 0) (nestedPower_ext fun i => h i.succ)

/-- The powers of a space with discrete levels have only constant paths. -/
theorem hasConstantPaths_nestedPower (N : SSet.{u}) (k : (Fin 0 → SimplexCategory)ᵒᵖ) : ∀ m : ℕ,
    HasConstantPaths ((nestedPower m ((discreteSpace.obj N).curry _⦋0⦌)).obj k)
  | 0 => hasConstantPaths_discrete (N _⦋0⦌)
  | m + 1 => (hasConstantPaths_discrete (N _⦋0⦌)).tensor (hasConstantPaths_nestedPower N k m)

variable (N : SSet.{u}) {a : ℕ} (x : Fin (a + 1) → N _⦋0⦌)

/-- The vertices of a simplex are the given ones. -/
theorem vertices_app_eq_iff (s : N _⦋a⦌) :
    (((discreteSpace.obj N).vertices a).app (op (zeroIndex 0))).app (op ⦋0⦌) s =
        (((discreteSpace.obj N).vertexPoint x).app (op (zeroIndex 0))).app (op ⦋0⦌) pointVertex ↔
      ∀ i, N.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op s = x i := by
  have h₁ := fun i => congrArg (fun α => (α.app (op (zeroIndex 0))).app (op ⦋0⦌) s)
    (nestedPower.lift_proj a
      (fun i => (discreteSpace.obj N).curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op) i)
  have h₂ := fun i => congrArg (fun α => (α.app (op (zeroIndex 0))).app (op ⦋0⦌) pointVertex)
    (nestedPower.lift_proj a (fun i => (discreteSpace.obj N).objPoint (x i)) i)
  have h₃ := fun i => congrArg (fun α : Δ[0] ⟶ _ => α.app (op ⦋0⦌) pointVertex)
    (discreteSpace.objPoint_app N (x i))
  constructor
  · intro h i
    exact (h₁ i).symm.trans ((congrArg _ h).trans ((h₂ i).trans (h₃ i)))
  · intro h
    exact nestedPower_ext fun i => (h₁ i).trans ((h i).trans ((h₂ i).trans (h₃ i)).symm)

/-- The objects of the homotopy fibre are the simplices with the given vertices. -/
noncomputable def vertexFibreEquiv : ((discreteSpace.obj N).vertexFibre x).Obj ≃
    {s : N _⦋a⦌ // ∀ i, N.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op s = x i} :=
  (discreteFibre.vertexEquiv (hasConstantPaths_nestedPower N (op (zeroIndex 0)) a)
    (((discreteSpace.obj N).vertices a).app (op (zeroIndex 0)))
    (((discreteSpace.obj N).vertexPoint x).app (op (zeroIndex 0)))).trans
      (Equiv.subtypeEquivRight (vertices_app_eq_iff N x))

end Published3.SegalSpace
