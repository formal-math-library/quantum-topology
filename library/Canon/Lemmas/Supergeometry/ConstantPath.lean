/-
Families of maps of the odd line that factor through a point.
-/
import Canon.Lemmas.Supergeometry.ConnectedValues
import Canon.Lemmas.Supergeometry.OddTangentUniversal
import Canon.Lemmas.Supergeometry.TangentPath

/-!
# Constant families of maps of the odd line

A family of maps of the odd line that is composed with a constant map is a constant family, so
pulled back along a constant map a field theory gives every family its value on the constant one.
-/

open TopologicalSpace
open scoped Manifold ContDiff

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]
  [IsManifold J ∞ Y] {S : Supermanifold.{u}}

/-- A family pushed along a constant map is a constant family. -/
theorem OddPath.push_const (x : X) (P : OddPath J Y S) :
    P.push (⟨fun _ => x, contMDiff_const⟩ : C^∞⟮J, Y; I, X⟯) = OddPath.const I S x := by
  refine OddPath.ext_pullback (ContinuousMap.ext fun _ => rfl) (heq_of_eq (funext fun V => ?_))
  refine AlgHom.ext fun f => ?_
  by_cases hx : x ∈ V
  · have e : precompFunction (⟨fun _ => x, contMDiff_const⟩ : C^∞⟮J, Y; I, X⟯) V f =
        algebraMap ℝ _ (valueAt f x) := ContMDiffMap.ext fun y => by
      simp only [valueAt, dif_pos hx]
      rfl
    exact (congrArg (P.pullback _) e).trans (AlgHom.commutes _ _)
  · have hb : Opens.comap (ContinuousMap.const S.space x) V = ⊥ :=
      eq_bot_iff.mpr fun _ hs => (hx hs).elim
    exact SuperCommAlgebra.ThetaPair.ext (eq_of_eq_bot S hb _ _) (eq_of_eq_bot S hb _ _)

/-- Pulled back along the constant map at `x`, a theory gives every connected family its value on
the constant family at `x`. -/
theorem EuclideanFieldTheory.pullback_const_onPath {n : ℤ} (Φ : EuclideanFieldTheory n I X) (x : X)
    (P : OddPath J Y S) :
    (Φ.pullback (⟨fun _ => x, contMDiff_const⟩ : C^∞⟮J, Y; I, X⟯)).onPath P =
      Φ.onPath (OddPath.const I S x) :=
  congrArg Φ.onPath (P.push_const x)

end Supermanifold
