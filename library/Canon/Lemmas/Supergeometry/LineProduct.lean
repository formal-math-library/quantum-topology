/-
Maps from the product of a supermanifold with the super Euclidean line.
-/
import Canon.Lemmas.Supergeometry.GermOver
import Canon.Lemmas.Supergeometry.Line.FamilyPullback
import Canon.Lemmas.Supergeometry.Line.Global
import Canon.Lemmas.Supergeometry.PointSupermanifold

/-!
# The product with the super Euclidean line

The product `S × ℝ^{1|1}` is a supermanifold, and a map from it to a manifold `X` is the same as a
`LineMap`, which gives a map to `X` for each point of the product.

## Main definitions

* `Supermanifold.IsLineProduct p m`: the projection `p` to `S` and the point `m` of `ℝ^{1|1}` make
  their source the product `S × ℝ^{1|1}`.

## Main results

* `Supermanifold.exists_isLineProduct`: the product exists.
* `Supermanifold.IsLineProduct.bijective_onPoints`: natural maps on the points of the product are
  the maps from it.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint)

/-- A supermanifold `P` with a morphism to `S` and a point of `ℝ^{1|1}` is the product
`S × ℝ^{1|1}`: morphisms to it are pairs of a morphism to `S` and a point of `ℝ^{1|1}`. -/
def IsLineProduct {P S : Supermanifold.{u}} (p : Hom P S) (m : LinePoint (P.functions ⊤)) : Prop :=
  ∀ (T : Supermanifold.{u}) (f : Hom T S) (n : LinePoint (T.functions ⊤)),
    ∃! g : Hom T P, p.comp g = f ∧ m.map g.onGlobal = n

/-- The product of a supermanifold with `ℝ^{1|1}` exists. -/
theorem exists_isLineProduct (S : Supermanifold.{0}) :
    ∃ (P : Supermanifold.{0}) (p : Hom P S) (m : LinePoint (P.functions ⊤)), IsLineProduct p m := by
  obtain ⟨Y, φ, h, -⟩ := (LineFamily.productLine 0 ⊤).exists_pullback (toPoint S)
  let c := LineFamily.productCoords (p := 0) 0 ⊤
  refine ⟨Y.total, Y.proj, c.coords.map φ.map.onGlobal, fun T f n => ?_⟩
  obtain ⟨k, ⟨-, hk⟩, hu⟩ := c.existsUnique_hom (toPoint T) n
  obtain ⟨g, ⟨hf, hg⟩, hv⟩ := h.existsUnique T f k
    ((eq_toPoint _).trans (eq_toPoint _).symm) fun _ => trivial
  have e (g : Hom T Y.total) : (c.coords.map φ.map.onGlobal).map g.onGlobal =
      c.coords.map (φ.map.comp g).onGlobal :=
    congrArg (LinePoint.map · c.coords) (LineFamily.GlobalCoords.onGlobal_comp_hom φ.map g).symm
  refine ⟨g, ⟨hf, ?_⟩, fun g' h' => hv g' ⟨h'.1, hu _ ⟨eq_toPoint _, ?_⟩⟩⟩
  · rw [e, hg, hk]
  · rw [← e, h'.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [FiniteDimensional ℝ E]
  [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  {P S : Supermanifold.{u}} {p : Hom P S} {m : LinePoint (P.functions ⊤)}

/-- **Maps `S × ℝ^{1|1} → X` are natural maps on the points of the product**: a `LineMap` is the
same as a map from the product to `X`, its value on the two projections. -/
theorem IsLineProduct.bijective_onPoints (h : IsLineProduct p m) :
    Function.Bijective fun φ : LineMap I X S => φ.onPoints p m := by
  refine ⟨fun φ ψ e => ?_, fun ψ => ?_⟩
  · have key (T : Supermanifold.{u}) (f : Hom T S) (n : LinePoint (T.functions ⊤)) :
        φ.onPoints f n = ψ.onPoints f n := by
      obtain ⟨g, ⟨rfl, rfl⟩, -⟩ := h T f n
      rw [φ.natural, ψ.natural]
      exact congrArg (MapToManifold.comp · g) e
    exact LineMap.ext (funext fun T => funext fun f => funext fun n => key T f n)
  · refine ⟨⟨fun {T} f n => ψ.comp (h T f n).choose, fun {T T'} k f n => ?_⟩, ?_⟩
    · obtain ⟨hf, hn⟩ := (h T f n).choose_spec.1
      have e := (h T' (f.comp k) (n.map k.onGlobal)).choose_spec.2 ((h T f n).choose.comp k)
        ⟨congrArg (Hom.comp · k) hf, (congrArg (LinePoint.map · m)
          (LineFamily.GlobalCoords.onGlobal_comp_hom _ k)).trans
            (congrArg (LinePoint.map k.onGlobal) hn)⟩
      exact (congrArg ψ.comp e.symm).trans (ψ.comp_comp _ k).symm
    · refine (congrArg ψ.comp ((h P p m).unique (h P p m).choose_spec.1 ⟨rfl, ?_⟩)).trans ψ.comp_id
      exact LinePoint.ext (P.restrict_refl _ _) (P.restrict_refl _ _)

end Supermanifold

end
