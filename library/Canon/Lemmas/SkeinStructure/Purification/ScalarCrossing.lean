/-
Braided functors of framed tangles with a scalar crossing.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Lemmas.Pivotal.CyclicTrace

/-!
# A scalar crossing fixes the kink

If a braided functor of framed tangles into a linear category sends the crossing of two upward
strands to `c` times the identity, closing one strand shows that the kink is `c` times the circle.

## Main results

* `SkeinStructure.kink_eq_of_scalar_crossing`
-/

namespace SkeinStructure

open CategoryTheory MonoidalCategory TangleB Homfly

universe w v u

/-- A scalar crossing `c` makes the kink equal to `c` times the circle. -/
theorem kink_eq_of_scalar_crossing {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
    [MonoidalLinear R C] (G : FT ⥤ C) [G.Braided] {c κ δ : R}
    (hk : G.map (FT.twist.hom.app (FT.of [false])) = κ • 𝟙 _)
    (hc : G.map circle = δ • 𝟙 _)
    (hb : (β_ (G.obj (FT.of [false])) (G.obj (FT.of [false]))).hom = c • 𝟙 _) :
    κ • 𝟙 (G.obj (FT.of [false])) = (c * δ) • 𝟙 (G.obj (FT.of [false])) := by
  let q1 : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  let q2 : ExactPairing (FT.of [true]) (FT.of [false]) := FT.strandPairing' false
  let p1 : ExactPairing (G.obj (FT.of [false])) (G.obj (FT.of [true])) :=
    Functor.Monoidal.mapExactPairing G (FT.of [false]) (FT.of [true])
  let p2 : ExactPairing (G.obj (FT.of [true])) (G.obj (FT.of [false])) :=
    Functor.Monoidal.mapExactPairing G (FT.of [true]) (FT.of [false])
  have hp := Functor.Monoidal.map_rightPartialTrace G (FT.of [false]) (FT.of [true])
    (β_ (FT.of [false]) (FT.of [false])).hom
  have hi := Functor.Monoidal.map_rightPartialTrace G (FT.of [false]) (FT.of [true])
    (𝟙 (FT.of [false] ⊗ FT.of [false]))
  rw [← twist_eq_rightPartialTrace, hk, ← Category.assoc (Functor.LaxMonoidal.μ G _ _),
    Functor.LaxBraided.braided (F := G), Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id, hb, Pivotal.rightPartialTrace_smul] at hp
  rw [G.map_id, Category.id_comp, Functor.Monoidal.μ_δ, Pivotal.rightPartialTrace_id] at hi
  have hl : G.map (Pivotal.rightTrace (FT.of [false]) (FT.of [true]) (𝟙 (FT.of [false]))) =
      δ • 𝟙 (G.obj (𝟙_ FT)) := by
    refine Eq.trans (congrArg G.map ?_) hc
    unfold Pivotal.rightTrace
    rw [id_whiskerRight, Category.id_comp]
    rfl
  refine hp.trans ?_
  rw [← hi, G.map_comp, G.map_comp, Functor.Monoidal.map_whiskerLeft, hl]
  simp [smul_smul, ← G.map_comp]

end SkeinStructure
