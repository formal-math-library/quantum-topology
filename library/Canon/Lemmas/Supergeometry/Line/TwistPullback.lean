import Canon.Supergeometry.EuclideanLine.FieldTheory
import Mathlib.CategoryTheory.Equivalence

/-!
# Field theories twisted by the pullback of a twist

Twists over manifolds are contravariant, as field theories are.  A field theory over `X` may be
twisted by a twist over another manifold to which `X` is mapped by `g`.  It is the same as a field
theory twisted by the pullback of that twist to `X`.

## Main results

* `Supermanifold.LineTwist.pullback_id_comp`: pullbacks along identities and composites.
* `Supermanifold.LineTwist.exists_isEquivalence_pullback`: the field theories with this twist.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

namespace Supermanifold.LineTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless] {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y] [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {G' : Type*}
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- **Twists over manifolds are contravariant**, like field theories: the pullback along the
identity changes nothing, and pullbacks along two maps are the pullback along the composite. -/
theorem pullback_id_comp (T : LineTwist K Z) : T.pullback (.id : C^∞⟮K, Z; K, Z⟯) = T ∧
    ∀ (g : C^∞⟮I, X; K, Z⟯) (h : C^∞⟮J, Y; I, X⟯),
      (T.pullback g).pullback h = T.pullback (g.comp h) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- A field theory twisted along `g`, as one twisted by the pullback of the twist. -/
def pullbackTheory {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯} {𝕜 : Type} [RCLike 𝕜]
    (Φ : LineFieldTheory T I X g 𝕜) : LineFieldTheory (T.pullback g) I X .id 𝕜 where
  obj := Φ.obj
  scalars := Φ.scalars
  map := Φ.map
  map_scalars := Φ.map_scalars
  isPullback_map := Φ.isPullback_map
  map_id := Φ.map_id
  map_comp := Φ.map_comp
  map_flip := Φ.map_flip
  act := Φ.act
  act_scalars := Φ.act_scalars
  one_act := Φ.one_act
  glue_act := Φ.glue_act
  map_act := Φ.map_act
  union := Φ.union
  isTensor_union := Φ.isTensor_union
  union_comm := Φ.union_comm
  union_assoc := Φ.union_assoc
  map_union := Φ.map_union
  act_union := Φ.act_union
  unit := Φ.unit
  isFreeOn_unit := Φ.isFreeOn_unit
  map_unit := Φ.map_unit
  unit_union := Φ.unit_union

/-- **Field theories twisted by a pullback.**  The field theories over `X` twisted along `g` by a
twist `T` over `Z` are those twisted by the pullback of `T` to `X`, a twist over `X` itself: the
families of objects are the same, and so are the isomorphisms. -/
theorem exists_isEquivalence_pullback (T : LineTwist K Z) (g : C^∞⟮I, X; K, Z⟯) (𝕜 : Type)
    [RCLike 𝕜] :
    ∃ F : LineFieldTheory T I X g 𝕜 ⥤ LineFieldTheory (T.pullback g) I X .id 𝕜,
      F.IsEquivalence ∧ ∀ Φ (S : Supermanifold.{u}) (A : LineObject.Over I X S),
        (F.obj Φ).obj A = Φ.obj A := by
  let F : LineFieldTheory T I X g 𝕜 ⥤ LineFieldTheory (T.pullback g) I X .id 𝕜 :=
    { obj := pullbackTheory
      map e := ⟨e.hom, e.hom_act, e.hom_map, e.hom_union, e.hom_unit, e.hom_scalars,
        e.hom_restrict, e.hom_parity⟩ }
  refine ⟨F, ⟨⟨fun {Φ Ψ _ _} h => ?_⟩, ⟨fun {_ _} θ => ⟨⟨θ.hom, θ.hom_act, θ.hom_map, θ.hom_union,
    θ.hom_unit, θ.hom_scalars, θ.hom_restrict, θ.hom_parity⟩, rfl⟩⟩,
    ⟨fun Ψ => ⟨?_, ⟨eqToIso ?_⟩⟩⟩⟩, fun _ _ _ => rfl⟩
  · exact LineFieldTheory.Iso.ext
      (congrArg (fun θ : (pullbackTheory Φ).Iso (pullbackTheory Ψ) => @θ.hom) h)
  · exact ⟨Ψ.obj, Ψ.scalars, Ψ.map, Ψ.map_scalars, Ψ.isPullback_map, Ψ.map_id, Ψ.map_comp,
      Ψ.map_flip, Ψ.act, Ψ.act_scalars, Ψ.one_act, Ψ.glue_act, Ψ.map_act, Ψ.union,
      Ψ.isTensor_union, Ψ.union_comm, Ψ.union_assoc, Ψ.map_union, Ψ.act_union, Ψ.unit,
      Ψ.isFreeOn_unit, Ψ.map_unit, Ψ.unit_union⟩
  · rfl

end Supermanifold.LineTwist
