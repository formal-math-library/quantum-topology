import Canon.Lemmas.Supergeometry.InternalTwist.Functor

/-!
# The twist of an internal functor

A functor of internal categories from the bordism category over a manifold to topological algebras
gives a twist: the family of a bordism is its bimodule, sections are multiplied by the comparison of
composites, and the unit of an object is the image of that of its algebra.

## Main definitions

* `Supermanifold.InternalFunctor.toTwist T`: the twist of the functor `T`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

namespace InternalFunctor

variable (T : InternalFunctor I X) {S : Supermanifold.{u}}

/-- The unit of the family of an identity bordism. -/
def one (A : LineObject.Over I X S) : (T.onBordisms.obj (refl A)).obj.sections ⊤ :=
  (T.eps A).app ⊤ (T.onObjects.obj A).one

theorem restrict_one (A : LineObject.Over I X S) (U : Opens S.space) :
    (T.onBordisms.obj (refl A)).obj.restrict le_top (T.one A) =
      (T.eps A).app U ((T.onObjects.obj A).obj.restrict le_top (T.onObjects.obj A).one) :=
  ((T.eps A).natural le_top _).symm

/-- The twist of a functor of internal categories. -/
def toTwist : LineTwist I X where
  obj B := (T.onBordisms.obj B).obj
  map φ := (T.onBordisms.map φ).toCohomomorphism
  isPullback_map φ := (T.onBordisms.map φ).isPullback
  map_id φ h U x := by
    obtain rfl : φ = .id _ := Map.toMap_injective h
    exact T.onBordisms.map_id _ U x
  map_comp φ ψ χ h U x := by
    obtain rfl : χ = φ.comp ψ := Map.toMap_injective h
    exact T.onBordisms.map_comp φ ψ U x
  map_flip φ h U x := by
    obtain rfl : φ = LineBordism.Over.flip _ := Map.toMap_injective h
    exact T.onBordisms.map_flip _ U x
  glue := T.mu
  isTensorOver_glue := by
    intro S A₀ A₁ A₂ B₁ B₂ B g r l hr hl
    obtain rfl := Gluing.eq_reflLeft hr
    obtain rfl := Gluing.eq_reflRight hl
    obtain ⟨h, hu⟩ := (T.isComposite_mu g).isTensorOver
    refine ⟨fun U x a y => ?_, fun W b hb => hu W b fun U x a y => ?_⟩
    · rw [← T.eps_epsInv A₁ U a, T.mu_eps_right, T.mu_eps_left, h]
    · rw [← T.mu_eps_right, hb, T.mu_eps_left]
  glue_assoc := T.mu_assoc
  map_glue := T.map_mu
  one := T.one
  map_one φ := by
    rw [← φ.source_eq]
    exact (T.map_eps φ.sourceObject ⊤ _).trans
      (congrArg ((T.eps _).app ⊤) (T.onObjects.map φ.sourceObject).map_one)
  one_glue := by
    intro S A₀ A₁ B g h U x
    obtain rfl := Gluing.eq_reflRight h
    rw [T.restrict_one, T.mu_eps_left]
    exact (T.onBordisms.obj B).one_left U x
  glue_one := by
    intro S A₀ A₁ B g h U x
    obtain rfl := Gluing.eq_reflLeft h
    rw [T.restrict_one, T.mu_eps_right]
    exact (T.onBordisms.obj B).right_one U x
  union := T.onBordisms.union
  isTensor_union w := (T.onBordisms.isTensor_union w).isTensor
  union_comm := T.onBordisms.union_comm
  union_assoc := T.onBordisms.union_assoc
  map_union := T.onBordisms.map_union
  glue_union := T.mu_union
  isFreeOn_one A h := by
    have := T.onBordisms.isFreeOn_one A h
    rwa [← T.eps_one A h] at this
  one_union := by
    intro S A A₀ A₁ C₀ C₁ B C w φ h e U x
    have := T.onBordisms.one_union w φ h e U x
    rwa [← T.eps_one A h] at this

end InternalFunctor

end Supermanifold

end
