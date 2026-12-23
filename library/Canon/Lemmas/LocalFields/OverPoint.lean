/-
Groupoids as stacks over the category with one object and one map.
-/
import Canon.FurtherNotions.LocalFields.FiberProduct
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Groupoids as stacks

For the topology in which only the maximal sieves cover, every category fibred in groupoids is a
stack.  So a groupoid is a stack over the category with one object and one map, functors of
groupoids are the maps of these stacks, and a fibre square of groupoids is a fibre square of
stacks.

## Main definitions and results

* `FurtherNotions.isStackInGroupoids_bot`: every category fibred in groupoids is a stack
  for the trivial topology.
* `FurtherNotions.overPoint G`: the groupoid `G`, as a category over the point.
* `FurtherNotions.isEquivalence_overPointSquare`: fibre squares of groupoids are fibre squares over
  the point.
-/

universe v' u' v u

open CategoryTheory Limits
open BasedFunctor.IsRepresentable (FiberProduct)

namespace FurtherNotions

/-- For the topology in which only the maximal sieves cover, every category fibred in groupoids is
a stack. -/
theorem isStackInGroupoids_bot {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u'}
    [Category.{v'} 𝒳] (p : 𝒳 ⥤ 𝒮) [p.IsFiberedInGroupoids] : p.IsStackInGroupoids ⊥ := by
  refine Functor.isStackInGroupoids_of_descent ?_ ?_
  · intro a b g R hR m hm hm'
    obtain rfl := GrothendieckTopology.bot_covering.1 hR
    refine ⟨m a (𝟙 a) trivial, ⟨?_, fun c φ _ => ?_⟩, fun n hn => ?_⟩
    · rw [hm, p.map_id, Category.id_comp]
    · rw [hm']
      congr 1
      exact Category.comp_id φ
    · rw [← hn.2 a (𝟙 a) trivial, Category.id_comp]
  · intro S R hR D hD _
    obtain rfl := GrothendieckTopology.bot_covering.1 hR
    let t : (⊤ : Sieve S).arrows.category := Presieve.categoryMk _ (𝟙 S) trivial
    let u (j : (⊤ : Sieve S).arrows.category) : j ⟶ t :=
      ObjectProperty.homMk (Over.homMk j.obj.hom)
    refine ⟨D.obj t, Functor.congr_obj hD t, fun j => D.map (u j), fun j => ?_, fun j => ?_,
      fun {i j} w => ?_⟩
    · exact Functor.congr_hom hD (u j)
    · infer_instance
    · rw [← D.map_comp]
      congr 1
      ext
      simp [u]

/-- A groupoid, as a category over the category with one object and one map. -/
abbrev overPoint (G : Type u') [Groupoid.{v'} G] :
    BasedCategory.{v', u'} (Discrete PUnit.{u + 1}) :=
  BasedCategory.ofFunctor (Functor.star G)

variable {G H K L : Type u'} [Groupoid.{v'} G] [Groupoid.{v'} H] [Groupoid.{v'} K]
  [Groupoid.{v'} L]

/-- Every map of a groupoid lies over the one map of the point. -/
theorem isHomLift_overPoint {a b : G} (φ : a ⟶ b) {x y : Discrete PUnit.{u + 1}} (f : x ⟶ y) :
    (overPoint.{v', u', u} G).p.IsHomLift f φ :=
  IsHomLift.of_fac' _ f φ (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- A groupoid is fibred in groupoids over the point. -/
instance isFiberedInGroupoids_overPoint : (overPoint.{v', u', u} G).p.IsFiberedInGroupoids where
  exists_lift {a R} f := ⟨a, 𝟙 a, isHomLift_overPoint (G := G) _ f⟩
  isStronglyCartesian {a b} φ := by
    have : IsIso φ :=
      ⟨Groupoid.inv (obj := G) φ, Groupoid.comp_inv (obj := G) φ, Groupoid.inv_comp (obj := G) φ⟩
    exact
    { toIsHomLift := isHomLift_overPoint (G := G) φ _
      universal_property' := fun g ψ _ =>
        ⟨ψ ≫ inv φ, ⟨isHomLift_overPoint (G := G) _ g, by simp⟩, fun χ hχ => by simp [← hχ.2]⟩ }

/-- A functor of groupoids, as a functor over the point. -/
abbrev overPointMap (F : G ⥤ H) : overPoint.{v', u', u} G ⟶ overPoint.{v', u', u} H where
  toFunctor := F
  w := rfl

/-- Isomorphic functors of groupoids are isomorphic over the point. -/
def overPointIso {F F' : G ⥤ H} (α : F ≅ F') : overPointMap.{v', u', u} F ≅ overPointMap F' :=
  BasedNatIso.mkNatIso α fun _ => isHomLift_overPoint _ _

variable {f : G ⥤ K} {g : H ⥤ K} {p : L ⥤ G} {q : L ⥤ H}

/-- A square of groupoids, as a square over the point. -/
def overPointSquare (α : p ⋙ f ≅ q ⋙ g) :
    overPointMap.{v', u', u} p ≫ overPointMap f ≅ overPointMap q ≫ overPointMap g :=
  BasedNatIso.mkNatIso α fun _ => isHomLift_overPoint _ _

/-- The fibre product over the point of two functors of groupoids, compared with that of the
groupoids. -/
def fiberProductOverPoint (f : G ⥤ K) (g : H ⥤ K) :
    FiberProduct (overPointMap.{v', u', u} f) (overPointMap g) ⥤ CategoricalPullback f g where
  obj X := ⟨X.fst, X.snd, X.iso⟩
  map k := ⟨k.fst, k.snd, k.w⟩

/-- The two fibre products are equivalent. -/
instance isEquivalence_fiberProductOverPoint :
    (fiberProductOverPoint.{v', u', u} f g).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (Prod.ext congr(($h).fst) congr(($h).snd))⟩
  full := ⟨fun k => ⟨⟨(k.fst, k.snd), k.w⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X.fst, X.snd, X.iso, isHomLift_overPoint _ _⟩, ⟨Iso.refl _⟩⟩⟩

/-- **A fibre square of groupoids is a fibre square over the point.** -/
theorem isEquivalence_overPointSquare (α : p ⋙ f ≅ q ⋙ g)
    (h : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f g L).obj
      ⟨p, q, α⟩).IsEquivalence) :
    (toFiberProduct (overPointSquare.{v', u', u} α)).IsEquivalence := by
  have : (toFiberProduct (overPointSquare.{v', u', u} α) ⋙
      fiberProductOverPoint f g).IsEquivalence := h
  exact Functor.isEquivalence_of_comp_right _ (fiberProductOverPoint f g)

end FurtherNotions
