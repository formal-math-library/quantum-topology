/-
Objects of a stack in groupoids glue.
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Objects of a stack glue

Objects of a stack in groupoids over the members of a covering sieve, with compatible maps between
them, are the restrictions of an object over the base of the sieve.

## Main result

* `FurtherNotions.exists_glued_of_isStack`.
-/

universe v' u' v u

open CategoryTheory Functor

namespace FurtherNotions

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒳 : Type u'} [Category.{v'} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {J : GrothendieckTopology 𝒮} {S : 𝒮}

/-- **Objects of a stack glue.**  Objects `D j` over the members `j` of a covering sieve of `S`,
with compatible maps between them, have compatible maps to an object over `S`, which lie over the
maps of the sieve. -/
theorem exists_glued_of_isStack [h : p.IsStackInGroupoids J] {R : Sieve S} (hR : R ∈ J S)
    (D : R.arrows.category ⥤ 𝒳) (hD : D ⋙ p = R.arrows.diagram) :
    ∃ (b : p.Fiber S) (φ : ∀ j, D.obj j ⟶ b.1), (∀ j, p.IsHomLift j.obj.hom (φ j)) ∧
      ∀ {i j : R.arrows.category} (u : i ⟶ j), D.map u ≫ φ j = φ i := by
  have := h.isEquivalence_restriction R hR
  let D' : BasedFunctor (sieveBasedCategory R) (BasedCategory.ofFunctor p) := ⟨D, hD⟩
  let F := (p.restrictionFunctor R).objPreimage D'
  let e := (p.restrictionFunctor R).objObjPreimageIso D'
  let G : Over S ⥤ 𝒳 := F.toFunctor
  let t (j : R.arrows.category) : j.obj ⟶ Over.mk (𝟙 S) := Over.homMk j.obj.hom
  let k (j : R.arrows.category) : D.obj j ⟶ G.obj j.obj := e.inv.toNatTrans.app j
  have hk (j : R.arrows.category) : p.IsHomLift (𝟙 j.obj.left) (k j) :=
    BasedNatTrans.isHomLift (𝒳 := sieveBasedCategory R) e.inv rfl
  have ht (j : R.arrows.category) : p.IsHomLift j.obj.hom (G.map (t j)) := by
    have : (BasedCategory.ofFunctor (Over.forget S)).p.IsHomLift j.obj.hom (t j) :=
      IsHomLift.map (Over.forget S) (t j)
    exact F.preserves_isHomLift j.obj.hom (t j)
  refine ⟨⟨G.obj (Over.mk (𝟙 S)), F.w_obj _⟩, fun j => k j ≫ G.map (t j), fun j => ?_,
    fun {i j} u => ?_⟩
  · have := hk j
    have := ht j
    exact IsHomLift.comp_lift_id_left' p j.obj.left (k j) j.obj.hom (G.map (t j))
  · have hn : D.map u ≫ k j = k i ≫ G.map u.hom := e.inv.toNatTrans.naturality u
    have hu : u.hom ≫ t j = t i := by
      ext
      exact Over.w u.hom
    change D.map u ≫ k j ≫ G.map (t j) = k i ≫ G.map (t i)
    rw [reassoc_of% hn, ← G.map_comp, hu]

end FurtherNotions
