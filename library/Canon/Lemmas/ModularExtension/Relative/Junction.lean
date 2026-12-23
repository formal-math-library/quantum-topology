import Canon.Lemmas.TensorCat.Centralizer
import Canon.TensorCat.DrinfeldCenter

/-!
# Centralizing objects of the centre with isomorphic underlying objects

Let `V` and `V'` be objects of the Drinfeld centre with isomorphic underlying objects, and so `W`
and `W'`. If `V` centralizes `W` and `W'`, and `V'` centralizes `W`, then `V'` centralizes `W'`:
`TensorCat.DrinfeldCenter.centralize_of_forget_iso`. For each of these conditions says that the
half-braiding of the first object is the inverse of that of the second.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat.DrinfeldCenter

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

/-- The half-braidings of objects that centralize each other are inverse. -/
theorem halfBraiding_comp_halfBraiding {V W : DrinfeldCenter F} (h : Centralize V W) :
    (halfBraiding V ((forget F).obj W)).hom ≫ (halfBraiding W ((forget F).obj V)).hom = 𝟙 _ :=
  congrArg (forget F).map h

/-- **Three centralizing pairs give the fourth.** -/
theorem centralize_of_forget_iso {V V' W W' : DrinfeldCenter F}
    (i : (forget F).obj V ≅ (forget F).obj V') (k : (forget F).obj W ≅ (forget F).obj W')
    (h : Centralize V W) (h₁ : Centralize V W') (h₂ : Centralize V' W) : Centralize V' W' := by
  let U := (forget F).obj
  have e₁ : i.hom ▷ U W ≫ (halfBraiding V' (U W)).hom =
      (halfBraiding V (U W)).hom ≫ U W ◁ i.hom := by
    rw [← cancel_epi (halfBraiding W (U V)).hom, ← halfBraiding_naturality_assoc W i.hom,
      halfBraiding_comp_halfBraiding h₂.symm, reassoc_of% halfBraiding_comp_halfBraiding h.symm,
      Category.comp_id]
  have e₂ : i.hom ▷ U W' ≫ (halfBraiding V' (U W')).hom =
      (halfBraiding V (U W')).hom ≫ U W' ◁ i.hom := by
    rw [← cancel_epi (U V ◁ k.hom), whisker_exchange_assoc, halfBraiding_naturality V' k.hom,
      reassoc_of% e₁, whisker_exchange, halfBraiding_naturality_assoc V k.hom]
  refine hom_ext ?_
  change (halfBraiding V' (U W')).hom ≫ (halfBraiding W' (U V')).hom = 𝟙 _
  rw [← cancel_epi (i.hom ▷ U W'), reassoc_of% e₂, halfBraiding_naturality W' i.hom,
    reassoc_of% halfBraiding_comp_halfBraiding h₁, Category.comp_id]

end TensorCat.DrinfeldCenter
