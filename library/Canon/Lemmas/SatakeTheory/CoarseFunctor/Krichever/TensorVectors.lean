import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors

/-!
# Vectors and products with a colour

Let `V` be an object of a monoidal category, for example a colour.  A vector in the value of `V` at
a point gives a natural map from the values of objects to the values of their products with `V`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.tensorVector`: the natural map.
* `SatakeTheory.CoarseFunctor.map_tensorVector_comp`: maps out of the value of a product, at a vector.
* `SatakeTheory.CoarseFunctor.eq_of_tensorVector_comp`: they are determined by these at spanning
  vectors.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {A C P D E : Type*} [Category* A] [Category* C] [Category* P] [Category* D]
  [MonoidalCategory D] [Category* E] [MonoidalCategory E] {p F : A ⥤ C} {y : C ⥤ P} {z : A ⥤ P}
  {tC : C ⥤ D} {tP : P ⥤ E} {G : D ⥤ E} [G.Monoidal] {V : D} (ζ : p ⋙ y ≅ z)
  (ω : y ⋙ tP ≅ tC ⋙ G) (θ : F ⋙ tC ≅ (p ⋙ tC) ⋙ tensorLeft V)

/-- The values at a point of the products with a colour. -/
def tensorValue : (F ⋙ y) ⋙ tP ≅ (z ⋙ tP) ⋙ tensorLeft (G.obj V) :=
  Functor.isoWhiskerLeft F ω ≪≫ Functor.isoWhiskerRight θ G ≪≫
    Functor.isoWhiskerLeft (p ⋙ tC) (commTensorLeft G V).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft p ω.symm ≪≫ Functor.isoWhiskerRight ζ tP)
        (tensorLeft (G.obj V))

variable [tP.Full] [tP.Faithful]

/-- A vector in the value of a colour gives maps to the values of products with the colour. -/
def tensorVector (u : 𝟙_ E ⟶ G.obj V) : z ⟶ F ⋙ y :=
  ((Functor.FullyFaithful.ofFullyFaithful tP).whiskeringRight A).preimage
    (Functor.whiskerLeft (z ⋙ tP) ((leftUnitorNatIso E).inv ≫ (tensoringLeft E).map u) ≫
      (tensorValue ζ ω θ).inv)

variable {N : A} {Q : P}

/-- Maps out of the value of a product, at a vector. -/
theorem map_tensorVector_comp (u : 𝟙_ E ⟶ G.obj V) (g : y.obj (F.obj N) ⟶ Q) :
    tP.map ((tensorVector ζ ω θ u).app N ≫ g) =
      coordAt u ((tensorValue ζ ω θ).inv.app N ≫ tP.map g) := by
  have h : tP.map ((tensorVector ζ ω θ u).app N) = _ := tP.map_preimage _
  rw [tP.map_comp, h, coordAt]
  simp

/-- **Maps out of the value of a product** are determined by their values at spanning vectors. -/
theorem eq_of_tensorVector_comp {ν : Type*} {u : ν → (𝟙_ E ⟶ G.obj V)} (hu : IsSpanning u)
    {g g' : y.obj (F.obj N) ⟶ Q}
    (h : ∀ v, (tensorVector ζ ω θ (u v)).app N ≫ g = (tensorVector ζ ω θ (u v)).app N ≫ g') :
    g = g' := by
  refine tP.map_injective ((cancel_epi ((tensorValue ζ ω θ).inv.app N)).1 (hu _ _ _ _ fun v => ?_))
  rw [← map_tensorVector_comp, h, map_tensorVector_comp]

end SatakeTheory.CoarseFunctor

end
