import Canon.Lemmas.LanglandsSatake.Convolution.SmoothSpaces

/-!
# The pentagon over smooth spaces

On smooth spaces with smooth maps the associators of products satisfy the pentagon: the
hypothesis on spaces of `AssociatorSystem.pentagon_of`.

## Main results

* `LanglandsSatake.SmoothSpace.tensorMap_map`
* `LanglandsSatake.SmoothSpace.pentagon_assocV`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

namespace SmoothSpace

open _root_.LanglandsSatake.SmoothSpace

variable {k : Type u} [Field k]

/-- The product of two smooth maps, as the bifunctor of products gives it. -/
abbrev tensorMap {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) : P.prod Q ⟶ U.prod W :=
  prodMap f (𝟙 Q) ≫ prodMap (𝟙 U) g

/-- The product of two maps is the product of the maps of schemes. -/
theorem tensorMap_map {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    (tensorMap f g).map = prod.map f.map g.map := by
  exact (prod.map_map _ _ _ _).trans (by rw [SmoothSpace.id_map, SmoothSpace.id_map,
      Category.comp_id, Category.id_comp])

variable {assocV : ∀ P Q R : SmoothSpace k, (P.prod Q).prod R ⟶ P.prod (Q.prod R)}
  (hV : ∀ P Q R, (assocV P Q R).map = (Limits.prod.associator P.toOver Q.toOver R.toOver).hom)

include hV in
/-- **The associators of products of smooth spaces satisfy the pentagon.** -/
theorem pentagon_assocV (P Q R S : SmoothSpace k) :
    (tensorMap (assocV P Q R) (𝟙 S) ≫ assocV P (Q.prod R) S) ≫
        tensorMap (𝟙 P) (assocV Q R S) =
      assocV (P.prod Q) R S ≫ assocV P Q (R.prod S) := by
  refine hom_ext ?_
  show ((tensorMap (assocV P Q R) (𝟙 S)).map ≫ (assocV P (Q.prod R) S).map) ≫
      (tensorMap (𝟙 P) (assocV Q R S)).map =
    (assocV (P.prod Q) R S).map ≫ (assocV P Q (R.prod S)).map
  rw [tensorMap_map, tensorMap_map, hV, hV, hV, hV, hV, SmoothSpace.id_map, SmoothSpace.id_map]
  exact (Category.assoc _ _ _).trans (prod.pentagon P.toOver Q.toOver R.toOver S.toOver)

end SmoothSpace

end SatakePackage.LanglandsSatake

end
