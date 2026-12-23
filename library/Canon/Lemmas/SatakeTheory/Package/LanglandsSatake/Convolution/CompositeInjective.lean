import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductParts

/-!
# Following a product with a universal class and the associativity of products

A map of graded classes along an isomorphism of spaces by an isomorphism of modules has a left
inverse, so following by it is injective. So following by the product of an object with a class
and then by the associativity is injective wherever following by the product is, and that product
is the map of the image family. The degrees of the parts of a composite are even when those of
both factors are, as they are for the composites of compositions of graphs.

## Main results

* `LanglandsSatake.even_of_relativeDimensionPart_comp_ne_bot`,
  `LanglandsSatake.even_partIndex_graphComp_map_id_comp`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Parts

universe z

open AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands LanglandsStatement

variable {k : Type z} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- **The relative dimensions of a composite are even** when those of both maps are. -/
theorem even_of_relativeDimensionPart_comp_ne_bot (g : X ⟶ Y) (f : Y ⟶ Z)
    (hg : ∀ r, relativeDimensionPart g r ≠ ⊥ → Even r)
    (hf : ∀ r, relativeDimensionPart f r ≠ ⊥ → Even r) {r : ℤ}
    (h : relativeDimensionPart (g ≫ f) r ≠ ⊥) : Even r := by
  rw [relativeDimensionPart_comp] at h
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h
  obtain ⟨i, h₁, h₂⟩ := Opens.mem_iSup.1 hx
  have hi := hg i ((Opens.ne_bot_iff_nonempty _).2 ⟨x, h₁⟩)
  have hj := hf (r - i) ((Opens.ne_bot_iff_nonempty _).2 ⟨_, h₂⟩)
  simpa using hi.add hj

variable {H : Type z} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The degrees of the classes along a composite of two compositions of graphs are even. -/
theorem even_partIndex_graphComp_map_id_comp (a b c d m m' : ℕ)
    (r : PartIndex (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d)) :
    Even (r.1 - ((jetsDimension k H (2 * m) + jetsDimension k H (2 * m') : ℕ) : ℤ)) := by
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ a d
  have := smooth_graphAmbient ρ b d
  have h₁ := smooth_prod_hom (smooth_graphAmbient ρ c d) (smooth_graphAmbient ρ b c)
  have h₂ := smooth_prod_hom h₁ (smooth_graphAmbient ρ a b)
  have h₃ := smooth_prod_hom (smooth_graphAmbient ρ b d) (smooth_graphAmbient ρ a b)
  push_cast
  exact (even_of_relativeDimensionPart_comp_ne_bot _ _
    (fun _ => even_of_relativeDimensionPart_graphComp_map_id_ne_bot ρ b c d)
    (fun _ => even_of_relativeDimensionPart_graphComp_ne_bot ρ a b d) r.2).sub
      ((even_jetsDimension k H m).add (even_jetsDimension k H m'))

end Parts

end SatakePackage.LanglandsSatake

end
