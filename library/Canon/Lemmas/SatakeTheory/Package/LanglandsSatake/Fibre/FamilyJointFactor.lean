import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.RelativeDimensionParts

/-!
# One class from the module of a family to that of a fibre

Let `f : S ⟶ T` be smooth with fibre `f₀ : S₀ ⟶ T₀` along closed immersions, the relative
dimensions of `f₀` being those of `f`, `Ψ` a family of classes by codimension out of `f^* L` into
`K` and `e` a class of degree one of the fibre of `K`.  When `N`, the lowest cohomology of the
direct image of the fibre, carries a universal family `ψ` by codimension and `L` has no map to its
next cohomology, one class of degree one from `L` to `N` followed by `ψ` is `Ψ` followed by `e`.
The fibres enter through exact functors with exchange `θ` which agree with the direct images on
holonomic modules, as the images of slices do.

## Main results

* `LanglandsSatake.preimage_codimensionLocus_of_square`: the parts of the fibre.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedCategory
  CategoryTheory.Abelian

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

section Parts

/-- **The parts of a fibre** are the preimages of those of the family, when the inclusions of the
fibres in the source and in the target lower the dimensions by the same number. -/
theorem preimage_codimensionLocus_of_square {k : Type u} [Field k]
    {X Y X₀ Y₀ : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth X₀.hom]
    [Smooth Y₀.hom] (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀) (γ : X₀ ⟶ X) (ι : Y₀ ⟶ Y) (h : γ ≫ f = f₀ ≫ ι)
    (c : ℕ) (hγ : ∀ m x, x ∈ dimensionLocus X₀ m → γ.left x ∈ dimensionLocus X (m + c))
    (hι : ∀ m y, y ∈ dimensionLocus Y₀ m → ι.left y ∈ dimensionLocus Y (m + c)) (δ n : ℕ) :
    γ.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n := by
  rw [codimensionLocus_eq_relativeDimensionPart, codimensionLocus_eq_relativeDimensionPart]
  refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X₀) x
  obtain ⟨l, hl⟩ := exists_mem_dimensionLocus (X := Y₀) (f₀.left x)
  have hx : f.left (γ.left x) = ι.left (f₀.left x) :=
    congrArg (fun e : X₀ ⟶ Y => e.left x) h
  show γ.left x ∈ relativeDimensionPart f _ ↔ x ∈ relativeDimensionPart f₀ _
  rw [mem_relativeDimensionPart_iff f (hγ m x hm) (hx ▸ hι l _ hl),
    mem_relativeDimensionPart_iff f₀ hm hl]
  omega

end Parts

end SatakePackage.LanglandsSatake

end
