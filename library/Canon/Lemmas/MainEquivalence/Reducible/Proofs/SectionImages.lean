import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ProjectedImages
import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiplication
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Direct images of functions on a section

Let `s : Y ⟶ Z` be a map of perfect Artin stacks, and `A` the direct image of the unit along `s`.
The direct image of the restriction to `Y` of a sheaf `P` on `Z` is the product of `P` and `A`.  If
`s` is a section of a map `p`, then the direct image along `p` of this product is the restriction
of `P` to `Y`.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.vectorMul`: the projection formula.
* `SatakeTheory.MainEquivalence.IsDirectImage.nonempty_tensorLeft_comp_iso`: direct images of products
  with the functions on a section.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral MonoidalCategory
  SatakeTheory.CoarseFunctor Functor.OplaxMonoidal _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section General

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] {A P Q : C} (β : F.obj A ⟶ 𝟙_ D)

/-- The product with a function on the left. -/
private def leftMul (P : C) : F.obj (A ⊗ P) ⟶ F.obj P :=
  δ F A P ≫ β ▷ F.obj P ≫ (λ_ (F.obj P)).hom

private theorem map_whiskerLeft_comp_leftMul (f : P ⟶ Q) :
    F.map (A ◁ f) ≫ leftMul F β Q = leftMul F β P ≫ F.map f := by
  rw [leftMul, leftMul, ← δ_natural_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  simp only [Category.assoc]

private theorem map_braiding_comp_leftMul {C D : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Braided] {A : C} (β : F.obj A ⟶ 𝟙_ D) (P : C) :
    F.map (β_ P A).hom ≫ leftMul F β P = vectorMul F (𝟙 (F.obj P)) β := by
  rw [leftMul, vectorMul, Functor.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality_right_assoc,
    braiding_leftUnitor, id_tensorHom]

end General

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {p : Z ⟶ Y} {s : Y ⟶ Z}
  (hY : IsPerfectArtinStack Y) (hZ : IsPerfectArtinStack Z) {A : sheafColours Z}
  {β : (colourPullback s).obj A ⟶ 𝟙_ _} (hβ : IsDirectImage s β)

include hY hZ hβ

private theorem isDirectImage_leftMul (P : sheafColours Z) :
    IsDirectImage s (leftMul (colourPullback s) β P) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, a, hpf, hl⟩ :=
    exists_pushforward_perfect (isCoCartesianFamily_moduleFamilyProj k) s hY hZ
  have : (colourPullback s).IsLeftAdjoint := hl
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourPullback s)
  have : ∀ A B, IsIso (adj.projectionMapRight A B) :=
    InfinityCat.Operators.isIso_projectionMapRight _ a hpf adj
  intro N
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((λ_ ((colourPullback s).obj P)).homToEquiv.bijective.comp
      (adj.bijective_whiskerRight hβ (B := P) N))
  simp only [Function.comp_apply, Iso.homToEquiv_apply, leftMul, Category.assoc]

/-- **The projection formula** between perfect Artin stacks. -/
theorem IsDirectImage.vectorMul (P : sheafColours Z) :
    IsDirectImage s (vectorMul (colourPullback s) (𝟙 ((colourPullback s).obj P)) β) := by
  intro N
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((isDirectImage_leftMul hY hZ hβ P N).comp (β_ P A).homToEquiv.bijective)
  rw [← map_braiding_comp_leftMul, Function.comp_apply, Iso.homToEquiv_apply, Functor.map_comp,
    Category.assoc]

/-- **Products with the functions on a section** are pullback along the section. -/
theorem IsDirectImage.nonempty_tensorLeft_comp_iso (hs : s ≫ p = 𝟙 Y)
    {R : sheafColours Z ⥤ sheafColours Y} (a : colourPullback p ⊣ R) :
    Nonempty (tensorLeft A ⋙ R ≅ colourPullback s) := by
  obtain ⟨κ, -⟩ := exists_colourPullback_id hs
  exact ⟨NatIso.ofComponents (fun P => @asIso _ _ _ _
      (directImageArrow κ a Adjunction.id (leftMul (colourPullback s) β P))
        (isIso_directImageArrow κ a _ (isDirectImage_leftMul hY hZ hβ P)))
    fun f => map_comp_directImageArrow κ a _ (map_whiskerLeft_comp_leftMul _ β f)⟩

end SatakeTheory.MainEquivalence

end
