import Canon.Lemmas.MainEquivalence.Action.ExteriorAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TwoVariables

/-!
# Left adjoints on exterior products of stable infinity-categories

Let `c₀ : D₀ ⟶ C₀` and `c₁ : D₁ ⟶ C₁` be functors of stable infinity-categories that preserve small
colimits and agree on exterior products with the objects of a third one. If the exterior products
satisfy a Künneth formula and generate, a left adjoint of `c₀` on homotopy categories gives one of
`c₁`, and these agree on exterior products.

## Main results

* `SatakeTheory.StableHomotopy.exists_leftAdjoint_of_products`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat Limits ExteriorProduct
  Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.StableHomotopy

variable [UnivLE.{w, u}] {A D₀ D₁ C₀ C₁ : SSet.{u}} {hA : IsStableCategory A}
  {hD₀ : IsStableCategory D₀} {hD₁ : IsStableCategory D₁} {hC₀ : IsStableCategory C₀}
  {hC₁ : IsStableCategory C₁}

/-- The functor of two variables preserves coproducts in the second one. -/
theorem preservesCoproducts_map₂_obj {E : A ⊗ D₀ ⟶ D₁} (hE : PreservesColimitsInEachVariable.{w} E)
    (h : SSet.IsCocomplete.{w} D₀) (X : StableHomotopy hA) (J : Type w) :
    PreservesColimitsOfShape (Discrete J) ((map₂ hA hD₀ hD₁ E).obj X) := by
  obtain ⟨a, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective X
  exact map₂_obj (hA := hA) (hC := hD₀) (hD := hD₁) E a ▸
    FurtherTheory.StableHomotopy.preservesCoproducts h (hE.2 a) J

/-- **Left adjoints and exterior products**: a left adjoint of a functor gives one of its exterior
product, under a Künneth formula. -/
theorem exists_leftAdjoint_of_products (cA : SSet.IsCocomplete.{w} A)
    (cD₀ : SSet.IsCocomplete.{w} D₀) (cD₁ : SSet.IsCocomplete.{w} D₁)
    (cC₀ : SSet.IsCocomplete.{w} C₀) (cC₁ : SSet.IsCocomplete.{w} C₁)
    {E : A ⊗ D₀ ⟶ D₁} (hE : PreservesColimitsInEachVariable.{w} E)
    {Q : A ⊗ C₀ ⟶ C₁} (hQ : PreservesColimitsInEachVariable.{w} Q)
    {c₀ : D₀ ⟶ C₀} (hc₀ : SSet.PreservesSmallColimits.{w} c₀)
    {c₁ : D₁ ⟶ C₁} (hc₁ : SSet.PreservesSmallColimits.{w} c₁)
    (h : AreNaturallyEquivalent (E ≫ c₁) (A ◁ c₀ ≫ Q))
    {e₀ : StableHomotopy hC₀ ⥤ StableHomotopy hD₀} (adj₀ : e₀ ⊣ map hD₀ hC₀ c₀)
    [∀ M, ((map₂ hA hD₀ hD₁ E).obj M).Additive] [∀ M, ((map₂ hA hC₀ hC₁ Q).obj M).Additive]
    {𝒩 : ObjectProperty (StableHomotopy hA)} [𝒩.IsStableUnderShift ℤ]
    {ℳ : StableHomotopy hA → ObjectProperty (StableHomotopy hA)}
    {ι : StableHomotopy hA → StableHomotopy hA → Type*} (f : ∀ N M, ι N M → (N ⟶ M))
    (hp : ∀ N, 𝒩 N → ∀ X, factorsFiniteSums.{w} (StableHomotopy hD₀) X →
      factorsFiniteSums.{w} (StableHomotopy hD₁) (((map₂ hA hD₀ hD₁ E).obj N).obj X) ∧
        ∀ M, ℳ N M → ∀ G, Function.Bijective (sumMap (map₂ hA hD₀ hD₁ E) (f N M) X G))
    (hq : ∀ N, 𝒩 N → ∀ X, factorsFiniteSums.{w} (StableHomotopy hC₀) X →
      factorsFiniteSums.{w} (StableHomotopy hC₁) (((map₂ hA hC₀ hC₁ Q).obj N).obj X) ∧
        ∀ M, ℳ N M → ∀ G, Function.Bijective (sumMap (map₂ hA hC₀ hC₁ Q) (f N M) X G))
    (hD : ∀ N, 𝒩 N → ∀ Y, (products (map₂ hA hD₀ hD₁ E) (ℳ N)).localizingClosure.{w} Y)
    (hC : ∀ X, (factorsFiniteSums.{w} (StableHomotopy hC₀)).localizingClosure.{w} X)
    (hC' : ∀ Y, (products (map₂ hA hC₀ hC₁ Q) 𝒩).localizingClosure.{w} Y)
    (hT : ∀ N, 𝒩.localizingClosure.{w} N) :
    ∃ (e₁ : StableHomotopy hC₁ ⥤ StableHomotopy hD₁) (_ : e₁ ⊣ map hD₁ hC₁ c₁),
      Nonempty (map₂ hA hC₀ hC₁ Q ⋙ (Functor.whiskeringRight _ _ _).obj e₁ ≅
        map₂ hA hD₀ hD₁ E ⋙ (Functor.whiskeringLeft _ _ _).obj e₀) := by
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hA) cA
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD₀) cD₀
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hD₁) cD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC₀) cC₀
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC₁) cC₁
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hD₀) (hD := hC₀) hc₀
  obtain ⟨_, _⟩ := exists_isTriangulated_map (hC := hD₁) (hD := hC₁) hc₁
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD₀) (hD := hC₀) cD₀ hc₀
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD₁) (hD := hC₁) cD₁ hc₁
  choose _ _ using exists_isTriangulated_map₂_obj (hA := hA) (hC := hD₀) (hD := hD₁) hE
  choose _ _ using exists_isTriangulated_map₂_obj (hA := hA) (hC := hC₀) (hD := hC₁) hQ
  choose _ _ using exists_isTriangulated_map₂_flip_obj (hA := hA) (hC := hD₀) (hD := hD₁) hE
  choose _ _ using exists_isTriangulated_map₂_flip_obj (hA := hA) (hC := hC₀) (hD := hC₁) hQ
  have := preservesCoproducts_map₂_flip_obj (hA := hA) (hC := hD₀) (hD := hD₁) hE cA
  have := preservesCoproducts_map₂_flip_obj (hA := hA) (hC := hC₀) (hD := hC₁) hQ cA
  have := preservesCoproducts_map₂_obj (hA := hA) (hD₀ := hD₀) (hD₁ := hD₁) hE cD₀
  have := preservesCoproducts_map₂_obj (hA := hA) (hD₀ := hC₀) (hD₁ := hC₁) hQ cC₀
  obtain ⟨κ⟩ := nonempty_map₂_iso (hA := hA) (hC := hD₀) (hD := hC₁) h
  rw [map₂_comp (hD := hD₁), map₂_whiskerLeft (hC := hC₀)] at κ
  have := isRightAdjoint_of_products κ adj₀ f hp hq hD hC hC'
  let adj₁ := Adjunction.ofIsRightAdjoint (map hD₁ hC₁ c₁)
  have := isIso_comparison κ adj₀ f hp hq hD hC adj₁ hT
  exact ⟨_, adj₁, ⟨asIso (comparison κ adj₀ adj₁)⟩⟩

end SatakeTheory.StableHomotopy

end
