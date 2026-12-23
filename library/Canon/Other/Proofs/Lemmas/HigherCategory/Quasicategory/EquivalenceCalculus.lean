import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits

/-!
# Calculus of categorical equivalences

Between quasicategories categorical equivalences cancel on the right, and their finite products
are categorical equivalences.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace SSet

variable {X Y Z : SSet.{u}}

/-- A map with an inverse up to equivalence of maps is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_areEquivalentMaps [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (g : Y ⟶ X) (h : AreEquivalentMaps (f ≫ g) (𝟙 X))
    (h' : AreEquivalentMaps (g ≫ f) (𝟙 Y)) : IsCategoricalEquivalence_o f :=
  ⟨g, h.symm.exists_homotopy, h'.exists_homotopy⟩

/-- A map followed by a categorical equivalence into one is a categorical equivalence. -/
theorem IsCategoricalEquivalence_o.of_comp [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    {e : Y ⟶ Z} (he : IsCategoricalEquivalence_o e) (hfe : IsCategoricalEquivalence_o (f ≫ e)) :
    IsCategoricalEquivalence_o f := by
  obtain ⟨r, ⟨η, hη⟩, ε, hε⟩ := id hfe
  refine isCategoricalEquivalence_of_areEquivalentMaps (e ≫ r) ?_ (.of_postcomp he ?_)
  · simpa using (AreEquivalentMaps.of_homotopy η hη).symm
  · simpa using (AreEquivalentMaps.of_homotopy ε hε).precomp e

/-- Composites of categorical equivalences of quasicategories are categorical equivalences. -/
theorem IsCategoricalEquivalence_o.comp [Quasicategory X] [Quasicategory Z] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsCategoricalEquivalence_o f) (hg : IsCategoricalEquivalence_o g) :
    IsCategoricalEquivalence_o (f ≫ g) := by
  obtain ⟨f', ⟨η, hη⟩, ε, hε⟩ := hf
  obtain ⟨g', ⟨η', hη'⟩, ε', hε'⟩ := hg
  refine isCategoricalEquivalence_of_areEquivalentMaps (g' ≫ f') (.trans ?_
    (AreEquivalentMaps.of_homotopy η hη).symm) (.trans ?_ (AreEquivalentMaps.of_homotopy ε' hε'))
  · simpa using ((AreEquivalentMaps.of_homotopy η' hη').symm.precomp f).postcomp f'
  · simpa using ((AreEquivalentMaps.of_homotopy ε hε).precomp g').postcomp g

variable {ι : Type}

/-- Products of quasicategories are quasicategories. -/
theorem quasicategory_of_bijective {A : ι → SSet.{u}} {π : ∀ i, X ⟶ A i}
    (hπ : ∀ m, Function.Bijective fun (x : X.obj m) i ↦ (π i).app m x)
    (hA : ∀ i, Quasicategory (A i)) : Quasicategory X where
  hornFilling' _ _ σ₀ h0 hn := by
    choose σ hσ using fun i ↦ (hA i).hornFilling' (σ₀ ≫ π i) h0 hn
    obtain ⟨τ, hτ⟩ := exists_hom_of_bijective hπ σ
    exact ⟨τ, hom_ext_of_bijective hπ fun i ↦ by rw [Category.assoc, hτ, hσ]⟩

/-- Finite products of categorical equivalences of quasicategories are categorical
equivalences. -/
theorem IsCategoricalEquivalence_o.piMap [Finite ι] {A B : ι → SSet.{u}}
    (hA : ∀ i, Quasicategory (A i)) (hB : ∀ i, Quasicategory (B i)) (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, IsCategoricalEquivalence_o (f i)) : IsCategoricalEquivalence_o (Limits.Pi.map f) := by
  choose g hη hε using hf
  have := quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct A)) hA
  have := quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct B)) hB
  refine isCategoricalEquivalence_of_areEquivalentMaps (Limits.Pi.map g)
    (.pi fun i ↦ ?_) (.pi fun i ↦ ?_)
  · obtain ⟨η, h⟩ := hη i
    simpa using (AreEquivalentMaps.of_homotopy η h).symm.precomp (Pi.π A i)
  · obtain ⟨ε, h⟩ := hε i
    simpa using (AreEquivalentMaps.of_homotopy ε h).precomp (Pi.π B i)

/-- Maps into a family of factors form a categorical equivalence if the factors are products up to
categorical equivalence and the composites into all their factors form one. -/
theorem IsCategoricalEquivalence_o.of_piFlatten {κ μ : Type} [Finite ι] [Finite μ] [Quasicategory X]
    [Quasicategory Y] {A : ι → SSet.{u}} (hA : ∀ i, Quasicategory (A i)) (e : ι × μ ≃ κ)
    {f : ∀ i, X ⟶ A i} {g : ∀ i, μ → (A i ⟶ Y)} {c : κ → (X ⟶ Y)}
    (hg : ∀ i, IsCategoricalEquivalence_o (Pi.lift (g i)))
    (hc : ∀ i j, f i ≫ g i j = c (e (i, j))) (h : IsCategoricalEquivalence_o (Pi.lift c)) :
    IsCategoricalEquivalence_o (Pi.lift f) := by
  have := quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct A)) hA
  have hB : Quasicategory (∏ᶜ fun _ : μ ↦ Y) :=
    quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct _)) fun _ ↦ ‹_›
  let r : (∏ᶜ fun _ : ι ↦ ∏ᶜ fun _ : μ ↦ Y) ⟶ ∏ᶜ fun _ : κ ↦ Y :=
    Pi.lift fun k ↦ Pi.π _ (e.symm k).1 ≫ Pi.π _ (e.symm k).2
  have : IsIso r := ⟨Pi.lift fun i ↦ Pi.lift fun j ↦ Pi.π _ (e (i, j)),
    Pi.hom_ext _ _ fun i ↦ Pi.hom_ext _ _ fun j ↦ by simp [r],
    Pi.hom_ext _ _ fun k ↦ by simp [r]⟩
  refine ((IsCategoricalEquivalence_o.piMap hA (fun _ ↦ hB) _ hg).comp_isIso r).of_comp
    (Eq.mp (congrArg IsCategoricalEquivalence_o (Pi.hom_ext _ _ fun k ↦ ?_)) h)
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  simp [r, hc]

end SSet
