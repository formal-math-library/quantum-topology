import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedSplits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps
import Canon.Lemmas.MainEquivalence.Reducible.SeparatedSquares

/-!
# Values in products of labels separate

A label `A ⊗ A₂` has at each point the product of the values of `A` and of `A₂`.  So a product of
values of such labels is the product of the values of the `A` times that of the values of the `A₂`.

## Main definition and results

* `SatakeTheory.MainEquivalence.separateValues`: products of values separate.
* `SatakeTheory.MainEquivalence.separateValues_naturality`: maps of labels.
* `SatakeTheory.MainEquivalence.exchangeProduct_comp_separateValues`: neighbours change places.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Two neighbours may change places before factors separate. -/
theorem exchangeFactors_comp_separateTuple {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞]
    [BraidedCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟] [SymmetricCategory 𝒟] (F : 𝒞 ⥤ 𝒟)
    [F.LaxBraided] {n : ℕ} (i : Fin n) {a b c : Fin (n + 1) → 𝒟} {a' b' c' : Fin (n + 1) → 𝒞}
    {m : ∀ j, c j ⟶ a j ⊗ b j} {m' : ∀ j, c' j ⟶ a' j ⊗ b' j}
    {u : ∀ j, c (exchangeIndex i j) ⟶ F.obj (c' j)} {u₁ : ∀ j, a (exchangeIndex i j) ⟶ F.obj (a' j)}
    {u₂ : ∀ j, b (exchangeIndex i j) ⟶ F.obj (b' j)}
    (h : ∀ j, u j ≫ F.map (m' j) = m (exchangeIndex i j) ≫ (u₁ j ⊗ₘ u₂ j) ≫ μ F (a' j) (b' j)) :
    (exchangeFactors i c ≫ tupleMap F u) ≫ F.map (tensorTupleMap m' ≫ separateFactors a' b') =
      (tensorTupleMap m ≫ separateFactors a b) ≫
        (exchangeFactors i a ≫ tupleMap F u₁ ⊗ₘ exchangeFactors i b ≫ tupleMap F u₂) ≫ μ F _ _ := by
  rw [Category.assoc, separateTuple_square F h, Category.assoc, Category.assoc, ← Category.assoc,
    ← exchangeFactors_naturality, Category.assoc, ← Category.assoc (exchangeFactors i _),
    exchangeFactors_comp_separateFactors, Category.assoc, tensorHom_comp_tensorHom_assoc]

variable {k : Type u} [Field k] [CharZero k] {Y Y' Q : Prestack k} {g : Y ⟶ Y'} {p : Y ⟶ Q}
  {p' : Y' ⟶ Q}

/-- Pullback along a composite and the values of a product. -/
theorem eqToHom_comp_map_δ (h : g ≫ p' = p) (A C : sheafColours Q) :
    eqToHom (colourPullback_obj_of_comp h (A ⊗ C)) ≫ (colourPullback g).map
        (δ (colourPullback p') A C) = δ (colourPullback p) A C ≫
      (eqToHom (colourPullback_obj_of_comp h A) ⊗ₘ eqToHom (colourPullback_obj_of_comp h C)) ≫
        μ (colourPullback g) _ _ := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have key : ∃ e : colourPullback p ⟶ colourPullback p' ⋙ colourPullback g, NatTrans.IsMonoidal e ∧
      ∀ A, e.app A = eqToHom (colourPullback_obj_of_comp h A) :=
    ⟨(RankOne.pullbackColourMapOfEq hm h).hom, inferInstance, fun A =>
      (RankOne.exists_pullbackColourMapOfEq_app hm h A).choose_spec⟩
  obtain ⟨e, _, he⟩ := key
  have key := app_comp_map_δ e A C
  rwa [he, he, he] at key

variable {𝒱 𝒱₂ 𝒲 𝒲₂ : Type*} [Category* 𝒱] [Category* 𝒱₂] [Category* 𝒲] [Category* 𝒲₂]
  (A : 𝒱 ⥤ sheafColours Q) (A₂ : 𝒱₂ ⥤ sheafColours Q) (E : 𝒲 ⥤ 𝒱) (E₂ : 𝒲₂ ⥤ 𝒱₂) {n : ℕ}

/-- **Values of products of labels separate.** -/
def separateValues (p : Y ⟶ Q) (v : Fin n → (Y ⟶ Q)) (U : 𝒱 × 𝒱₂) (W : Fin n → 𝒲 × 𝒲₂) :
    (valueProducts (A.prod A₂ ⋙ MonoidalCategory.tensor _) (E.prod E₂) p v).obj (U, W) ⟶
      (valueProducts A E p v).obj (U.1, fun j => (W j).1) ⊗
        (valueProducts A₂ E₂ p v).obj (U.2, fun j => (W j).2) :=
  (δ (colourPullback p) (A.obj U.1) (A₂.obj U.2) ⊗ₘ
    (tensorTupleMap fun j => δ (colourPullback (v j)) (A.obj (E.obj (W j).1))
      (A₂.obj (E₂.obj (W j).2))) ≫ separateFactors _ _) ≫ tensorμ _ _ _ _

instance isIso_separateValues (p : Y ⟶ Q) (v : Fin n → (Y ⟶ Q)) (U : 𝒱 × 𝒱₂)
    (W : Fin n → 𝒲 × 𝒲₂) : IsIso (separateValues A A₂ E E₂ p v U W) :=
  isIso_separate (inferInstanceAs (IsIso (δ (colourPullback p) _ _)))
    (isIso_separateTuple fun j => inferInstanceAs (IsIso (δ (colourPullback (v j)) _ _)))

/-- Values separate naturally in the labels. -/
theorem separateValues_naturality (p : Y ⟶ Q) (v : Fin n → (Y ⟶ Q)) {U U' : 𝒱 × 𝒱₂} (u : U ⟶ U')
    {W W' : Fin n → 𝒲 × 𝒲₂} (w : W ⟶ W') :
    (valueProducts (A.prod A₂ ⋙ MonoidalCategory.tensor _) (E.prod E₂) p v).map (Prod.mkHom u w) ≫
        separateValues A A₂ E E₂ p v U' W' =
      separateValues A A₂ E E₂ p v U W ≫
        ((valueProducts A E p v).map (Prod.mkHom u.1 fun j => (w j).1) ⊗ₘ
          (valueProducts A₂ E₂ p v).map (Prod.mkHom u.2 fun j => (w j).2)) :=
  separate_naturality (δ_natural (colourPullback p) (A.map u.1) (A₂.map u.2)).symm
    (separateTuple_naturality fun j =>
      (δ_natural (colourPullback (v j)) (A.map (E.map (w j).1)) (A₂.map (E₂.map (w j).2))).symm)

/-- **Neighbouring labels change places** before values separate. -/
theorem exchangeProduct_comp_separateValues (i : Fin n) {v : Fin (n + 1) → (Y ⟶ Q)}
    {v' : Fin (n + 1) → (Y' ⟶ Q)} (h : g ≫ p' = p) (h' : ∀ j, g ≫ v' j = v (exchangeIndex i j))
    (U : 𝒱 × 𝒱₂) (W : Fin (n + 1) → 𝒲 × 𝒲₂) :
    exchangeProduct i h h' (A.obj U.1 ⊗ A₂.obj U.2)
          (fun j => A.obj (E.obj (W j).1) ⊗ A₂.obj (E₂.obj (W j).2)) ≫
        (colourPullback g).map (separateValues A A₂ E E₂ p' v' U (W ∘ exchangeIndex i)) =
      separateValues A A₂ E E₂ p v U W ≫
        (exchangeProduct i h h' (A.obj U.1) (fun j => A.obj (E.obj (W j).1)) ⊗ₘ
          exchangeProduct i h h' (A₂.obj U.2) fun j => A₂.obj (E₂.obj (W j).2)) ≫
            μ (colourPullback g) _ _ :=
  separate_square (colourPullback g) (eqToHom_comp_map_δ h _ _)
    (exchangeFactors_comp_separateTuple (colourPullback g) i fun j => eqToHom_comp_map_δ (h' j) _ _)

end SatakeTheory.MainEquivalence

end
