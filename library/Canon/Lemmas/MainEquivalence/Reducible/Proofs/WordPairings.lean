import Canon.Lemmas.MainEquivalence.Reducible.Pairings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitProducts

/-!
# Pairings of products of values

Let `Y` be a prestack with maps `p` and `v j` to a prestack `B`.  Pairings of sheaves on `B` give
pairings of the products of their pullbacks along these maps, and products of dual sheaves are dual.
The maps that exchange two neighbouring factors of such products and those that split a factor keep
the pairings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valuesPairing`: pairings of products of values.
* `SatakeTheory.MainEquivalence.exists_exactPairing_values`: products of values of dual sheaves are
  dual.
* `SatakeTheory.MainEquivalence.exchangeProduct_valuesPairing`,
  `SatakeTheory.MainEquivalence.moveProduct_valuesPairing`,
  `SatakeTheory.MainEquivalence.joinProduct_valuesPairing`: exchanged factors and factors that split.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Monoidal

variable {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞]

/-- The image of a pairing under a composite. -/
theorem mapPairing_comp {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] (F : 𝒜 ⥤ 𝒞) [F.Monoidal]
    (G : 𝒞 ⥤ 𝒟) [G.Monoidal] {A A' : 𝒜} (p : A ⊗ A' ⟶ 𝟙_ 𝒜) :
    mapPairing (F ⋙ G) p = mapPairing G (mapPairing F p) := by
  simp [mapPairing]

/-- Monoidal transformations keep pairings. -/
theorem app_mapPairing {F F' : 𝒜 ⥤ 𝒞} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F')
    [NatTrans.IsMonoidal τ] {A A' : 𝒜} (p : A ⊗ A' ⟶ 𝟙_ 𝒜) :
    (τ.app A ⊗ₘ τ.app A') ≫ mapPairing F' p = mapPairing F p := by
  rw [mapPairing, ← NatTrans.IsMonoidal.tensor_assoc, ← τ.naturality_assoc,
    NatTrans.IsMonoidal.app_unit_comp_η, mapPairing]

variable [BraidedCategory 𝒜] [BraidedCategory 𝒞] (G : 𝒜 ⥤ 𝒞) [G.Braided] {a a' b b' : 𝒜}
  {x x' y y' : 𝒞} {p : x ⊗ x' ⟶ 𝟙_ 𝒞} {q : y ⊗ y' ⟶ 𝟙_ 𝒞} {p₀ : a ⊗ a' ⟶ 𝟙_ 𝒜}
  {q₀ : b ⊗ b' ⟶ 𝟙_ 𝒜}

/-- The value in a product splits, with the pairings. -/
theorem δ_mulPairing (p : a ⊗ a' ⟶ 𝟙_ 𝒜) (q : b ⊗ b' ⟶ 𝟙_ 𝒜) :
    (δ G a b ⊗ₘ δ G a' b') ≫ mulPairing (mapPairing G p) (mapPairing G q) =
      mapPairing G (mulPairing p q) := by
  rw [← μ_mapPairing_mulPairing, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.δ_μ,
    Functor.Monoidal.δ_μ, id_tensorHom_id, Category.id_comp]

/-- Maps over a functor that keep pairings multiply. -/
theorem tensor_mapPairing {f : x ⟶ G.obj a} {f' : x' ⟶ G.obj a'} {g : y ⟶ G.obj b}
    {g' : y' ⟶ G.obj b'} (hp : (f ⊗ₘ f') ≫ mapPairing G p₀ = p)
    (hq : (g ⊗ₘ g') ≫ mapPairing G q₀ = q) : ((f ⊗ₘ g) ≫ μ G a b ⊗ₘ (f' ⊗ₘ g') ≫ μ G a' b') ≫
      mapPairing G (mulPairing p₀ q₀) = mulPairing p q := by
  rw [← tensorHom_comp_tensorHom_assoc, μ_mapPairing_mulPairing, tensorHom_mulPairing hp hq]

/-- A first factor that splits keeps pairings. -/
theorem split_mulPairing {x₁ x₁' x₂ x₂' z z' : 𝒞} {p₁ : x₁ ⊗ x₁' ⟶ 𝟙_ 𝒞} {p₂ : x₂ ⊗ x₂' ⟶ 𝟙_ 𝒞}
    {r : z ⊗ z' ⟶ 𝟙_ 𝒞} {m : x ⟶ x₁ ⊗ x₂} {m' : x' ⟶ x₁' ⊗ x₂'} {s : x₁ ⊗ x₂ ⊗ y ⟶ z}
    {s' : x₁' ⊗ x₂' ⊗ y' ⟶ z'} (h : (m ⊗ₘ m') ≫ mulPairing p₁ p₂ = p)
    (h' : (s ⊗ₘ s') ≫ r = mulPairing p₁ (mulPairing p₂ q)) :
    (m ▷ y ≫ (α_ x₁ x₂ y).hom ≫ s ⊗ₘ m' ▷ y' ≫ (α_ x₁' x₂' y').hom ≫ s') ≫ r =
      mulPairing p q := by
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, h',
    associator_mulPairing, ← tensorHom_id, ← tensorHom_id]
  exact tensorHom_mulPairing h (by rw [id_tensorHom_id, Category.id_comp])

end Monoidal

variable {k : Type u} [Field k] [CharZero k] {Y Y' B : Prestack k} {n : ℕ} {g : Y ⟶ Y'}
  {p : Y ⟶ B} {p' : Y' ⟶ B} {A A' : sheafColours B} {C C' : Fin n → sheafColours B}

/-- Pullback along a composite keeps pairings. -/
theorem eqToHom_mapPairing (h : g ≫ p' = p) (e : A ⊗ A' ⟶ 𝟙_ _) :
    (eqToHom (colourPullback_obj_of_comp h A) ⊗ₘ eqToHom (colourPullback_obj_of_comp h A')) ≫
      mapPairing (colourPullback g) (mapPairing (colourPullback p') e) =
        mapPairing (colourPullback p) e := by
  have hτ : ∃ τ : colourPullback p ⟶ colourPullback p' ⋙ colourPullback g,
      NatTrans.IsMonoidal τ ∧ ∀ A, τ.app A = eqToHom (colourPullback_obj_of_comp h A) :=
    have := quasicategory_dgAlgebra k
    have hm := isCoCartesianFamily_moduleFamilyProj k
    ⟨(RankOne.pullbackColourMapOfEq hm h).hom,
      inferInstanceAs (NatTrans.IsMonoidal (RankOne.pullbackColourMapOfEq hm h).hom),
      fun A => (RankOne.exists_pullbackColourMapOfEq_app hm h A).choose_spec⟩
  obtain ⟨τ, _, hτ⟩ := hτ
  rw [← mapPairing_comp, ← hτ, ← hτ, app_mapPairing]

/-- **Pairings of products of values**, from pairings of the sheaves. -/
def valuesPairing (p : Y ⟶ B) (v : Fin n → (Y ⟶ B)) (e : A ⊗ A' ⟶ 𝟙_ _)
    (c : ∀ j, C j ⊗ C' j ⟶ 𝟙_ _) : productOfValues p v A C ⊗ productOfValues p v A' C' ⟶ 𝟙_ _ :=
  mulPairing (mapPairing (colourPullback p) e)
    (tuplePairing fun j => mapPairing (colourPullback (v j)) (c j))

/-- **Products of values of dual sheaves** are dual. -/
theorem exists_exactPairing_values (p : Y ⟶ B) (v : Fin n → (Y ⟶ B)) (A A' : sheafColours B)
    (C C' : Fin n → sheafColours B) [ExactPairing A' A] [∀ j, ExactPairing (C' j) (C j)] :
    ∃ _ : ExactPairing (productOfValues p v A' C') (productOfValues p v A C),
      ε_ (productOfValues p v A' C') (productOfValues p v A C) =
        valuesPairing p v (ε_ A' A) fun j => ε_ (C' j) (C j) := by
  let _ := Functor.Monoidal.mapExactPairing (colourPullback p) A' A
  let _ := fun j => Functor.Monoidal.mapExactPairing (colourPullback (v j)) (C' j) (C j)
  obtain ⟨_, h⟩ := exists_exactPairing_tuple (fun j => (colourPullback (v j)).obj (C j))
    fun j => (colourPullback (v j)).obj (C' j)
  obtain ⟨i, h'⟩ := exists_exactPairing_mul ((colourPullback p).obj A) ((colourPullback p).obj A')
    (tensorTuple fun j => (colourPullback (v j)).obj (C j))
    (tensorTuple fun j => (colourPullback (v j)).obj (C' j))
  exact ⟨i, h'.trans (congrArg (mulPairing _) h)⟩

/-- **The exchange** of neighbouring factors keeps pairings of values. -/
theorem exchangeProduct_valuesPairing (i : Fin n) {v : Fin (n + 1) → (Y ⟶ B)}
    {v' : Fin (n + 1) → (Y' ⟶ B)} (h : g ≫ p' = p) (h' : ∀ j, g ≫ v' j = v (exchangeIndex i j))
    (e : A ⊗ A' ⟶ 𝟙_ _) {C C' : Fin (n + 1) → sheafColours B} (c : ∀ j, C j ⊗ C' j ⟶ 𝟙_ _) :
    (exchangeProduct i h h' A C ⊗ₘ exchangeProduct i h h' A' C') ≫ mapPairing (colourPullback g)
      (valuesPairing p' v' e fun j => c (exchangeIndex i j)) = valuesPairing p v e c := by
  refine tensor_mapPairing _ (eqToHom_mapPairing h e) ?_
  rw [← tensorHom_comp_tensorHom_assoc, tupleMap_mapPairing _
    (q := fun j => mapPairing (colourPullback (v (exchangeIndex i j))) (c (exchangeIndex i j)))
      fun j => eqToHom_mapPairing (h' j) (c (exchangeIndex i j))]
  exact exchangeFactors_tuplePairing i fun j => mapPairing (colourPullback (v j)) (c j)

/-- **A first factor that splits** keeps pairings of values. -/
theorem moveProduct_valuesPairing {v : Fin n → (Y ⟶ B)} {v' : Fin (n + 1) → (Y' ⟶ B)}
    (h : g ≫ p' = p) (h₀ : g ≫ v' 0 = p) (h' : ∀ j : Fin n, g ≫ v' j.succ = v j)
    (e : A ⊗ A' ⟶ 𝟙_ _) {C C' : Fin (n + 1) → sheafColours B} (c : ∀ j, C j ⊗ C' j ⟶ 𝟙_ _) :
    (moveProduct h h₀ h' A C ⊗ₘ moveProduct h h₀ h' A' C') ≫
      mapPairing (colourPullback g) (valuesPairing p' v' e c) =
        valuesPairing p v (mulPairing e (c 0)) fun j => c j.succ :=
  split_mulPairing (δ_mulPairing (colourPullback p) e (c 0))
    (tensor_mapPairing _ (eqToHom_mapPairing h e) (tensor_mapPairing _
      (eqToHom_mapPairing h₀ (c 0)) (tupleMap_mapPairing _ fun j =>
        eqToHom_mapPairing (h' j) (c j.succ))))

/-- **A first factor of the tuple that splits** keeps pairings of values. -/
theorem joinProduct_valuesPairing {v : Fin (n + 1) → (Y ⟶ B)} {v' : Fin (n + 2) → (Y' ⟶ B)}
    (h : g ≫ p' = p) (h₀ : g ≫ v' 0 = v 0) (h' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j)
    (e : A ⊗ A' ⟶ 𝟙_ _) {C C' : Fin (n + 2) → sheafColours B} (c : ∀ j, C j ⊗ C' j ⟶ 𝟙_ _) :
    (joinProduct h h₀ h' A C ⊗ₘ joinProduct h h₀ h' A' C') ≫
      mapPairing (colourPullback g) (valuesPairing p' v' e c) =
        valuesPairing p v e (C := Fin.cons (C 0 ⊗ C 1) fun j => C j.succ.succ)
          (C' := Fin.cons (C' 0 ⊗ C' 1) fun j => C' j.succ.succ)
            (Fin.cases (mulPairing (c 0) (c 1)) fun j => c j.succ.succ) := by
  refine tensor_mapPairing _ (eqToHom_mapPairing h e) ?_
  refine split_mulPairing (δ_mulPairing (colourPullback (v 0)) (c 0) (c 1)) ?_
  exact tensor_mapPairing _ (eqToHom_mapPairing h₀ (c 0)) (tupleMap_mapPairing _
    (q := fun j => mapPairing (colourPullback (v j)) (c j.succ)) fun j =>
      eqToHom_mapPairing (h' j) (c j.succ))

end SatakeTheory.MainEquivalence

end
