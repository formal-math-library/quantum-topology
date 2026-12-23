import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.WordSquares
import Canon.MainEquivalence.LeviLevel

/-!
# Restriction of values

Values of labels at a point of a curve and at a tuple of its points restrict, along a map of the
labels, to the values of the restricted labels.  The squares are shown for arbitrary prestacks, so
that Lean compares no sheaves on products.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictProduct`: the restriction of a product of pullbacks.
* `SatakeTheory.MainEquivalence.restrictedValues`: the restriction of values of labels.
* `SatakeTheory.MainEquivalence.restrictedValues_exchange`: it commutes with exchanges of points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section Products

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y₀ Y₀' B B₀ : Prestack k} {n : ℕ}

/-- The product of the pullbacks of a sheaf and of a tuple of sheaves. -/
abbrev productOfValues (p : Y ⟶ B) (v : Fin n → (Y ⟶ B)) (A : sheafColours B)
    (C : Fin n → sheafColours B) : sheafColours Y :=
  (colourPullback p).obj A ⊗ tensorTuple fun j => (colourPullback (v j)).obj (C j)

variable {f : Y₀ ⟶ Y} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} {f' : Y₀' ⟶ Y'} {b : B₀ ⟶ B} {p : Y ⟶ B}
  {p' : Y' ⟶ B} {p₀ : Y₀ ⟶ B₀} {p₀' : Y₀' ⟶ B₀}

/-- The restriction of a product of pullbacks. -/
def restrictProduct {v : Fin n → (Y ⟶ B)} {v₀ : Fin n → (Y₀ ⟶ B₀)} (h : f ≫ p = p₀ ≫ b)
    (h' : ∀ j, f ≫ v j = v₀ j ≫ b) (A : sheafColours B) (C : Fin n → sheafColours B) :
    productOfValues p₀ v₀ ((colourPullback b).obj A) (fun j => (colourPullback b).obj (C j)) ⟶
      (colourPullback f).obj (productOfValues p v A C) :=
  (eqToHom (colourPullback_obj_comm h.symm A) ⊗ₘ tupleMap (colourPullback f) fun j =>
    eqToHom (colourPullback_obj_comm (h' j).symm (C j))) ≫ μ (colourPullback f) _ _

/-- The exchange of two neighbouring factors of a product of pullbacks. -/
def exchangeProduct (i : Fin n) {v : Fin (n + 1) → (Y ⟶ B)} {v' : Fin (n + 1) → (Y' ⟶ B)}
    (h : g ≫ p' = p) (h' : ∀ j, g ≫ v' j = v (exchangeIndex i j)) (A : sheafColours B)
    (C : Fin (n + 1) → sheafColours B) : productOfValues p v A C ⟶
      (colourPullback g).obj (productOfValues p' v' A fun j => C (exchangeIndex i j)) :=
  (eqToHom (colourPullback_obj_of_comp h A) ⊗ₘ exchangeFactors i _ ≫ tupleMap (colourPullback g)
    fun j => eqToHom (colourPullback_obj_of_comp (h' j) _)) ≫ μ (colourPullback g) _ _

/-- Restriction commutes with the exchange of neighbouring factors. -/
theorem restrictProduct_exchange (w : f ≫ g = g₀ ≫ f') (i : Fin n) {v : Fin (n + 1) → (Y ⟶ B)}
    {v' : Fin (n + 1) → (Y' ⟶ B)} {v₀ : Fin (n + 1) → (Y₀ ⟶ B₀)} {v₀' : Fin (n + 1) → (Y₀' ⟶ B₀)}
    (h₁ : f ≫ p = p₀ ≫ b) (h₁' : ∀ j, f ≫ v j = v₀ j ≫ b) (h₂ : g ≫ p' = p)
    (h₂' : ∀ j, g ≫ v' j = v (exchangeIndex i j)) (h₃ : g₀ ≫ p₀' = p₀)
    (h₃' : ∀ j, g₀ ≫ v₀' j = v₀ (exchangeIndex i j)) (h₄ : f' ≫ p' = p₀' ≫ b)
    (h₄' : ∀ j, f' ≫ v' j = v₀' j ≫ b) (A : sheafColours B) (C : Fin (n + 1) → sheafColours B) :
    restrictProduct h₁ h₁' A C ≫ (colourPullback f).map (exchangeProduct i h₂ h₂' A C) ≫
      eqToHom (colourPullback_obj_comm w (productOfValues p' v' A fun j => C (exchangeIndex i j))) =
        exchangeProduct i h₃ h₃' ((colourPullback b).obj A)
          (fun j => (colourPullback b).obj (C j)) ≫
            (colourPullback g₀).map (restrictProduct h₄ h₄' A fun j => C (exchangeIndex i j)) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  refine tensor_square (colourPullback_obj_comm w) he ?_ ?_
  · simp only [eqToHom_map, eqToHom_trans]
  · exact exchange_square (colourPullback_obj_comm w) he i _ _ _ _

end Products

section Maps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B B₀ : Prestack k}
  (b : B₀ ⟶ B)

theorem prodMap_comp_universalValue {n : ℕ} (j : Fin n) :
    prod.map (localSystemsMap X b) (𝟙 (pointTuples X n)) ≫ universalValue X B j =
      universalValue X B₀ j ≫ b := by
  rw [← Category.assoc, prod.map_map, Category.comp_id, Category.id_comp, Category.assoc,
    ← Tori.prodMap_localSystemsMap_universal, ← Category.assoc, prod.map_map, Category.id_comp,
    Category.comp_id]

theorem prodMap_comp_fixedPoint (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    prod.map (localSystemsMap X b) (𝟙 (pointTuples X n)) ≫ prod.fst _ _ ≫ evaluationAt x B =
      (prod.fst _ _ ≫ evaluationAt x B₀) ≫ b := by
  rw [← Category.assoc, prod.map_fst, Category.assoc, Category.assoc,
    _root_.MainEquivalence.localSystemsMap_comp_evaluationAt]

end Maps

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B B₀ : Prestack k} (x : point k ⟶ schemeDeRham X) (b : B₀ ⟶ B) {𝒱 𝒲 : Type*} [Category* 𝒱]
  [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱)

variable (X) in
/-- The restriction of sheaves on the products with the tuples of points. -/
abbrev restrictTuples (n : ℕ) : sheafColours (prod (localSystems X B) (pointTuples X n)) ⥤
    sheafColours (prod (localSystems X B₀) (pointTuples X n)) :=
  colourPullback (prod.map (localSystemsMap X b) (𝟙 _))

/-- **Values of labels restrict** to values of the restricted labels. -/
def restrictedValues {n : ℕ} (U : 𝒱) (W : Fin n → 𝒲) :
    (wordValues x (V ⋙ colourPullback b) E n).obj (U, W) ⟶
      (restrictTuples X b n).obj ((wordValues x V E n).obj (U, W)) :=
  restrictProduct (prodMap_comp_fixedPoint b x n) (prodMap_comp_universalValue b) (V.obj U)
    fun j => V.obj (E.obj (W j))

/-- Restriction of values commutes with exchanges of points. -/
theorem restrictedValues_exchange {n : ℕ} (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒲) : restrictedValues x b V E U W ≫
      (restrictTuples X b (n + 1)).map (exchangeValues x V E i hs U W) ≫
        eqToHom (colourPullback_obj_comm (prodMap_square (localSystemsMap X b) s).symm
          ((wordValues x V E (n + 1)).obj (U, W ∘ exchangeIndex i))) =
      exchangeValues x (V ⋙ colourPullback b) E i hs U W ≫
        (colourPullback (prod.map (𝟙 (localSystems X B₀)) s)).map
          (restrictedValues x b V E U (W ∘ exchangeIndex i)) := by
  have h (B : Prestack k) : prod.map (𝟙 (localSystems X B)) s ≫ prod.fst _ _ ≫ evaluationAt x B =
      prod.fst _ _ ≫ evaluationAt x B := by
    rw [← Category.assoc, prod.map_fst, Category.comp_id]
  exact restrictProduct_exchange (prodMap_square (localSystemsMap X b) s).symm i
    (prodMap_comp_fixedPoint b x (n + 1)) (prodMap_comp_universalValue b) (h B)
    (fun j => prodMap_universalValue (hs j)) (h B₀) (fun j => prodMap_universalValue (hs j))
    (prodMap_comp_fixedPoint b x (n + 1)) (prodMap_comp_universalValue b) (V.obj U)
    fun j => V.obj (E.obj (W j))

end SatakeTheory.MainEquivalence

end
