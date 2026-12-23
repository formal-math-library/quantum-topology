import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeparatedValues
import Canon.Lemmas.MainEquivalence.Reducible.SplitPairs

/-!
# Values in products of labels separate when one of them splits

A product of values in labels `A ⊗ A₂` is the product of the values of the `A` times that of the
values of the `A₂`.  This commutes with the maps that split a value into two: that of the label at
the fixed point, of which a part begins to move, or that of a moving label.

## Main results

* `SatakeTheory.MainEquivalence.separateValues_cons`: values of a tuple with a new first label.
* `SatakeTheory.MainEquivalence.splitValues_comp_separateValues`: the value at the fixed point splits.
* `SatakeTheory.MainEquivalence.splitMovingValues_comp_separateValues`: the value of a moving label
  splits.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Y' Q : Prestack k} {n : ℕ} {𝒱 𝒱₂ 𝒲 𝒲₂ : Type*}
  [Category* 𝒱] [Category* 𝒱₂] [Category* 𝒲] [Category* 𝒲₂] (A : 𝒱 ⥤ sheafColours Q)
  (A₂ : 𝒱₂ ⥤ sheafColours Q) (E : 𝒲 ⥤ 𝒱) (E₂ : 𝒲₂ ⥤ 𝒱₂)

/-- Values of a tuple with a new first label separate one after the other. -/
theorem separateValues_cons (p : Y ⟶ Q) (v : Fin (n + 1) → (Y ⟶ Q)) (U : 𝒱 × 𝒱₂) (W₀ : 𝒲 × 𝒲₂)
    (W : Fin n → 𝒲 × 𝒲₂) :
    separateValues A A₂ E E₂ p v U (Fin.cons W₀ W) ≫
        ((valueProducts A E p v).map (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1)) ⊗ₘ
          (valueProducts A₂ E₂ p v).map
            (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))) =
      (δ (colourPullback p) (A.obj U.1) (A₂.obj U.2) ⊗ₘ
        (δ (colourPullback (v 0)) (A.obj (E.obj W₀.1)) (A₂.obj (E₂.obj W₀.2)) ⊗ₘ
          (tensorTupleMap fun j : Fin n => δ (colourPullback (v j.succ)) (A.obj (E.obj (W j).1))
            (A₂.obj (E₂.obj (W j).2))) ≫ separateFactors _ _) ≫ tensorμ _ _ _ _) ≫
              tensorμ _ _ _ _ := by
  let C (j : Fin (n + 1)) := (colourPullback (v j)).obj
    (A.obj (E.obj ((Fin.cons W₀.1 fun j => (W j).1 : Fin (n + 1) → 𝒲) j)))
  let C₂ (j : Fin (n + 1)) := (colourPullback (v j)).obj
    (A₂.obj (E₂.obj ((Fin.cons W₀.2 fun j => (W j).2 : Fin (n + 1) → 𝒲₂) j)))
  let W' : Fin (n + 1) → 𝒲 × 𝒲₂ := Fin.cons W₀ W
  let w : (fun j => (W' j).1) ⟶ (Fin.cons W₀.1 fun j => (W j).1 : Fin (n + 1) → 𝒲) :=
    toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1
  let w₂ : (fun j => (W' j).2) ⟶ (Fin.cons W₀.2 fun j => (W j).2 : Fin (n + 1) → 𝒲₂) :=
    toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2
  refine (separatePairs_comp (w := C) (w' := C₂) (δ (colourPullback p) (A.obj U.1) (A₂.obj U.2))
    ((colourPullback p).map (A.map (𝟙 U.1))) ((colourPullback p).map (A₂.map (𝟙 U.2)))
    (fun j => δ (colourPullback (v j)) (A.obj (E.obj (W' j).1)) (A₂.obj (E₂.obj (W' j).2)))
    (fun j => (colourPullback (v j)).map (A.map (E.map (w j))))
    fun j => (colourPullback (v j)).map (A₂.map (E₂.map (w₂ j)))).trans ?_
  have h {P : sheafColours Q ⥤ sheafColours Y} [P.Monoidal] (U : 𝒱) (U₂ : 𝒱₂) :
      δ P (A.obj U) (A₂.obj U₂) ≫ (P.map (A.map (𝟙 U)) ⊗ₘ P.map (A₂.map (𝟙 U₂))) =
        δ P (A.obj U) (A₂.obj U₂) := by
    simp
  have h' {P : sheafColours Q ⥤ sheafColours Y} [P.Monoidal] (W : 𝒲) (W₂ : 𝒲₂) :
      δ P (A.obj (E.obj W)) (A₂.obj (E₂.obj W₂)) ≫
          (P.map (A.map (E.map (𝟙 W))) ⊗ₘ P.map (A₂.map (E₂.map (𝟙 W₂)))) =
        δ P (A.obj (E.obj W)) (A₂.obj (E₂.obj W₂)) := by
    simp
  refine congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (h _ _) (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·)
    (h' _ _) (congrArg (· ≫ _) (congrArg tensorTupleMap (funext fun j => h' _ _))))))


variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱₂] [A.Monoidal] [A₂.Monoidal] {g : Y ⟶ Y'}
  {p : Y ⟶ Q} {p' : Y' ⟶ Q}

/-- **Values separate if the first one splits.** -/
theorem splitValues_comp_separateValues {v : Fin n → (Y ⟶ Q)} {v' : Fin (n + 1) → (Y' ⟶ Q)}
    (h : g ≫ p' = p) (h₀ : g ≫ v' 0 = p) (h' : ∀ j : Fin n, g ≫ v' j.succ = v j) (U : 𝒱 × 𝒱₂)
    (W₀ : 𝒲 × 𝒲₂) (W : Fin n → 𝒲 × 𝒲₂) :
    splitValues (A.prod A₂ ⋙ MonoidalCategory.tensor _) (E.prod E₂) h h₀ h' U W₀ W ≫
        (colourPullback g).map (separateValues A A₂ E E₂ p' v' U (Fin.cons W₀ W) ≫
          ((valueProducts A E p' v').map
              (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1)) ⊗ₘ
            (valueProducts A₂ E₂ p' v').map
              (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2)))) =
      separateValues A A₂ E E₂ p v (U ⊗ (E.prod E₂).obj W₀) W ≫
        (splitValues A E h h₀ h' U.1 W₀.1 (fun j => (W j).1) ⊗ₘ
          splitValues A₂ E₂ h h₀ h' U.2 W₀.2 fun j => (W j).2) ≫ μ (colourPullback g) _ _ := by
  have key := splitPairs_square (colourPullback g)
    (prod_δ_comp_δ A A₂ (colourPullback p) U ((E.prod E₂).obj W₀))
    (eqToHom_comp_map_δ h (A.obj U.1) (A₂.obj U.2))
    (separate_square (colourPullback g)
      (eqToHom_comp_map_δ h₀ (A.obj (E.obj W₀.1)) (A₂.obj (E₂.obj W₀.2)))
      (separateTuple_square (colourPullback g) fun j =>
        eqToHom_comp_map_δ (h' j) (A.obj (E.obj (W j).1)) (A₂.obj (E₂.obj (W j).2))))
  exact comp_map_eq_of_eq key rfl (separateValues_cons A A₂ E E₂ p' v' U W₀ W) rfl rfl

variable [MonoidalCategory 𝒲] [MonoidalCategory 𝒲₂] [E.Monoidal] [E₂.Monoidal]

/-- **Values separate if the value of a moving label splits.** -/
theorem splitMovingValues_comp_separateValues {v : Fin (n + 1) → (Y ⟶ Q)}
    {v' : Fin (n + 2) → (Y' ⟶ Q)} (h : g ≫ p' = p) (h₀ : g ≫ v' 0 = v 0)
    (h' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j) (U : 𝒱 × 𝒱₂) (W₀ : 𝒲 × 𝒲₂)
    (W : Fin (n + 1) → 𝒲 × 𝒲₂) :
    splitMovingValues (A.prod A₂ ⋙ MonoidalCategory.tensor _) (E.prod E₂) h h₀ h' U W₀ W ≫
        (colourPullback g).map (separateValues A A₂ E E₂ p' v' U (Fin.cons W₀ W) ≫
          ((valueProducts A E p' v').map
              (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1)) ⊗ₘ
            (valueProducts A₂ E₂ p' v').map
              (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2)))) =
      (separateValues A A₂ E E₂ p v U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
          ((valueProducts A E p v).map (Prod.mkHom (𝟙 U.1) (toCons (𝟙 (W₀.1 ⊗ (W 0).1)) fun j =>
              𝟙 (W j.succ).1)) ⊗ₘ
            (valueProducts A₂ E₂ p v).map (Prod.mkHom (𝟙 U.2) (toCons (𝟙 (W₀.2 ⊗ (W 0).2)) fun j =>
              𝟙 (W j.succ).2)))) ≫
        (splitMovingValues A E h h₀ h' U.1 W₀.1 (fun j => (W j).1) ⊗ₘ
          splitMovingValues A₂ E₂ h h₀ h' U.2 W₀.2 fun j => (W j).2) ≫
            μ (colourPullback g) _ _ := by
  have h₁ := separateTuple_square (colourPullback g) fun j =>
    eqToHom_comp_map_δ (h' j) (A.obj (E.obj (W j).1)) (A₂.obj (E₂.obj (W j).2))
  rw [separateTuple_succ fun j => δ (colourPullback (v j)) (A.obj (E.obj (W j).1))
    (A₂.obj (E₂.obj (W j).2))] at h₁
  have key := separate_square (colourPullback g)
    (eqToHom_comp_map_δ h (A.obj U.1) (A₂.obj U.2)) (splitPairs_square (colourPullback g)
      (prod_δ_comp_δ' A A₂ E E₂ (colourPullback (v 0)) W₀ (W 0))
      (eqToHom_comp_map_δ h₀ (A.obj (E.obj W₀.1)) (A₂.obj (E₂.obj W₀.2))) h₁)
  exact comp_map_eq_of_eq key rfl (separateValues_cons A A₂ E E₂ p' v' U W₀ W)
    (separateValues_cons A A₂ E E₂ p v U (W₀ ⊗ W 0) fun j => W j.succ) rfl

end SatakeTheory.MainEquivalence

end
