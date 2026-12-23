import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeparatedRestrictions

/-!
# Values of exterior products separate

Labels of a product `B × B₂` are exterior products of labels of `B` and of `B₂`.  The values of a
word of such labels are the products of the values of its two parts.  This commutes with maps of
labels, with the exchange of neighbours, with labels that move and with labels that come together.

## Main result

* `SatakeTheory.MainEquivalence.exists_separatedValues`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x : point k ⟶ schemeDeRham X) {B B₂ : Prestack k}
  {𝒱 𝒱₂ 𝒲 𝒲₂ : Type*} [Category* 𝒱] [Category* 𝒱₂] [Category* 𝒲] [Category* 𝒲₂]
  (V : 𝒱 ⥤ sheafColours B) (E : 𝒲 ⥤ 𝒱) (V₂ : 𝒱₂ ⥤ sheafColours B₂) (E₂ : 𝒲₂ ⥤ 𝒱₂) {n : ℕ}

/-- **Values of exterior products** are products of values. -/
def separatedValues (U : 𝒱 × 𝒱₂) (W : Fin n → 𝒲 × 𝒲₂) :
    (wordValues x (exteriorValues V V₂) (E.prod E₂) n).obj (U, W) ⟶
      (restrictTuples X (prod.fst B B₂) n).obj ((wordValues x V E n).obj (U.1, fun j => (W j).1)) ⊗
        (restrictTuples X (prod.snd B B₂) n).obj
          ((wordValues x V₂ E₂ n).obj (U.2, fun j => (W j).2)) :=
  separateRestricted V E V₂ E₂ (prodMap_comp_fixedPoint (prod.fst B B₂) x n)
    (prodMap_comp_universalValue (prod.fst B B₂)) (prodMap_comp_fixedPoint (prod.snd B B₂) x n)
    (prodMap_comp_universalValue (prod.snd B B₂)) U W

instance (U : 𝒱 × 𝒱₂) (W : Fin n → 𝒲 × 𝒲₂) : IsIso (separatedValues x V E V₂ E₂ U W) := by
  have : IsIso (restrictedValues x (prod.fst B B₂) V E U.1 fun j => (W j).1) :=
    isIso_restrictProduct _ _ _ _
  have : IsIso (restrictedValues x (prod.snd B B₂) V₂ E₂ U.2 fun j => (W j).2) :=
    isIso_restrictProduct _ _ _ _
  exact inferInstanceAs (IsIso (separateValues (V ⋙ colourPullback (prod.fst B B₂))
      (V₂ ⋙ colourPullback (prod.snd B B₂)) E E₂ _ _ U W ≫
    (restrictedValues x (prod.fst B B₂) V E U.1 (fun j => (W j).1) ⊗ₘ
      restrictedValues x (prod.snd B B₂) V₂ E₂ U.2 fun j => (W j).2)))

/-- Values separate naturally in the labels. -/
theorem separatedValues_naturality {U U' : 𝒱 × 𝒱₂} (u : U ⟶ U') {W W' : Fin n → 𝒲 × 𝒲₂}
    (w : W ⟶ W') :
    (wordValues x (exteriorValues V V₂) (E.prod E₂) n).map (Prod.mkHom u w) ≫
        separatedValues x V E V₂ E₂ U' W' =
      separatedValues x V E V₂ E₂ U W ≫ ((restrictTuples X (prod.fst B B₂) n).map
          ((wordValues x V E n).map (Prod.mkHom u.1 fun j => (w j).1)) ⊗ₘ
        (restrictTuples X (prod.snd B B₂) n).map
          ((wordValues x V₂ E₂ n).map (Prod.mkHom u.2 fun j => (w j).2))) := by
  have h₁ := restrictedValues_naturality x (prod.fst B B₂) V E
    (L := (U.1, fun j => (W j).1)) (L' := (U'.1, fun j => (W' j).1)) (u.1, fun j => (w j).1)
  have h₂ := restrictedValues_naturality x (prod.snd B B₂) V₂ E₂
    (L := (U.2, fun j => (W j).2)) (L' := (U'.2, fun j => (W' j).2)) (u.2, fun j => (w j).2)
  have h := separateValues_naturality (V ⋙ colourPullback (prod.fst B B₂))
    (V₂ ⋙ colourPullback (prod.snd B B₂)) E E₂ (prod.fst _ _ ≫ evaluationAt x _)
    (universalValue X _) u w
  exact comp_comp_tensorHom h h₁ h₂

/-- Neighbouring labels may change places before values separate. -/
theorem exchangeValues_comp_separatedValues (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱 × 𝒱₂)
    (W : Fin (n + 1) → 𝒲 × 𝒲₂) :
    exchangeValues x (exteriorValues V V₂) (E.prod E₂) i hs U W ≫
        (colourPullback (prod.map (𝟙 _) s)).map
          (separatedValues x V E V₂ E₂ U (W ∘ exchangeIndex i)) =
      separatedValues x V E V₂ E₂ U W ≫ pairValues (localSystemsMap X (prod.fst B B₂))
        (localSystemsMap X (prod.snd B B₂)) s
          (exchangeValues x V E i hs U.1 fun j => (W j).1)
          (exchangeValues x V₂ E₂ i hs U.2 fun j => (W j).2) := by
  have h₁ := restrictedValues_exchange x (prod.fst B B₂) V E i hs U.1 fun j => (W j).1
  have h₂ := restrictedValues_exchange x (prod.snd B B₂) V₂ E₂ i hs U.2 fun j => (W j).2
  have h := exchangeProduct_comp_separateValues (V ⋙ colourPullback (prod.fst B B₂))
    (V₂ ⋙ colourPullback (prod.snd B B₂)) E E₂ i (fst_comp_evaluationAt x s _)
    (fun j => prodMap_universalValue (hs j)) U W
  exact comp_map_comp_tensorHom (colourPullback (prod.map (𝟙 _) s)) h h₁ h₂

section Splitting

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱₂] [V.Monoidal] [V₂.Monoidal]

variable {x} in
/-- Values separate if a label moves. -/
theorem moveValues_comp_separatedValues {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱 × 𝒱₂)
    (W₀ : 𝒲 × 𝒲₂) (W : Fin n → 𝒲 × 𝒲₂) :
    moveValues (exteriorValues V V₂) (E.prod E₂) h₀ hf U W₀ W ≫
        (colourPullback (prod.map (𝟙 _) f)).map
          (separatedValues x V E V₂ E₂ U (Fin.cons W₀ W) ≫
            ((restrictTuples X (prod.fst B B₂) (n + 1)).map ((wordValues x V E (n + 1)).map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))) ⊗ₘ
              (restrictTuples X (prod.snd B B₂) (n + 1)).map ((wordValues x V₂ E₂ (n + 1)).map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))))) =
      separatedValues x V E V₂ E₂ (U ⊗ (E.prod E₂).obj W₀) W ≫
        pairValues (localSystemsMap X (prod.fst B B₂)) (localSystemsMap X (prod.snd B B₂)) f
          (moveValues V E h₀ hf U.1 W₀.1 fun j => (W j).1)
          (moveValues V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2) := by
  have h₁ := restrictedValues_move (prod.fst B B₂) V E h₀ hf U.1 W₀.1 fun j => (W j).1
  have h₂ := restrictedValues_move (prod.snd B B₂) V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2
  have h := splitValues_comp_separateValues (V ⋙ colourPullback (prod.fst B B₂))
    (V₂ ⋙ colourPullback (prod.snd B B₂)) E E₂ (fst_comp_evaluationAt x f _)
    (prodMap_universalValue_of_point h₀) (fun j => prodMap_universalValue (hf j)) U W₀ W
  exact comp_map_eq_of_eq (comp_map_comp_tensorHom (colourPullback (prod.map (𝟙 _) f)) h h₁ h₂) rfl
    (separateRestricted_comp_map V E V₂ E₂ _ _ _ _ _ _ _ _) rfl rfl

variable [MonoidalCategory 𝒲] [MonoidalCategory 𝒲₂] [E.Monoidal] [E₂.Monoidal]

/-- Values separate if labels come together. -/
theorem joinValues_comp_separatedValues {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱 × 𝒱₂)
    (W₀ : 𝒲 × 𝒲₂) (W : Fin (n + 1) → 𝒲 × 𝒲₂) :
    joinValues x (exteriorValues V V₂) (E.prod E₂) h₀ hf U W₀ W ≫
        (colourPullback (prod.map (𝟙 _) f)).map
          (separatedValues x V E V₂ E₂ U (Fin.cons W₀ W) ≫
            ((restrictTuples X (prod.fst B B₂) (n + 2)).map ((wordValues x V E (n + 2)).map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))) ⊗ₘ
              (restrictTuples X (prod.snd B B₂) (n + 2)).map ((wordValues x V₂ E₂ (n + 2)).map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))))) =
      (separatedValues x V E V₂ E₂ U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
          ((restrictTuples X (prod.fst B B₂) (n + 1)).map ((wordValues x V E (n + 1)).map
              (Prod.mkHom (𝟙 U.1) (toCons (𝟙 (W₀.1 ⊗ (W 0).1)) fun j => 𝟙 (W j.succ).1))) ⊗ₘ
            (restrictTuples X (prod.snd B B₂) (n + 1)).map ((wordValues x V₂ E₂ (n + 1)).map
              (Prod.mkHom (𝟙 U.2) (toCons (𝟙 (W₀.2 ⊗ (W 0).2)) fun j => 𝟙 (W j.succ).2))))) ≫
        pairValues (localSystemsMap X (prod.fst B B₂)) (localSystemsMap X (prod.snd B B₂)) f
          (joinValues x V E h₀ hf U.1 W₀.1 fun j => (W j).1)
          (joinValues x V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2) :=
  splitMovingValues_comp_separateRestricted V E V₂ E₂
    (prodMap_square (localSystemsMap X (prod.fst B B₂)) f).symm
    (prodMap_square (localSystemsMap X (prod.snd B B₂)) f).symm
    (prodMap_comp_fixedPoint (prod.fst B B₂) x _) (prodMap_comp_universalValue (prod.fst B B₂))
    (prodMap_comp_fixedPoint (prod.snd B B₂) x _) (prodMap_comp_universalValue (prod.snd B B₂))
    (prodMap_comp_fixedPoint (prod.fst B B₂) x _) (prodMap_comp_universalValue (prod.fst B B₂))
    (prodMap_comp_fixedPoint (prod.snd B B₂) x _) (prodMap_comp_universalValue (prod.snd B B₂))
    (fst_comp_evaluationAt x f _) (prodMap_universalValue h₀)
    (fun j => prodMap_universalValue (hf j)) (fst_comp_evaluationAt x f _)
    (prodMap_universalValue h₀) (fun j => prodMap_universalValue (hf j))
    (fst_comp_evaluationAt x f _) (prodMap_universalValue h₀)
    (fun j => prodMap_universalValue (hf j)) U W₀ W

/-- **Values of exterior products separate.** -/
theorem exists_separatedValues :
    ∃ σ : ∀ {n : ℕ} (U : 𝒱 × 𝒱₂) (W : Fin n → 𝒲 × 𝒲₂),
        (wordValues x (exteriorValues V V₂) (E.prod E₂) n).obj (U, W) ≅
          (restrictTuples X (prod.fst B B₂) n).obj
              ((wordValues x V E n).obj (U.1, fun j => (W j).1)) ⊗
            (restrictTuples X (prod.snd B B₂) n).obj
              ((wordValues x V₂ E₂ n).obj (U.2, fun j => (W j).2)),
      (∀ {n : ℕ} {U U' : 𝒱 × 𝒱₂} (u : U ⟶ U') {W W' : Fin n → 𝒲 × 𝒲₂} (w : W ⟶ W'),
        (wordValues x (exteriorValues V V₂) (E.prod E₂) n).map (Prod.mkHom u w) ≫ (σ U' W').hom =
          (σ U W).hom ≫ ((restrictTuples X (prod.fst B B₂) n).map
              ((wordValues x V E n).map (Prod.mkHom u.1 fun j => (w j).1)) ⊗ₘ
            (restrictTuples X (prod.snd B B₂) n).map
              ((wordValues x V₂ E₂ n).map (Prod.mkHom u.2 fun j => (w j).2)))) ∧
      (∀ {n : ℕ} (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
        (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱 × 𝒱₂)
        (W : Fin (n + 1) → 𝒲 × 𝒲₂),
        exchangeValues x (exteriorValues V V₂) (E.prod E₂) i hs U W ≫
            (colourPullback (prod.map (𝟙 _) s)).map (σ U (W ∘ exchangeIndex i)).hom =
          (σ U W).hom ≫ pairValues (localSystemsMap X (prod.fst B B₂))
            (localSystemsMap X (prod.snd B B₂)) s
              (exchangeValues x V E i hs U.1 fun j => (W j).1)
              (exchangeValues x V₂ E₂ i hs U.2 fun j => (W j).2)) ∧
      (∀ {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
        (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
        (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱 × 𝒱₂)
        (W₀ : 𝒲 × 𝒲₂) (W : Fin n → 𝒲 × 𝒲₂),
        moveValues (exteriorValues V V₂) (E.prod E₂) h₀ hf U W₀ W ≫
            (colourPullback (prod.map (𝟙 _) f)).map ((σ U (Fin.cons W₀ W)).hom ≫
              ((restrictTuples X (prod.fst B B₂) (n + 1)).map ((wordValues x V E (n + 1)).map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))) ⊗ₘ
              (restrictTuples X (prod.snd B B₂) (n + 1)).map ((wordValues x V₂ E₂ (n + 1)).map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))))) =
          (σ (U ⊗ (E.prod E₂).obj W₀) W).hom ≫ pairValues (localSystemsMap X (prod.fst B B₂))
            (localSystemsMap X (prod.snd B B₂)) f
              (moveValues V E h₀ hf U.1 W₀.1 fun j => (W j).1)
              (moveValues V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2)) ∧
      ∀ {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
        (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
        (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱 × 𝒱₂)
        (W₀ : 𝒲 × 𝒲₂) (W : Fin (n + 1) → 𝒲 × 𝒲₂),
        joinValues x (exteriorValues V V₂) (E.prod E₂) h₀ hf U W₀ W ≫
            (colourPullback (prod.map (𝟙 _) f)).map ((σ U (Fin.cons W₀ W)).hom ≫
              ((restrictTuples X (prod.fst B B₂) (n + 2)).map ((wordValues x V E (n + 2)).map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 W₀.1) fun j => 𝟙 (W j).1))) ⊗ₘ
              (restrictTuples X (prod.snd B B₂) (n + 2)).map ((wordValues x V₂ E₂ (n + 2)).map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 W₀.2) fun j => 𝟙 (W j).2))))) =
          ((σ U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ)).hom ≫
              ((restrictTuples X (prod.fst B B₂) (n + 1)).map ((wordValues x V E (n + 1)).map
                (Prod.mkHom (𝟙 U.1) (toCons (𝟙 (W₀.1 ⊗ (W 0).1)) fun j => 𝟙 (W j.succ).1))) ⊗ₘ
              (restrictTuples X (prod.snd B B₂) (n + 1)).map ((wordValues x V₂ E₂ (n + 1)).map
                (Prod.mkHom (𝟙 U.2) (toCons (𝟙 (W₀.2 ⊗ (W 0).2)) fun j => 𝟙 (W j.succ).2))))) ≫
            pairValues (localSystemsMap X (prod.fst B B₂)) (localSystemsMap X (prod.snd B B₂)) f
              (joinValues x V E h₀ hf U.1 W₀.1 fun j => (W j).1)
              (joinValues x V₂ E₂ h₀ hf U.2 W₀.2 fun j => (W j).2) :=
  ⟨fun U W => asIso (separatedValues x V E V₂ E₂ U W), separatedValues_naturality x V E V₂ E₂,
    exchangeValues_comp_separatedValues x V E V₂ E₂, moveValues_comp_separatedValues V E V₂ E₂,
    joinValues_comp_separatedValues x V E V₂ E₂⟩

end Splitting

end SatakeTheory.MainEquivalence

end
