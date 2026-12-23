import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedProducts
import Canon.Lemmas.MainEquivalence.Reducible.SplitSquares

/-!
# Restriction of values that split

The values of labels at points of a prestack restrict along a map of the labels, and this commutes
with the maps that split a value.  The squares are shown for arbitrary prestacks, so that Lean
compares no sheaves on products.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valueProducts`: products of values of labels.
* `SatakeTheory.MainEquivalence.restrictValues`: their restriction.
* `SatakeTheory.MainEquivalence.restrictValues_split`: the first value splits.
* `SatakeTheory.MainEquivalence.restrictValues_splitMoving`: the value of a moving label splits.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Restriction of products is natural. -/
theorem restrictProduct_naturality {k : Type u} [Field k] [CharZero k] {Y Y₀ B B₀ : Prestack k}
    {n : ℕ} {f : Y₀ ⟶ Y} {b : B₀ ⟶ B} {p : Y ⟶ B} {p₀ : Y₀ ⟶ B₀} {v : Fin n → (Y ⟶ B)}
    {v₀ : Fin n → (Y₀ ⟶ B₀)} (h : f ≫ p = p₀ ≫ b) (h' : ∀ j, f ≫ v j = v₀ j ≫ b)
    {A A' : sheafColours B} (a : A ⟶ A') {C C' : Fin n → sheafColours B} (c : ∀ j, C j ⟶ C' j) :
    ((colourPullback p₀).map ((colourPullback b).map a) ⊗ₘ tensorTupleMap fun j =>
      (colourPullback (v₀ j)).map ((colourPullback b).map (c j))) ≫ restrictProduct h h' A' C' =
        restrictProduct h h' A C ≫ (colourPullback f).map ((colourPullback p).map a ⊗ₘ
          tensorTupleMap fun j => (colourPullback (v j)).map (c j)) :=
  tensorHom_comp_μ _ (colourPullback_map_comp_eqToHom h.symm a)
    (tensorTupleMap_comp_tupleMap _ fun j => colourPullback_map_comp_eqToHom (h' j).symm (c j))

section Splitting

variable {k : Type u} [Field k] [CharZero k] {Y Y₀ B B₀ : Prestack k} {f : Y₀ ⟶ Y} {p : Y ⟶ B}
  {p₀ : Y₀ ⟶ B₀} {b : B₀ ⟶ B} {𝒱 𝒲 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒲]
  [MonoidalCategory 𝒲]

/-- Pullbacks of labels along the sides of a square agree, as monoidal functors. -/
theorem exists_monoidal_square (h : f ≫ p = p₀ ≫ b) (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] :
    ∃ τ : (V ⋙ colourPullback b) ⋙ colourPullback p₀ ⟶ (V ⋙ colourPullback p) ⋙ colourPullback f,
      NatTrans.IsMonoidal τ ∧
        ∀ U, τ.app U = eqToHom (colourPullback_obj_comm h.symm (V.obj U)) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square h.symm
  refine ⟨(Functor.associator _ _ _).hom ≫ Functor.whiskerLeft V e.hom ≫
    (Functor.associator _ _ _).inv, inferInstance, fun U => ?_⟩
  simp [he]

/-- Restriction commutes with the splitting of a value. -/
theorem restrict_δ (h : f ≫ p = p₀ ≫ b) (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (U U' : 𝒱) :
    eqToHom (colourPullback_obj_comm h.symm (V.obj (U ⊗ U'))) ≫
      (colourPullback f).map (δ (V ⋙ colourPullback p) U U') =
        δ ((V ⋙ colourPullback b) ⋙ colourPullback p₀) U U' ≫
          (eqToHom (colourPullback_obj_comm h.symm (V.obj U)) ⊗ₘ
            eqToHom (colourPullback_obj_comm h.symm (V.obj U'))) ≫ μ (colourPullback f) _ _ := by
  obtain ⟨τ, _, hτ⟩ := exists_monoidal_square h V
  have h := app_comp_map_δ τ U U'
  rwa [hτ, hτ, hτ] at h

/-- Restriction commutes with the splitting of the value of a moving label. -/
theorem restrict_δ' (h : f ≫ p = p₀ ≫ b) (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (E : 𝒲 ⥤ 𝒱)
    [E.Monoidal] (W W' : 𝒲) :
    eqToHom (colourPullback_obj_comm h.symm (V.obj (E.obj (W ⊗ W')))) ≫
      (colourPullback f).map (δ (E ⋙ V ⋙ colourPullback p) W W') =
        δ (E ⋙ (V ⋙ colourPullback b) ⋙ colourPullback p₀) W W' ≫
          (eqToHom (colourPullback_obj_comm h.symm (V.obj (E.obj W))) ⊗ₘ
            eqToHom (colourPullback_obj_comm h.symm (V.obj (E.obj W')))) ≫
              μ (colourPullback f) _ _ := by
  obtain ⟨τ, _, hτ⟩ := exists_monoidal_square h V
  have h := app_comp_map_δ (G := E ⋙ V ⋙ colourPullback p)
    (Functor.whiskerLeft E τ ≫ (Functor.associator _ _ _).inv) W W'
  simpa [hτ] using h

end Splitting

section Labels

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y₀ Y₀' B B₀ : Prestack k} {n : ℕ} {f : Y₀ ⟶ Y}
  {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} {f' : Y₀' ⟶ Y'} {b : B₀ ⟶ B} {p : Y ⟶ B} {p' : Y' ⟶ B} {p₀ : Y₀ ⟶ B₀}
  {p₀' : Y₀' ⟶ B₀} {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B)
  (E : 𝒲 ⥤ 𝒱)

/-- Products of the values of labels at points of a prestack. -/
abbrev valueProducts (p : Y ⟶ B) (v : Fin n → (Y ⟶ B)) : 𝒱 × (Fin n → 𝒲) ⥤ sheafColours Y :=
  (V ⋙ colourPullback p).prod
    (Functor.pi (fun j => E ⋙ V ⋙ colourPullback (v j)) ⋙ tensorTuples _ n) ⋙
      MonoidalCategory.tensor _

/-- The restriction of a product of values. -/
def restrictValues {v : Fin n → (Y ⟶ B)} {v₀ : Fin n → (Y₀ ⟶ B₀)} (h : f ≫ p = p₀ ≫ b)
    (h' : ∀ j, f ≫ v j = v₀ j ≫ b) (U : 𝒱) (W : Fin n → 𝒲) :
    (valueProducts (V ⋙ colourPullback b) E p₀ v₀).obj (U, W) ⟶
      (colourPullback f).obj ((valueProducts V E p v).obj (U, W)) :=
  restrictProduct h h' (V.obj U) fun j => V.obj (E.obj (W j))

variable [MonoidalCategory 𝒱] [V.Monoidal]

/-- **A value splits**, and its second part becomes the value of a moving label. -/
def splitValues {v : Fin n → (Y ⟶ B)} {v' : Fin (n + 1) → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h₀ : g ≫ v' 0 = p) (h' : ∀ j : Fin n, g ≫ v' j.succ = v j) (U : 𝒱) (W₀ : 𝒲) (W : Fin n → 𝒲) :
    (valueProducts V E p v).obj (U ⊗ E.obj W₀, W) ⟶
      (colourPullback g).obj ((valueProducts V E p' v').obj (U, Fin.cons W₀ W)) :=
  δ (V ⋙ colourPullback p) U (E.obj W₀) ▷ _ ≫ (α_ _ _ _).hom ≫
    (eqToHom (colourPullback_obj_of_comp h (V.obj U)) ⊗ₘ
      (eqToHom (colourPullback_obj_of_comp h₀ (V.obj (E.obj W₀))) ⊗ₘ
        tupleMap (colourPullback g) fun j =>
          eqToHom (colourPullback_obj_of_comp (h' j) (V.obj (E.obj (W j))))) ≫
            μ (colourPullback g) _ _) ≫ μ (colourPullback g) _ _

/-- **Restriction commutes with maps that split a value.** -/
theorem restrictValues_split (w : f ≫ g = g₀ ≫ f') {v : Fin n → (Y ⟶ B)}
    {v' : Fin (n + 1) → (Y' ⟶ B)} {v₀ : Fin n → (Y₀ ⟶ B₀)} {v₀' : Fin (n + 1) → (Y₀' ⟶ B₀)}
    (h₁ : f ≫ p = p₀ ≫ b) (h₁' : ∀ j, f ≫ v j = v₀ j ≫ b) (h₂ : g ≫ p' = p) (h₂₀ : g ≫ v' 0 = p)
    (h₂' : ∀ j : Fin n, g ≫ v' j.succ = v j) (h₃ : g₀ ≫ p₀' = p₀) (h₃₀ : g₀ ≫ v₀' 0 = p₀)
    (h₃' : ∀ j : Fin n, g₀ ≫ v₀' j.succ = v₀ j) (h₄ : f' ≫ p' = p₀' ≫ b)
    (h₄' : ∀ j, f' ≫ v' j = v₀' j ≫ b) (U : 𝒱) (W₀ : 𝒲) (W : Fin n → 𝒲) :
    restrictValues V E h₁ h₁' (U ⊗ E.obj W₀) W ≫
        (colourPullback f).map (splitValues V E h₂ h₂₀ h₂' U W₀ W) ≫
          eqToHom (colourPullback_obj_comm w
            ((valueProducts V E p' v').obj (U, Fin.cons W₀ W))) =
      splitValues (V ⋙ colourPullback b) E h₃ h₃₀ h₃' U W₀ W ≫
        (colourPullback g₀).map (restrictValues V E h₄ h₄' U (Fin.cons W₀ W)) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  let C (j : Fin (n + 1)) : sheafColours B := V.obj (E.obj ((Fin.cons W₀ W : Fin (n + 1) → 𝒲) j))
  exact split_tuple_square (F := colourPullback f) (G := colourPullback g) (F' := colourPullback f')
    (G₀ := colourPullback g₀) (colourPullback_obj_comm w) he
    (a₁' := (colourPullback p').obj (V.obj U))
    (x₁' := (colourPullback p₀').obj ((colourPullback b).obj (V.obj U)))
    (b := fun j => (colourPullback (v j)).obj (V.obj (E.obj (W j))))
    (b' := fun j => (colourPullback (v' j)).obj (C j))
    (b₀ := fun j => (colourPullback (v₀ j)).obj ((colourPullback b).obj (V.obj (E.obj (W j)))))
    (b₀' := fun j => (colourPullback (v₀' j)).obj ((colourPullback b).obj (C j)))
    (colourPullback_obj_comm h₁.symm _) (colourPullback_obj_comm h₁.symm _)
    (restrict_δ h₁ V U (E.obj W₀))
    (colourPullback_obj_of_comp h₂ _) (colourPullback_obj_of_comp h₂₀ _)
    (fun j => colourPullback_obj_of_comp (h₂' j) _)
    (fun j => colourPullback_obj_comm (h₁' j).symm _)
    (colourPullback_obj_of_comp h₃ _) (colourPullback_obj_of_comp h₃₀ _)
    (fun j => colourPullback_obj_of_comp (h₃' j) _)
    (colourPullback_obj_comm h₄.symm _) (fun j => colourPullback_obj_comm (h₄' j).symm _)

variable [MonoidalCategory 𝒲] [E.Monoidal]

/-- **The value of a moving label splits.** -/
def splitMovingValues {v : Fin (n + 1) → (Y ⟶ B)} {v' : Fin (n + 2) → (Y' ⟶ B)} (h : g ≫ p' = p)
    (h₀ : g ≫ v' 0 = v 0) (h' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j) (U : 𝒱) (W₀ : 𝒲)
    (W : Fin (n + 1) → 𝒲) :
    (valueProducts V E p v).obj (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ⟶
      (colourPullback g).obj ((valueProducts V E p' v').obj (U, Fin.cons W₀ W)) :=
  (eqToHom (colourPullback_obj_of_comp h (V.obj U)) ⊗ₘ
    δ (E ⋙ V ⋙ colourPullback (v 0)) W₀ (W 0) ▷ _ ≫ (α_ _ _ _).hom ≫
      (eqToHom (colourPullback_obj_of_comp h₀ (V.obj (E.obj W₀))) ⊗ₘ
        tupleMap (colourPullback g) fun j =>
          eqToHom (colourPullback_obj_of_comp (h' j) (V.obj (E.obj (W j))))) ≫
            μ (colourPullback g) _ _) ≫ μ (colourPullback g) _ _

/-- **Restriction commutes with maps that split the value of a moving label.** -/
theorem restrictValues_splitMoving (w : f ≫ g = g₀ ≫ f') {v : Fin (n + 1) → (Y ⟶ B)}
    {v' : Fin (n + 2) → (Y' ⟶ B)} {v₀ : Fin (n + 1) → (Y₀ ⟶ B₀)} {v₀' : Fin (n + 2) → (Y₀' ⟶ B₀)}
    (h₁ : f ≫ p = p₀ ≫ b) (h₁' : ∀ j, f ≫ v j = v₀ j ≫ b) (h₂ : g ≫ p' = p) (h₂₀ : g ≫ v' 0 = v 0)
    (h₂' : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j) (h₃ : g₀ ≫ p₀' = p₀) (h₃₀ : g₀ ≫ v₀' 0 = v₀ 0)
    (h₃' : ∀ j : Fin (n + 1), g₀ ≫ v₀' j.succ = v₀ j) (h₄ : f' ≫ p' = p₀' ≫ b)
    (h₄' : ∀ j, f' ≫ v' j = v₀' j ≫ b) (U : 𝒱) (W₀ : 𝒲) (W : Fin (n + 1) → 𝒲) :
    restrictValues V E h₁ h₁' U (Fin.cons (W₀ ⊗ W 0) fun j => W j.succ) ≫
        (colourPullback f).map (splitMovingValues V E h₂ h₂₀ h₂' U W₀ W) ≫
          eqToHom (colourPullback_obj_comm w
            ((valueProducts V E p' v').obj (U, Fin.cons W₀ W))) =
      splitMovingValues (V ⋙ colourPullback b) E h₃ h₃₀ h₃' U W₀ W ≫
        (colourPullback g₀).map (restrictValues V E h₄ h₄' U (Fin.cons W₀ W)) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w
  let C (j : Fin (n + 2)) : sheafColours B := V.obj (E.obj ((Fin.cons W₀ W : Fin (n + 2) → 𝒲) j))
  exact split_first_square (F := colourPullback f) (G := colourPullback g) (F' := colourPullback f')
    (G₀ := colourPullback g₀) (colourPullback_obj_comm w) he
    (a' := (colourPullback p').obj (V.obj U))
    (x' := (colourPullback p₀').obj ((colourPullback b).obj (V.obj U)))
    (b := fun j => (colourPullback (v j)).obj (V.obj (E.obj (W j))))
    (b' := fun j => (colourPullback (v' j)).obj (C j))
    (b₀ := fun j => (colourPullback (v₀ j)).obj ((colourPullback b).obj (V.obj (E.obj (W j)))))
    (b₀' := fun j => (colourPullback (v₀' j)).obj ((colourPullback b).obj (C j)))
    (colourPullback_obj_comm h₁.symm _) (colourPullback_obj_of_comp h₂ _)
    (colourPullback_obj_of_comp h₃ _) (colourPullback_obj_comm h₄.symm _)
    (colourPullback_obj_comm (h₁' 0).symm _) (fun j => colourPullback_obj_comm (h₁' j).symm _)
    (restrict_δ' (h₁' 0) V E W₀ (W 0))
    (colourPullback_obj_of_comp h₂₀ _) (fun j => colourPullback_obj_of_comp (h₂' j) _)
    (colourPullback_obj_of_comp h₃₀ _) (fun j => colourPullback_obj_of_comp (h₃' j) _)
    (fun j => colourPullback_obj_comm (h₄' j).symm _)

end Labels

end SatakeTheory.MainEquivalence

end
