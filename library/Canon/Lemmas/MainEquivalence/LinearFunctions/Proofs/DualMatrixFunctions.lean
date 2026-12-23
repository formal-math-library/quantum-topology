import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MatrixFunctions

/-!
# Matrix functions of the dual

The matrix functions of a sheaf with a dual are those of the dual, with the two sides of the square
exchanged: a covector of the sheaf is a vector of the dual, and a vector is a covector.

## Main result

* `MainEquivalence.exists_matrixFunction_eq`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace MainEquivalence

section Pairing

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The value of a covector on a vector, by the pairing with the dual. -/
private theorem coevaluation_evaluation_eq {a a' : C} [ExactPairing a a'] (u : 𝟙_ C ⟶ a)
    (w : a ⟶ 𝟙_ C) :
    η_ a a' ≫ w ▷ a' ≫ (λ_ a').hom ≫ (ρ_ a').inv ≫ a' ◁ u ≫ ε_ a a' = u ≫ w := by
  calc
    _ = η_ a a' ⊗≫ (w ▷ (a' ⊗ 𝟙_ C) ≫ 𝟙_ C ◁ (a' ◁ u ≫ ε_ a a')) ⊗≫ 𝟙 _ := by monoidal
    _ = η_ a a' ⊗≫ (a ◁ (a' ◁ u ≫ ε_ a a') ≫ w ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ a a' ▷ 𝟙_ C ≫ (a ⊗ a') ◁ u) ⊗≫ a ◁ ε_ a a' ⊗≫ w := by monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ u ⊗≫ (η_ a a' ▷ a ⊗≫ a ◁ ε_ a a') ⊗≫ w := by
      rw [← whisker_exchange]; monoidal
    _ = u ≫ w := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

private theorem tensor_comp_leftUnitor {x x' y y' : C} (f : x ≅ x') (g : y ⟶ y') (w : x ⟶ 𝟙_ C) :
    (f.hom ⊗ₘ g) ≫ (f.inv ≫ w) ▷ y' ≫ (λ_ _).hom = w ▷ y ≫ (λ_ _).hom ≫ g := by
  simp [MonoidalCategory.tensorHom_def, MonoidalCategory.whisker_exchange_assoc]

variable {A B D : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]
  [Category* D] [MonoidalCategory D] {V : C ⥤ A} {R : A ⥤ D} {Q : C ⥤ B} {S : B ⥤ D}
  [V.Monoidal] [R.Monoidal] [Q.Monoidal] [S.Monoidal]

/-- Vectors and covectors of the images of an object and of its dual, along a square. -/
private theorem exists_vector_comp_covector_eq (e : V ⋙ R ≅ Q ⋙ S) [NatTrans.IsMonoidal e.hom]
    {a a' : C} [ExactPairing a a'] (u : 𝟙_ B ⟶ Q.obj a) (w : V.obj a ⟶ 𝟙_ A) :
    ∃ (u' : 𝟙_ A ⟶ V.obj a') (w' : Q.obj a' ⟶ 𝟙_ B),
      ε R ≫ R.map u' ≫ e.hom.app a' ≫ S.map w' ≫ η S =
        ε S ≫ S.map u ≫ e.inv.app a ≫ R.map w ≫ η R := by
  let := Functor.Monoidal.mapExactPairing Q a a'
  let := Functor.Monoidal.mapExactPairing S (Q.obj a) (Q.obj a')
  have h₁ : (ε R ≫ R.map (ε V) ≫ R.map (V.map (η_ a a')) ≫ R.map (δ V a a') ≫ δ R _ _) ≫
      (e.hom.app a ⊗ₘ e.hom.app a') = η_ (S.obj (Q.obj a)) (S.obj (Q.obj a')) := by
    change _ = ε S ≫ S.map (ε Q ≫ Q.map (η_ a a') ≫ δ Q a a') ≫ δ S _ _
    have h := congrArg (· ≫ (Q ⋙ S).map (η_ a a') ≫ δ (Q ⋙ S) a a')
      (NatTrans.IsMonoidal.unit (τ := e.hom))
    rw [Category.assoc, ← e.hom.naturality_assoc,
      NatTrans.IsMonoidal.app_tensor_comp_δ e.hom a a'] at h
    simpa using h
  have h₂ := coevaluation_evaluation_eq (a' := S.obj (Q.obj a')) (ε S ≫ S.map u)
    (e.inv.app a ≫ R.map w ≫ η R)
  have h₃ : ε_ (S.obj (Q.obj a)) (S.obj (Q.obj a')) =
      μ S _ _ ≫ S.map (ε_ (Q.obj a) (Q.obj a')) ≫ η S := rfl
  have h₄ : (e.hom.app a ⊗ₘ e.hom.app a') ≫ (e.inv.app a ≫ R.map w ≫ η R) ▷ S.obj (Q.obj a') ≫
      (λ_ _).hom = (R.map w ≫ η R) ▷ R.obj (V.obj a') ≫ (λ_ _).hom ≫ e.hom.app a' :=
    tensor_comp_leftUnitor (e.app a) _ _
  refine ⟨ε V ≫ V.map (η_ a a') ≫ δ V a a' ≫ w ▷ V.obj a' ≫ (λ_ _).hom,
    (ρ_ _).inv ≫ Q.obj a' ◁ u ≫ ε_ (Q.obj a) (Q.obj a'), ?_⟩
  simp only [← h₁, Category.assoc] at h₂
  rw [← h₂, reassoc_of% h₄, h₃]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

end Pairing

variable {k : Type u} [Field k] [CharZero k] {R W Z T : Prestack k} {r : R ⟶ W} {v : W ⟶ Z}
  {s : R ⟶ T} {q : T ⟶ Z}

/-- **Matrix functions may be read from both sides**: by a sheaf and by its dual. -/
theorem exists_matrixFunction_eq (h : r ≫ v = s ≫ q) {E E' : sheafColours Z} (p : ExactPairing E E')
    (u : 𝟙_ _ ⟶ (colourPullback q).obj E) (w : (colourPullback v).obj E ⟶ 𝟙_ _) :
    ∃ (u' : 𝟙_ _ ⟶ (colourPullback v).obj E') (w' : (colourPullback q).obj E' ⟶ 𝟙_ _),
      matrixFunction h u' w' = matrixFunction h.symm u w := by
  obtain ⟨e, he, he'⟩ := exists_colourPullback_square h
  obtain ⟨u', w', h'⟩ := exists_vector_comp_covector_eq e (a' := E') u w
  have h₁ : e.inv.app E = eqToHom (colourPullback_obj_eq h E).symm := by
    rw [← cancel_epi (e.hom.app E), Iso.hom_inv_id_app, he', eqToHom_trans, eqToHom_refl]
  rw [h₁, he'] at h'
  exact ⟨u', w', h'⟩

end MainEquivalence
