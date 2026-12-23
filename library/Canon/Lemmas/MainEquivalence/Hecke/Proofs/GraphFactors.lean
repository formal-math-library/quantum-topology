import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GraphColours

/-!
# Factors from the point on a graph

Two sheaves have factors from the point, which come together in their product.  When this product is
restricted to a graph, then these factors act before a sheaf or after it.

## Main definitions and results

* `CategoryTheory.TensorPullback.pullFactor`, `CategoryTheory.TensorPullback.joinFactors`: pullbacks
  and products of sheaves with such factors.
* `CategoryTheory.TensorPullback.joinFactors_comp_graphProduct`: these products on a graph.
* `MainEquivalence.LabelWord.joinWithFactors_eq`: the products of sheaves with factors from the
  point.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory DerivedGeometry SatakeTheory.CoarseFunctor InfinityCat
  LanglandsSpectral DerivedGeometry.Prestack Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

noncomputable section

namespace CategoryTheory

section Exchange

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C]

/-- The middle factors are exchanged in two steps. -/
theorem tensorμ_eq_braiding (A X B Y : C) : tensorμ A X B Y = (α_ A X (B ⊗ Y)).hom ≫
    A ◁ ((β_ X (B ⊗ Y)).hom ≫ (α_ B Y X).hom ≫ B ◁ (β_ Y X).hom) ≫ (α_ A B (X ⊗ Y)).inv := by
  have h : (β_ X (B ⊗ Y)).hom ≫ (α_ B Y X).hom ≫ B ◁ (β_ Y X).hom =
      (α_ X B Y).inv ≫ (β_ X B).hom ▷ Y ≫ (α_ B X Y).hom := by
    simp [BraidedCategory.braiding_tensor_right_hom, ← MonoidalCategory.whiskerLeft_comp]
  rw [h, tensorμ]
  simp

/-- A factor moved behind two others is natural. -/
theorem braiding_factor_natural {X X' B Y Y' V : C} (x : X ⟶ X') (y : Y ⟶ Y') (n : X' ⊗ Y' ⟶ V) :
    (β_ X (B ⊗ Y)).hom ≫ (α_ B Y X).hom ≫ B ◁ ((β_ Y X).hom ≫ (x ⊗ₘ y) ≫ n) =
      (x ⊗ₘ B ◁ y) ≫ (β_ X' (B ⊗ Y')).hom ≫ (α_ B Y' X').hom ≫ B ◁ ((β_ Y' X').hom ≫ n) := by
  rw [BraidedCategory.braiding_naturality_assoc, ← BraidedCategory.braiding_naturality_assoc,
    MonoidalCategory.whiskerLeft_comp, ← id_tensorHom B y, associator_naturality_assoc,
    id_tensorHom]

variable [SymmetricCategory D] (G : C ⥤ D) [G.Braided]

/-- Images of a factor that is moved behind two others. -/
theorem map_braiding_factor {X B Y Z : C} {V : D} (x : X ⊗ Y ⟶ Z) (y : G.obj Z ⟶ V) :
    μ G X (B ⊗ Y) ≫ G.map ((β_ X (B ⊗ Y)).hom ≫ (α_ B Y X).hom ≫ B ◁ ((β_ Y X).hom ≫ x)) ≫
        δ G B Z ≫ G.obj B ◁ y =
      G.obj X ◁ δ G B Y ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom ≫
        G.obj B ◁ ((β_ _ _).hom ≫ μ G X Y ≫ G.map x ≫ y) := by
  have h₁ : μ G B (Y ⊗ X) ≫ G.map (B ◁ ((β_ Y X).hom ≫ x)) ≫ δ G B Z ≫ G.obj B ◁ y =
      G.obj B ◁ (G.map ((β_ Y X).hom ≫ x) ≫ y) := by
    rw [← μ_natural_right_assoc, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]
  have h₂ : G.obj X ◁ μ G B Y ≫ μ G X (B ⊗ Y) ≫ G.map (β_ X (B ⊗ Y)).hom ≫ G.map (α_ B Y X).hom =
      (β_ _ _).hom ≫ (α_ _ _ _).hom ≫ G.obj B ◁ μ G Y X ≫ μ G B (Y ⊗ X) := by
    rw [Functor.LaxBraided.braided_assoc, BraidedCategory.braiding_naturality_right_assoc,
      Functor.LaxMonoidal.associativity]
  rw [← cancel_epi (G.obj X ◁ μ G B Y), Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, reassoc_of% h₂, h₁, ← MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
    Category.assoc, Functor.LaxBraided.braided_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Images of products of objects with a further factor. -/
theorem map_tensorμ_factor {M N P Q U V W : C} (x : M ⟶ P ⊗ U) (y : N ⟶ Q ⊗ V) (n : U ⊗ V ⟶ W) :
    G.map ((x ⊗ₘ y) ≫ tensorμ P U Q V ≫ (P ⊗ Q) ◁ n) ≫ δ G (P ⊗ Q) W ≫ δ G P Q ▷ G.obj W =
      δ G M N ≫ ((G.map x ≫ δ G P U) ⊗ₘ (G.map y ≫ δ G Q V)) ≫ tensorμ _ _ _ _ ≫
        _ ◁ (μ G U V ≫ G.map n) := by
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ G P U Q V
  have h₁ : G.map (tensorμ P U Q V) ≫ δ G (P ⊗ Q) (U ⊗ V) = δ G (P ⊗ U) (Q ⊗ V) ≫
      (δ G P U ⊗ₘ δ G Q V) ≫ tensorμ _ _ _ _ ≫ (μ G P Q ⊗ₘ μ G U V) := by
    rw [← cancel_epi ((μ G P U ⊗ₘ μ G Q V) ≫ μ G (P ⊗ U) (Q ⊗ V)), Category.assoc, Category.assoc,
      ← reassoc_of% h, μ_δ, Category.comp_id, μ_δ_assoc, tensorHom_comp_tensorHom_assoc, μ_δ, μ_δ,
      id_tensorHom_id, Category.id_comp]
  have h₂ : (μ G P Q ⊗ₘ μ G U V) ≫ _ ◁ G.map n ≫ δ G P Q ▷ _ = _ ◁ (μ G U V ≫ G.map n) := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, μ_δ]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← δ_natural_right_assoc,
    reassoc_of% h₁, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, h₂]

end Exchange

namespace TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)

/-- Pullbacks of products along composites. -/
theorem map_δ_comp {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) (X Y : 𝒜 C) :
    (F.map f).map (δ (F.map g) X Y) ≫ δ (F.map f) _ _ ≫
        ((F.comp w).hom.app X ⊗ₘ (F.comp w).hom.app Y) =
      (F.comp w).hom.app (X ⊗ Y) ≫ δ (F.map h) X Y := by
  have h := F.map_tensorHom_μ w (𝟙 ((F.map g).obj X)) (𝟙 ((F.map g).obj Y))
  rw [id_tensorHom_id, Category.id_comp, Functor.map_id, Functor.map_id, Category.id_comp,
    Category.id_comp] at h
  rw [← h, ← Functor.map_comp_assoc, δ_μ, Functor.map_id, Category.id_comp]

variable {Y Y₀ Z T : S} {t : ∀ Y, Y ⟶ T} (ht : ∀ {Y Z} (g : Y ⟶ Z), g ≫ t Z = t Y) {E E' E'' : 𝒜 T}
  (m : E' ⊗ E ⟶ E'') (φ : Y ⟶ Z) (s : Z ⟶ Y) (f : Z ⟶ Y₀)

/-- Pullbacks of sheaves with a factor from `T`. -/
def pullFactor (g : Y ⟶ Z) (E : 𝒜 T) (A : 𝒜 Z) : (F.map g).obj (A ⊗ (F.map (t Z)).obj E) ⟶
    (F.map g).obj A ⊗ (F.map (t Y)).obj E :=
  δ (F.map g) _ _ ≫ _ ◁ (F.comp (ht g)).hom.app E

/-- The factors from `T` of two sheaves come together in their product. -/
def joinFactors (A : 𝒜 Y) (A' : 𝒜 Y₀) :
    (F.map φ).obj ((F.map s).obj (A ⊗ (F.map (t Y)).obj E') ⊗
      (F.map f).obj (A' ⊗ (F.map (t Y₀)).obj E)) ⟶
        (F.map φ).obj ((F.map s).obj A ⊗ (F.map f).obj A') ⊗ (F.map (t Y)).obj E'' :=
  (F.map φ).map ((F.pullFactor ht s E' A ⊗ₘ F.pullFactor ht f E A') ≫ tensorμ _ _ _ _ ≫
    _ ◁ (μ (F.map (t Z)) _ _ ≫ (F.map (t Z)).map m)) ≫ F.pullFactor ht φ E'' _

/-- Factors from `T` under composites. -/
theorem map_pullFactor {g : Z ⟶ Y₀} {h : Y ⟶ Y₀} (w : φ ≫ g = h) (A : 𝒜 Y₀) :
    (F.map φ).map (F.pullFactor ht g E A) ≫ δ (F.map φ) _ _ ≫
        ((F.comp w).hom.app A ⊗ₘ (F.comp (ht φ)).hom.app E) =
      (F.comp w).hom.app _ ≫ F.pullFactor ht h E A := by
  have e := F.comp_assoc w (ht g) (ht φ) (ht h) E
  rw [pullFactor, pullFactor, Functor.map_comp, Category.assoc, ← δ_natural_right_assoc,
    whiskerLeft_comp_tensorHom, e, ← tensorHom_comp_whiskerLeft, reassoc_of% F.map_δ_comp w]

/-- Factors from `T` under the identity. -/
theorem pullFactor_id (A : 𝒜 Y) : F.pullFactor ht (𝟙 Y) E A ≫ (F.idIso A).inv ▷ _ =
    (F.idIso (A ⊗ (F.map (t Y)).obj E)).inv := by
  have e := F.idIso_comp (t Y) (ht (𝟙 Y)) E
  have h := F.idIso_tensorHom_μ A ((F.map (t Y)).obj E)
  rw [← cancel_epi (F.idIso (A ⊗ (F.map (t Y)).obj E)).hom, Iso.hom_inv_id, ← h, pullFactor,
    Category.assoc, Category.assoc, μ_δ_assoc, tensorHom_comp_whiskerLeft_assoc, e,
    tensorHom_comp_whiskerRight, Iso.hom_inv_id, id_tensorHom_id]

/-- Products of factors from `T` under composites. -/
theorem map_mul_factors (φ : Y ⟶ Z) : μ (F.map φ) _ _ ≫ (F.map φ).map (μ (F.map (t Z)) E' E ≫
    (F.map (t Z)).map m) ≫ (F.comp (ht φ)).hom.app E'' =
      ((F.comp (ht φ)).hom.app E' ⊗ₘ (F.comp (ht φ)).hom.app E) ≫ μ (F.map (t Y)) E' E ≫
        (F.map (t Y)).map m := by
  have h := NatTrans.IsMonoidal.tensor (τ := (F.comp (ht φ)).hom) E' E
  have h' := (F.comp (ht φ)).hom.naturality m
  rw [comp_μ, Category.assoc] at h
  rw [Functor.comp_map] at h'
  rw [Functor.map_comp, Category.assoc, h', reassoc_of% h]

/-- Products of sheaves with factors from `T`, and maps of these sheaves. -/
theorem joinFactors_comp {A C C' : 𝒜 Y} {A' : 𝒜 Y₀} (a : (F.map φ).obj ((F.map s).obj A) ⟶ C)
    (a' : (F.map φ).obj ((F.map f).obj A') ⟶ C') :
    F.joinFactors ht m φ s f A A' ≫ (δ (F.map φ) _ _ ≫ (a ⊗ₘ a')) ▷ _ =
      δ (F.map φ) _ _ ≫ (((F.map φ).map (F.pullFactor ht s E' A) ≫ δ (F.map φ) _ _ ≫
        (a ⊗ₘ (F.comp (ht φ)).hom.app E')) ⊗ₘ ((F.map φ).map (F.pullFactor ht f E A') ≫
          δ (F.map φ) _ _ ≫ (a' ⊗ₘ (F.comp (ht φ)).hom.app E))) ≫ tensorμ _ _ _ _ ≫
            _ ◁ (μ (F.map (t Y)) E' E ≫ (F.map (t Y)).map m) := by
  have e : F.joinFactors ht m φ s f A A' ≫ (δ (F.map φ) _ _ ≫ (a ⊗ₘ a')) ▷ _ =
      ((F.map φ).map ((F.pullFactor ht s E' A ⊗ₘ F.pullFactor ht f E A') ≫ tensorμ _ _ _ _ ≫
        _ ◁ (μ (F.map (t Z)) _ _ ≫ (F.map (t Z)).map m)) ≫ δ (F.map φ) _ _ ≫
          δ (F.map φ) _ _ ▷ _) ≫ ((a ⊗ₘ a') ⊗ₘ (F.comp (ht φ)).hom.app E'') := by
    rw [joinFactors, pullFactor.eq_def _ _ φ, comp_whiskerRight, tensorHom_def' (_ ⊗ₘ _)]
    simp only [Category.assoc, whisker_exchange_assoc]
  rw [e, map_tensorμ_factor]
  simp only [Category.assoc]
  rw [whiskerLeft_comp_tensorHom, Category.assoc, F.map_mul_factors,
    ← tensorHom_comp_whiskerLeft (_ ⊗ₘ _) (_ ⊗ₘ _) (μ (F.map (t Y)) E' E ≫ _),
    ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]

variable {φ s}

/-- Factors from `T` on a section. -/
theorem map_pullFactor_section (hs : φ ≫ s = 𝟙 Y) (E : 𝒜 T) (A : 𝒜 Y) :
    (F.map φ).map (F.pullFactor ht s E A) ≫ δ (F.map φ) _ _ ≫
        (((F.comp hs).hom.app A ≫ (F.idIso A).inv) ⊗ₘ (F.comp (ht φ)).hom.app E) =
      (F.comp hs).hom.app _ ≫ (F.idIso _).inv := by
  rw [← F.pullFactor_id ht, ← reassoc_of% F.map_pullFactor ht φ hs A, tensorHom_comp_whiskerRight]

/-- **Factors from `T`** on a graph: they act before a sheaf or after it. -/
theorem joinFactors_comp_graphProduct (hs : φ ≫ s = 𝟙 Y) (A : 𝒜 Y) (A' : 𝒜 Y₀) :
    F.joinFactors ht m φ s f A A' ≫ (F.graphProduct hs f A' A).hom ▷ _ =
      (F.graphProduct hs f _ _).hom ≫ (α_ _ _ _).hom ≫
        A ◁ ((F.comp (ht (φ ≫ f))).inv.app E' ▷ _ ≫ μ (F.map (φ ≫ f)) _ _ ≫
          (F.map (φ ≫ f)).map ((β_ _ _).hom ≫ (α_ _ _ _).hom ≫ A' ◁ ((β_ _ _).hom ≫
            μ (F.map (t Y₀)) E' E ≫ (F.map (t Y₀)).map m)) ≫ F.pullFactor ht (φ ≫ f) E'' A') ≫
              (α_ _ _ _).inv := by
  have hg (A : 𝒜 Y) (A' : 𝒜 Y₀) : (F.graphProduct hs f A' A).hom = δ (F.map φ) _ _ ≫
    (((F.comp hs).hom.app A ≫ (F.idIso A).inv) ⊗ₘ (F.comp rfl).hom.app A') := rfl
  have h₁ : F.joinFactors ht m φ s f A A' ≫ (F.graphProduct hs f A' A).hom ▷ _ =
      (F.graphProduct hs f _ _).hom ≫ _ ◁ F.pullFactor ht (φ ≫ f) E A' ≫ tensorμ _ _ _ _ ≫
        _ ◁ (μ (F.map (t Y)) E' E ≫ (F.map (t Y)).map m) := by
    rw [hg, F.joinFactors_comp, F.map_pullFactor_section, F.map_pullFactor ht φ rfl A', hg,
      Category.assoc, tensorHom_comp_whiskerLeft_assoc]
  have h₂ := map_braiding_factor (F.map (φ ≫ f)) (B := A') (μ (F.map (t Y₀)) E' E ≫
    (F.map (t Y₀)).map m) ((F.comp (ht (φ ≫ f))).hom.app E'')
  rw [F.map_mul_factors, braiding_factor_natural] at h₂
  have h₃ : (F.comp (ht (φ ≫ f))).inv.app E' ▷ _ ≫ _ ◁ δ (F.map (φ ≫ f)) A' _ ≫
      ((F.comp (ht (φ ≫ f))).hom.app E' ⊗ₘ _ ◁ (F.comp (ht (φ ≫ f))).hom.app E) =
        _ ◁ F.pullFactor ht (φ ≫ f) E A' := by
    rw [whiskerLeft_comp_tensorHom, whiskerRight_comp_tensorHom, Iso.inv_hom_id_app, id_tensorHom,
      pullFactor]
  rw [h₁, pullFactor.eq_def _ _ _ E'', h₂, reassoc_of% h₃, tensorμ_eq_braiding]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc,
    associator_inv_naturality_right, associator_inv_naturality_right_assoc]

end TensorPullback

end CategoryTheory

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y Y₀ Z : Prestack k}

/-- Pullbacks of sheaves with a factor from the point. -/
theorem mapWithFactor_id (g : Y ⟶ Z) (E : sheafColours (point k)) (A : sheafColours Z) :
    mapWithFactor E (𝟙 ((colourPullback g).obj A)) =
      (colourPullbacks hm).pullFactor (fun g => comp_toPoint g) g E A := by
  obtain ⟨e, he⟩ := isStrict_colourPullbacks hm (comp_toPoint g) E
  exact congrArg (δ (colourPullback g) _ _ ≫ ·) ((id_tensorHom _ _).trans
    (congrArg (_ ◁ ·) he.symm))

variable {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'') (φ : Y ⟶ Z) (s : Z ⟶ Y) (f : Z ⟶ Y₀)

/-- **Products of sheaves with factors from the point.** -/
theorem joinWithFactors_eq (A : sheafColours Y) (A' : sheafColours Y₀) :
    joinWithFactors m φ s f A A' =
      (colourPullbacks hm).joinFactors (fun g => comp_toPoint g) m φ s f A A' := by
  rw [joinWithFactors, mapWithFactor_id hm, mapWithFactor_id hm, mapWithFactor_id hm]
  rfl

end MainEquivalence.LabelWord

end
