import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedSpreads
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductsOfIntegrals

/-!
# Sheaves with factors from the point beside a further one

Let sheaves have factors from the point.  The factor of a product of two such sheaves is the product
of their factors.  This commutes with pullbacks along squares, so with maps of labels beside a
further label.

## Main results

* `MainEquivalence.LabelWord.colourPullback_map_joinWithFactors`: for squares of prestacks.
* `MainEquivalence.LabelWord.map_joinWithFactors`: for labels that come together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence.LabelWord

section Products

variable {𝒜 ℬ : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* ℬ] [MonoidalCategory ℬ]

/-- Products of maps over a monoidal map from a composite functor. -/
private theorem map_δ_comp_triangle {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] {F : 𝒜 ⥤ ℬ}
    [F.Monoidal] {T : ℬ ⥤ 𝒞} [T.Monoidal] {G : 𝒜 ⥤ 𝒞} [G.Monoidal] (τ : F ⋙ T ⟶ G)
    [NatTrans.IsMonoidal τ] {a c : 𝒜} {x y : ℬ} {x' y' : 𝒞} {p : F.obj a ⟶ x} {q : F.obj c ⟶ y}
    {i : T.obj x ⟶ x'} {j : T.obj y ⟶ y'} {p' : G.obj a ⟶ x'} {q' : G.obj c ⟶ y'}
    (hp : T.map p ≫ i = τ.app a ≫ p') (hq : T.map q ≫ j = τ.app c ≫ q') :
    T.map (δ F a c ≫ (p ⊗ₘ q)) ≫ δ T x y ≫ (i ⊗ₘ j) = τ.app (a ⊗ c) ≫ δ G a c ≫ (p' ⊗ₘ q') := by
  have h : T.map (δ F a c) ≫ δ T _ _ ≫ (τ.app a ⊗ₘ τ.app c) = τ.app (a ⊗ c) ≫ δ G a c := by
    have hτ := NatTrans.IsMonoidal.tensor (τ := τ) a c
    rw [← cancel_epi (μ (F ⋙ T) a c), reassoc_of% hτ]
    simp [← Functor.map_comp_assoc]
  rw [Functor.map_comp, Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, hp, hq,
    ← tensorHom_comp_tensorHom, reassoc_of% h]

/-- Products of maps over a square of monoidal functors. -/
private theorem map_δ_comp_square {𝒞 ℬ' : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* ℬ']
    [MonoidalCategory ℬ'] {F : 𝒜 ⥤ ℬ} [F.Monoidal] {T : ℬ ⥤ 𝒞} [T.Monoidal] {F' : 𝒜 ⥤ ℬ'}
    [F'.Monoidal] {T' : ℬ' ⥤ 𝒞} [T'.Monoidal] (τ : F ⋙ T ⟶ F' ⋙ T') [NatTrans.IsMonoidal τ]
    {a c : 𝒜} {x y : ℬ} {x' y' : ℬ'} {x₁ y₁ : 𝒞} {p : F.obj a ⟶ x} {q : F.obj c ⟶ y}
    {i : T.obj x ⟶ x₁} {j : T.obj y ⟶ y₁} {p' : F'.obj a ⟶ x'} {q' : F'.obj c ⟶ y'}
    {i' : T'.obj x' ⟶ x₁} {j' : T'.obj y' ⟶ y₁} (hp : T.map p ≫ i = τ.app a ≫ T'.map p' ≫ i')
    (hq : T.map q ≫ j = τ.app c ≫ T'.map q' ≫ j') :
    T.map (δ F a c ≫ (p ⊗ₘ q)) ≫ δ T x y ≫ (i ⊗ₘ j) =
      τ.app (a ⊗ c) ≫ T'.map (δ F' a c ≫ (p' ⊗ₘ q')) ≫ δ T' x' y' ≫ (i' ⊗ₘ j') := by
  rw [map_δ_comp_triangle τ hp hq, Functor.map_comp T', Category.assoc, ← δ_natural_assoc,
    tensorHom_comp_tensorHom, comp_δ, Category.assoc]

/-- A braided functor respects the exchange of factors. -/
private theorem map_tensorμ_comp_δ [BraidedCategory 𝒜] [BraidedCategory ℬ] (T : 𝒜 ⥤ ℬ) [T.Braided]
    (a p a' p' : 𝒜) : T.map (tensorμ a p a' p') ≫ δ T (a ⊗ a') (p ⊗ p') ≫ (δ T a a' ⊗ₘ δ T p p') =
      δ T (a ⊗ p) (a' ⊗ p') ≫ (δ T a p ⊗ₘ δ T a' p') ≫ tensorμ _ _ _ _ := by
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ T a p a' p'
  rw [← cancel_epi ((μ T a p ⊗ₘ μ T a' p') ≫ μ T (a ⊗ p) (a' ⊗ p')), Category.assoc,
    ← reassoc_of% h]
  simp [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc]

/-- Factors change places between products of maps over a braided functor. -/
private theorem map_tensorμ_comp_factors [BraidedCategory 𝒜] [BraidedCategory ℬ] {T : 𝒜 ⥤ ℬ}
    [T.Braided] {a p a' p' q : 𝒜} {x x' y y' z : ℬ} {α : T.obj a ⟶ x} {α' : T.obj a' ⟶ x'}
    {π : T.obj p ⟶ y} {π' : T.obj p' ⟶ y'} {κ : T.obj q ⟶ z} {n : p ⊗ p' ⟶ q} {n' : y ⊗ y' ⟶ z}
    (h : T.map n ≫ κ = δ T p p' ≫ (π ⊗ₘ π') ≫ n') :
    T.map (tensorμ a p a' p' ≫ _ ◁ n) ≫ δ T (a ⊗ a') q ≫ (δ T a a' ≫ (α ⊗ₘ α') ⊗ₘ κ) =
      δ T (a ⊗ p) (a' ⊗ p') ≫ (δ T a p ≫ (α ⊗ₘ π) ⊗ₘ δ T a' p' ≫ (α' ⊗ₘ π')) ≫
        tensorμ x y x' y' ≫ _ ◁ n' := by
  have h₁ := map_tensorμ_comp_δ T a p a' p'
  rw [← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc, ← reassoc_of% h₁, Functor.map_comp,
    Category.assoc, ← δ_natural_right_assoc]
  simp only [tensorHom_comp_tensorHom, ← id_tensorHom, Category.comp_id, Category.id_comp, h]

end Products

variable {k : Type u} [Field k] [CharZero k]

section Squares

variable {Y Y' Y₁ Y₁' Z Z' Y₀ : Prestack k} {r : Y' ⟶ Y} {r₁ : Y₁' ⟶ Y₁} {φ : Y ⟶ Z}
  {φ' : Y' ⟶ Z'} {b : Z' ⟶ Z} {s : Z ⟶ Y₁} {s' : Z' ⟶ Y₁'} {f₀ : Z ⟶ Y₀} {f₀' : Z' ⟶ Y₀}
  (E : sheafColours (point k))

/-- Maps with a factor from the point, over a square of pullbacks. -/
private theorem map_mapWithFactor_square {X₁ X₂ X₃ X₄ : Prestack k} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₄}
    {a' : X₁ ⟶ X₃} {b' : X₃ ⟶ X₄} (w : a ≫ b = a' ≫ b') {A : sheafColours X₄}
    {A₂ : sheafColours X₂} {A₃ : sheafColours X₃} {A₁ : sheafColours X₁}
    {p : (colourPullback b).obj A ⟶ A₂} {i : (colourPullback a).obj A₂ ⟶ A₁}
    {p' : (colourPullback b').obj A ⟶ A₃} {i' : (colourPullback a').obj A₃ ⟶ A₁}
    (h : (colourPullback a).map p ≫ i =
      eqToHom (colourPullback_obj_comm w A) ≫ (colourPullback a').map p' ≫ i') :
    (colourPullback a).map (mapWithFactor E p) ≫ mapWithFactor E i =
      eqToHom (colourPullback_obj_comm w _) ≫
        (colourPullback a').map (mapWithFactor E p') ≫ mapWithFactor E i' := by
  obtain ⟨τ, _, hτ⟩ := exists_colourPullback_square w
  unfold mapWithFactor
  rw [← hτ]
  refine map_δ_comp_square τ.hom (by rw [hτ]; exact h) ?_
  rw [hτ]
  simp only [eqToHom_map, eqToHom_trans]

/-- Maps with a factor from the point, over a composite of pullbacks. -/
private theorem map_mapWithFactor_triangle {X₁ X₂ X₃ : Prestack k} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    {c : X₁ ⟶ X₃} (w : a ≫ b = c) {A : sheafColours X₃} {A₂ : sheafColours X₂}
    {A₁ : sheafColours X₁} {p : (colourPullback b).obj A ⟶ A₂} {i : (colourPullback a).obj A₂ ⟶ A₁}
    {p' : (colourPullback c).obj A ⟶ A₁} (h : (colourPullback a).map p ≫ i =
      eqToHom (colourPullback_obj_of_comp w A).symm ≫ p') :
    (colourPullback a).map (mapWithFactor E p) ≫ mapWithFactor E i =
      eqToHom (colourPullback_obj_of_comp w _).symm ≫ mapWithFactor E p' := by
  obtain ⟨τ, _, hτ⟩ := exists_colourPullback_triangle w
  have hτ' C : τ.hom.app C = eqToHom (colourPullback_obj_of_comp w C).symm := (hτ C).choose_spec
  unfold mapWithFactor
  rw [← hτ']
  refine map_δ_comp_triangle τ.hom (by rw [hτ']; exact h) ?_
  rw [hτ']
  simp only [eqToHom_map, eqToHom_trans]

/-- Products of sheaves from the point pull back. -/
private theorem map_pointProduct (b : Z' ⟶ Z) {E E' E'' : sheafColours (point k)}
    (m : E' ⊗ E ⟶ E'') :
    (colourPullback b).map (μ (colourPullback (toPoint Z)) _ _ ≫ (colourPullback _).map m) ≫
        eqToHom (colourPullback_obj_of_comp (comp_toPoint b) E'').symm =
      δ (colourPullback b) _ _ ≫ (eqToHom (colourPullback_obj_of_comp (comp_toPoint b) E').symm ⊗ₘ
        eqToHom (colourPullback_obj_of_comp (comp_toPoint b) E).symm) ≫
          μ (colourPullback (toPoint Z')) _ _ ≫ (colourPullback _).map m := by
  obtain ⟨τ, _, hτ⟩ := exists_colourPullback_triangle (comp_toPoint b)
  have hτ' C : τ.hom.app C = eqToHom (colourPullback_obj_of_comp (comp_toPoint b) C).symm :=
    (hτ C).choose_spec
  have h := NatTrans.IsMonoidal.tensor (τ := τ.hom) E' E
  rw [← hτ', ← hτ', ← hτ', ← reassoc_of% h, ← τ.hom.naturality, comp_μ]
  simp

variable {E} {E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'') {A : sheafColours Y₀}
  {C : sheafColours Y₁} {C' : sheafColours Y₁'} {D : sheafColours Y} {D' : sheafColours Y'}

/-- Factors from the point come together before or after a pullback. -/
private theorem map_factors_comp (w₁ : b ≫ s = s' ≫ r₁) (w₀ : b ≫ f₀ = f₀')
    (f : (colourPullback r₁).obj C ⟶ C') :
    (colourPullback b).map ((mapWithFactor E' (𝟙 ((colourPullback s).obj C)) ⊗ₘ
        mapWithFactor E (𝟙 ((colourPullback f₀).obj A))) ≫ tensorμ _ _ _ _ ≫
          _ ◁ (μ (colourPullback (toPoint Z)) _ _ ≫ (colourPullback _).map m)) ≫
        mapWithFactor E'' (δ (colourPullback b) _ _ ≫
          (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s').map f ⊗ₘ
            eqToHom (colourPullback_obj_of_comp w₀ _).symm)) =
      (δ (colourPullback b) _ _ ≫ (eqToHom (colourPullback_obj_comm w₁ _) ≫
          (colourPullback s').map (mapWithFactor E' f) ⊗ₘ
            eqToHom (colourPullback_obj_of_comp w₀ _).symm)) ≫
        (mapWithFactor E' (𝟙 ((colourPullback s').obj C')) ⊗ₘ
          mapWithFactor E (𝟙 ((colourPullback f₀').obj A))) ≫ tensorμ _ _ _ _ ≫
            _ ◁ (μ (colourPullback (toPoint Z')) _ _ ≫ (colourPullback _).map m) := by
  have h := map_tensorμ_comp_factors (a := (colourPullback s).obj C)
    (a' := (colourPullback f₀).obj A)
    (α := eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s').map f)
    (α' := eqToHom (colourPullback_obj_of_comp w₀ A).symm) (map_pointProduct b m)
  have h₁ := map_mapWithFactor_square E' w₁ (p := 𝟙 _)
    (i := eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s').map f) (p' := f) (i' := 𝟙 _)
    (by simp)
  have h₀ := map_mapWithFactor_triangle E w₀ (A := A) (p := 𝟙 _)
    (i := eqToHom (colourPullback_obj_of_comp w₀ _).symm) (p' := 𝟙 _) (by simp)
  rw [Functor.map_comp, Category.assoc]
  unfold mapWithFactor at h₁ h₀ ⊢
  rw [h, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, h₁, h₀, Category.assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc]

/-- **Factors from the point** may be added to two sheaves and their product before or after
pullbacks along squares. -/
theorem colourPullback_map_joinWithFactors (w : r ≫ φ = φ' ≫ b) (w₁ : b ≫ s = s' ≫ r₁)
    (w₀ : b ≫ f₀ = f₀') {e : (colourPullback φ).obj ((colourPullback s).obj C ⊗
      (colourPullback f₀).obj A) ⟶ D} {e' : (colourPullback φ').obj ((colourPullback s').obj C' ⊗
        (colourPullback f₀').obj A) ⟶ D'} {f : (colourPullback r₁).obj C ⟶ C'}
    {g : (colourPullback r).obj D ⟶ D'}
    (h : (colourPullback r).map e ≫ g = (eqToHom (colourPullback_obj_comm w _) ≫
      (colourPullback φ').map (δ (colourPullback b) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s').map f ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm))) ≫ e') :
    (colourPullback r).map (joinWithFactors m φ s f₀ C A ≫ e ▷ _) ≫ mapWithFactor E'' g =
      (eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ').map (δ (colourPullback b) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s').map (mapWithFactor E' f) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm))) ≫
        joinWithFactors m φ' s' f₀' C' A ≫ e' ▷ _ := by
  have hj {Y Z : Prestack k} {φ : Y ⟶ Z} {G : sheafColours Z} {D : sheafColours Y}
      (e : (colourPullback φ).obj G ⟶ D) :
      mapWithFactor E'' (𝟙 ((colourPullback φ).obj G)) ≫ e ▷ _ = mapWithFactor E'' e := by
    unfold mapWithFactor
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  have h₁ := map_factors_comp (A := A) m w₁ w₀ f
  have h₂ := map_mapWithFactor_square E'' w (h.trans (Category.assoc _ _ _))
  obtain ⟨τ, _, hτ⟩ := exists_colourPullback_square w
  unfold joinWithFactors
  rw [Category.assoc, hj, Category.assoc, Category.assoc, hj, Functor.map_comp, Category.assoc, h₂,
    ← hτ, ← hτ]
  have hn {G G' : sheafColours Z} (u : G ⟶ G') : (colourPullback r).map ((colourPullback φ).map u) ≫
      τ.hom.app G' = τ.hom.app G ≫ (colourPullback φ').map ((colourPullback b).map u) :=
    τ.hom.naturality u
  rw [reassoc_of% hn]
  refine congrArg (τ.hom.app _ ≫ ·) ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun v => (colourPullback φ').map v ≫ mapWithFactor E'' e') h₁

end Squares

section Spreads

variable {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} {Q Q' : NewLabels.{u + 1} 1}
  {A : sheafColours ((labelledSpreads X B).obj (op ⟨0, Fin.elim0⟩))} {C D : spreadColours X B Q}
  {C' D' : spreadColours X B Q'} (t : Q ⟶ Q')

/-- **Factors from the point** may be added to a sheaf, a further one and their product, before or
after labels come together. -/
theorem map_joinWithFactors {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'')
    {e : besideFurther C A ⟶ D} {e' : besideFurther C' A ⟶ D'}
    {f : (colourPullback (spreadOf X B t)).obj C ⟶ C'}
    {g : (colourPullback (spreadOf X B t)).obj D ⟶ D'}
    (h : (colourPullback (spreadOf X B t)).map e ≫ g = mapBesideFurther t f ≫ e')
    {j : besideFurther (withFactor E' C) (withFactor E A) ⟶ withFactor E'' D}
    (hj : j = joinWithFactors m (joinSpread X B Q) (otherSpread X B Q) (furtherSpread X B Q) C A ≫
      e ▷ _)
    {j' : besideFurther (withFactor E' C') (withFactor E A) ⟶ withFactor E'' D'}
    (hj' : j' = joinWithFactors m (joinSpread X B Q') (otherSpread X B Q') (furtherSpread X B Q') C'
      A ≫ e' ▷ _) :
    (colourPullback (spreadOf X B t)).map j ≫ mapWithFactor E'' g =
      mapBesideFurther t (mapWithFactor E' f) ≫ j' := by
  subst hj hj'
  unfold mapBesideFurther at h ⊢
  dsimp +instances only [Functor.comp_obj, Functor.op_obj, CategoryTheory.Prod.fst_obj,
    CategoryTheory.Prod.snd_obj, CategoryTheory.Prod.sectR, CategoryTheory.uniformProd,
    NewLabels.withFirst, Nat.reduceAdd, besideFurther] at e e' h ⊢
  refine colourPullback_map_joinWithFactors m ?_ ?_ ?_ h
  · exact spreadOf_joinSpread t
  · exact spreadBeside_otherSpread t
  · exact spreadBeside_furtherSpread t

end Spreads

end MainEquivalence.LabelWord

end
