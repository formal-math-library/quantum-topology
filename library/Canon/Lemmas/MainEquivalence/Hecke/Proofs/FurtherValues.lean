import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedFactors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedTotals

/-!
# The values of a word with a further label

The values of a word with a further label in front are the product of the value of that label and
those of the others, at their points.  Where all points are equal, this is the product of two values
at one point.

## Main definitions and results

* `MainEquivalence.LabelWord.cons`: a word with a further label in front.
* `MainEquivalence.LabelWord.besideValues`: the values of the word beside a further value.
* `MainEquivalence.LabelWord.map_besideValues_comp_diagonal`: where all points are equal.
* `MainEquivalence.LabelWord.map_besideValuesWith_comp_diagonal`: the same with factors from the
  point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Products in the other order pull back. -/
private theorem map_braiding_comp_inv {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [BraidedCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] (G : 𝒜 ⥤ 𝒞)
    [G.Braided] {a b : 𝒜} {x y w t : 𝒞} {e : x ⟶ G.obj a} {e' : G.obj a ⟶ x} [IsIso e]
    (he : e' ≫ e = 𝟙 _) {p : y ⟶ G.obj b} [IsIso p] (s : y ⟶ w) (n : x ⊗ w ⟶ t) :
    G.map (β_ b a).hom ≫ inv ((e ⊗ₘ p) ≫ μ G a b) ≫ x ◁ s ≫ n =
      δ G b a ≫ (inv p ≫ s ⊗ₘ e') ≫ (β_ w x).hom ≫ n := by
  obtain rfl : e' = inv e := (IsIso.inv_eq_of_inv_hom_id he).symm
  rw [IsIso.inv_comp, Functor.map_braiding]
  simp [← id_tensorHom, tensorHom_comp_tensorHom_assoc]

end SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- A word with a further label in front. -/
abbrev cons (U : 𝒱) (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1))) :
    LabelWord x 𝒱 :=
  ⟨a.length + 1, (U, Fin.cons a.labels.1 a.labels.2), D⟩

variable [BraidedCategory 𝒱] {Y Y' B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided]

/-- A further value of a word, pulled back to equal points. -/
theorem map_braiding_comp_pullTotal (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) {g : Y ⟶ Y'} {v : Y ⟶ B}
    {v' : Fin (a.length + 2) → (Y' ⟶ B)} (h : ∀ j, g ≫ v' j = v) :
    (colourPullback g).map (β_ (a.valuesAt V fun j => v' j.succ)
        ((colourPullback (v' 0)).obj (V.obj (op U)))).hom ≫ (cons U a D).pullTotal V h =
      δ (colourPullback g) _ _ ≫ (a.pullTotal V (fun j => h j.succ) ⊗ₘ
        eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op U))).symm) ≫
          (β_ _ _).hom ≫ μ (V ⋙ colourPullback v) (op U) a.total := by
  have h₁ := SatakeTheory.MainEquivalence.map_braiding_comp_inv (colourPullback g)
    (e := eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op U))))
    (e' := eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op U))).symm) (by simp)
    (p := pullProduct (h 1) (fun j => h j.succ.succ) (V.obj (op a.labels.1))
      fun j => V.obj (op (a.labels.2 j))) (a.totalValue V v)
      (μ (V ⋙ colourPullback v) (op U) a.total)
  refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)) h₁
  refine (congrArg (fun t => (t ⊗ₘ _) ≫ _) ?_).trans (congrArg (· ≫ _) (id_tensorHom _ _))
  exact (Functor.leftUnitor_inv_app _ _)

variable {Y₀ Y₁ Y₁' Z Z' : Prestack k} {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'} {s : Z ⟶ Y₁} {s' : Z' ⟶ Y₁'}
  {f : Z ⟶ Y₀} {f' : Z' ⟶ Y₀} {r : Y ⟶ Y'} {t : Z ⟶ Z'} {r₁ : Y₁ ⟶ Y₁'}

/-- **The values of a word beside a further value** at another point. -/
def besideValues (U : 𝒱) (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1)))
    {v : Fin (a.length + 2) → (Y ⟶ B)} {v₁ : Fin (a.length + 1) → (Y₁ ⟶ B)} {v₀ : Y₀ ⟶ B}
    (h : ∀ j, (φ ≫ s) ≫ v₁ j = v j.succ) (h₀ : (φ ≫ f) ≫ v₀ = v 0) :
    (colourPullback φ).obj ((colourPullback s).obj (a.valuesAt V v₁) ⊗
      (colourPullback f).obj ((colourPullback v₀).obj (V.obj (op U)))) ⟶
        (cons U a D).valuesAt V v :=
  δ (colourPullback φ) _ _ ≫ (eqToHom (colourPullback_obj_of_comp rfl _).symm ≫
    inv (pullProduct (h 0) (fun j => h j.succ) _ _) ⊗ₘ eqToHom
      ((colourPullback_obj_of_comp h₀ _).trans (colourPullback_obj_of_comp rfl _)).symm) ≫
        (β_ _ _).hom

instance isIso_besideValues (U : 𝒱) (a : LabelWord x 𝒱)
    (D : sheafColours (pointTuples X (a.length + 1))) {v : Fin (a.length + 2) → (Y ⟶ B)}
    {v₁ : Fin (a.length + 1) → (Y₁ ⟶ B)} {v₀ : Y₀ ⟶ B} (h : ∀ j, (φ ≫ s) ≫ v₁ j = v j.succ)
    (h₀ : (φ ≫ f) ≫ v₀ = v 0) : IsIso (besideValues V U a D h h₀) := by
  unfold besideValues
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_)
  · infer_instance
  · exact inferInstanceAs (IsIso (β_ _ _).hom)

/-- **The values of a word beside a further value** at another point, pulled back to equal
points. -/
theorem map_besideValues_comp_pullTotal (w : r ≫ φ' = φ ≫ t) (w₁ : t ≫ s' = s ≫ r₁)
    (w₀ : t ≫ f' = f) (U : 𝒱) (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1)))
    {v : Y ⟶ B} {v₁ : Y₁ ⟶ B} {v₀ : Y₀ ⟶ B} {v' : Fin (a.length + 2) → (Y' ⟶ B)}
    {v₁' : Fin (a.length + 1) → (Y₁' ⟶ B)} (h' : ∀ j, (φ' ≫ s') ≫ v₁' j = v' j.succ)
    (h₀' : (φ' ≫ f') ≫ v₀ = v' 0) (h : (φ ≫ s) ≫ v₁ = v) (h₀ : (φ ≫ f) ≫ v₀ = v)
    (hr : ∀ j, r ≫ v' j = v) (h₁ : ∀ j, r₁ ≫ v₁' j = v₁) :
    (colourPullback r).map (besideValues V U a D h' h₀') ≫ (cons U a D).pullTotal V hr =
      eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s).map (a.pullTotal V h₁) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm)) ≫
            δ (colourPullback φ) _ _ ≫ (eqToHom ((colourPullback_obj_of_comp h _).trans
              (colourPullback_obj_of_comp rfl _)).symm ⊗ₘ eqToHom
                ((colourPullback_obj_of_comp h₀ _).trans (colourPullback_obj_of_comp rfl _)).symm) ≫
                  (β_ _ _).hom ≫ μ (V ⋙ colourPullback v) (op U) a.total :=
  a.map_pair_comp_pullTotal V w w₁ w₀ U h' h₀' h h₀ (fun j => hr j.succ) (hr 0) h₁
    (a.map_braiding_comp_pullTotal V U D hr)

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The values of a word beside a further value** at another point, where all points are equal. -/
theorem map_besideValues_comp_diagonal {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'} {s : Z ⟶ Y} {s' : Z' ⟶ Y₁'}
    {f : Z ⟶ Y} {f' : Z' ⟶ Y} {r : Y ⟶ Y'} {t : Z ⟶ Z'} {r₁ : Y ⟶ Y₁'} (w : r ≫ φ' = φ ≫ t)
    (w₁ : t ≫ s' = s ≫ r₁) (w₀ : t ≫ f' = f) (hf : φ ≫ f = 𝟙 Y) (hs : φ ≫ s = 𝟙 Y) (U : 𝒱)
    (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1))) {v : Y ⟶ B}
    {v' : Fin (a.length + 2) → (Y' ⟶ B)} {v₁' : Fin (a.length + 1) → (Y₁' ⟶ B)}
    (h' : ∀ j, (φ' ≫ s') ≫ v₁' j = v' j.succ) (h₀' : (φ' ≫ f') ≫ v = v' 0)
    (hr : ∀ j, r ≫ v' j = v) (h₁ : ∀ j, r₁ ≫ v₁' j = v) :
    (colourPullback r).map (besideValues V U a D h' h₀') ≫ (cons U a D).pullTotal V hr =
      (eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s).map (a.pullTotal V h₁) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm))) ≫
            ((colourPullbacks hm).diagonalProduct hf hs ((colourPullback v).obj (V.obj (op U)))
              ((colourPullback v).obj (V.obj a.total)) ≪≫
                Functor.Monoidal.μIso (V ⋙ colourPullback v) (op U) a.total).hom := by
  obtain ⟨e, e', he⟩ := (isStrict_colourPullbacks hm).exists_diagonalProduct hf hs
    (A := (colourPullback v).obj (V.obj (op U))) (B := (colourPullback v).obj (V.obj a.total))
    (colourPullback_id_obj _) (colourPullback_id_obj _)
  have h := a.map_besideValues_comp_pullTotal V w w₁ w₀ U D h' h₀' (v₁ := v)
    (by rw [hs, Category.id_comp]) (by rw [hf, Category.id_comp]) hr h₁
  refine h.trans ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) ?_))
  exact ((congrArg (· ≫ μ (V ⋙ colourPullback v) (op U) a.total) he).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm

/-- The same with factors from the point. -/
theorem map_besideValuesWith_comp_diagonal {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'} {s : Z ⟶ Y} {s' : Z' ⟶ Y₁'}
    {f : Z ⟶ Y} {f' : Z' ⟶ Y} {r : Y ⟶ Y'} {t : Z ⟶ Z'} {r₁ : Y ⟶ Y₁'} (w : r ≫ φ' = φ ≫ t)
    (w₁ : t ≫ s' = s ≫ r₁) (w₀ : t ≫ f' = f) (hf : φ ≫ f = 𝟙 Y) (hs : φ ≫ s = 𝟙 Y) (U : 𝒱)
    (a : LabelWord x 𝒱) (D : sheafColours (pointTuples X (a.length + 1)))
    {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ⟶ E'') {v : Y ⟶ B}
    {v' : Fin (a.length + 2) → (Y' ⟶ B)} {v₁' : Fin (a.length + 1) → (Y₁' ⟶ B)}
    (h' : ∀ j, (φ' ≫ s') ≫ v₁' j = v' j.succ) (h₀' : (φ' ≫ f') ≫ v = v' 0)
    (hr : ∀ j, r ≫ v' j = v) (h₁ : ∀ j, r₁ ≫ v₁' j = v) :
    (colourPullback r).map (joinWithFactors m φ' s' f' _ _ ≫ besideValues V U a D h' h₀' ▷ _) ≫
        mapWithFactor E'' ((cons U a D).pullTotal V hr) =
      (eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫
          (colourPullback s).map (mapWithFactor E' (a.pullTotal V h₁)) ⊗ₘ
            eqToHom (colourPullback_obj_of_comp w₀ _).symm))) ≫ joinWithFactors m φ s f _ _ ≫
              ((colourPullbacks hm).diagonalProduct hf hs ((colourPullback v).obj (V.obj (op U)))
                ((colourPullback v).obj (V.obj a.total)) ≪≫
                  Functor.Monoidal.μIso (V ⋙ colourPullback v) (op U) a.total).hom ▷ _ :=
  colourPullback_map_joinWithFactors m w w₁ w₀
    (a.map_besideValues_comp_diagonal V w w₁ w₀ hf hs U D h' h₀' hr h₁)

end MainEquivalence.LabelWord

end
