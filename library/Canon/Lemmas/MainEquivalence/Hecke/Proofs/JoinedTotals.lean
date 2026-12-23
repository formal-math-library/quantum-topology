import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedSpreads
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ReadProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColourMaps

/-!
# The values of a word beside a further label, where all labels are equal

Where the labels of a word come together, its value is that of the product of all labels.  So the
value of the word beside one at a further label becomes the product of two values at one point.

## Main definitions and results

* `MainEquivalence.LabelWord.allMarks`: all labels of a word go to a marked one.
* `MainEquivalence.LabelWord.map_joinedColour_comp_pullTotal`: the values beside a further label.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal Functor.OplaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace SatakeTheory.MainEquivalence

/-- Products that pull back along a braided functor, followed by maps of their values. -/
private theorem map_braiding_comp_inv {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [BraidedCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] (G : 𝒜 ⥤ 𝒞)
    [G.Braided] {a b c : 𝒜} {x y z w t : 𝒞} {e : x ⟶ G.obj a} {e' : G.obj a ⟶ x} (he : e' ≫ e = 𝟙 _)
    {p : y ⟶ G.obj b} [IsIso p] {q : z ⟶ G.obj c} [IsIso q] {m : x ⊗ y ⟶ z} {m' : a ⊗ b ⟶ c}
    (h : m ≫ q = (e ⊗ₘ p) ≫ μ G a b ≫ G.map m') {s : y ⟶ w} {s' : z ⟶ t} {n : x ⊗ w ⟶ t}
    (h' : m ≫ s' = x ◁ s ≫ n) : G.map ((β_ b a).hom ≫ m') ≫ inv q ≫ s' =
      δ G b a ≫ (inv p ≫ s ⊗ₘ e') ≫ (β_ w x).hom ≫ n := by
  have h₁ : G.map m' ≫ inv q = δ G a b ≫ (e' ⊗ₘ inv p) ≫ m := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, h, tensorHom_comp_tensorHom_assoc, he,
      IsIso.inv_hom_id, id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  rw [BraidedCategory.braiding_naturality_assoc, Functor.map_comp, Category.assoc,
    reassoc_of% h₁, h', Functor.map_braiding, tensorHom_comp_whiskerLeft_assoc]
  simp

/-- Inverses of products that pull back in two ways. -/
private theorem map_inv_comp_inv {𝒜 𝒜' 𝒞 : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* 𝒞]
    (R : 𝒜 ⥤ 𝒞) (S : 𝒜' ⥤ 𝒞) {a b : 𝒜} {a' b' z' : 𝒜'} {c d z : 𝒞} {p : a ⟶ b} [IsIso p]
    {q : c ⟶ R.obj a} [IsIso q] {u : c ⟶ d} {i : d ⟶ R.obj b} {i' : R.obj b ⟶ d} (hi : i ≫ i' = 𝟙 d)
    (h : u ≫ i = q ≫ R.map p) {p' : a' ⟶ b'} [IsIso p'] {q' : c ⟶ S.obj a'} {j : d ⟶ S.obj b'}
    (h' : u ≫ j = q' ≫ S.map p') {t : c ⟶ z} {t' : a' ⟶ z'} {l : z ⟶ S.obj z'} {l' : S.obj z' ⟶ z}
    (hl : l ≫ l' = 𝟙 z) (ht : t ≫ l = q' ≫ S.map t') :
    R.map (inv p) ≫ inv q ≫ t = i' ≫ j ≫ S.map (inv p' ≫ t') ≫ l' := by
  have e : q ≫ R.map p ≫ i' ≫ j ≫ S.map (inv p' ≫ t') ≫ l' = t := by
    rw [← reassoc_of% h, reassoc_of% hi, reassoc_of% h', ← S.map_comp_assoc,
      IsIso.hom_inv_id_assoc, ← reassoc_of% ht, hl, Category.comp_id]
  rw [← cancel_epi (R.map p), ← cancel_epi q, e]
  simp

/-- Identifications of objects come together. -/
private theorem map_eqToHom_comp {𝒜 ℬ 𝒜' ℬ' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒜']
    [Category* ℬ'] {F : ℬ ⥤ 𝒜} {F' : ℬ' ⥤ 𝒜'} {R : 𝒜' ⥤ 𝒜} {T : ℬ' ⥤ ℬ} (τ : F' ⋙ R ⟶ T ⋙ F)
    {a' : ℬ'} {b : 𝒜'} {c d : ℬ} {x y z t : 𝒜} {p₀ : (F' ⋙ R).obj a' = (T ⋙ F).obj a'}
    (hτ : τ.app a' = eqToHom p₀) (f : c ⟶ d) {p : F'.obj a' = b} {p₁ : R.obj b = x} {p₂ : x = y}
    {p₃ : y = F.obj c} {p₄ : F.obj d = z} {p₅ : z = t} {p₇ : T.obj a' = c} {p₈ : F.obj d = t} :
    R.map (eqToHom p) ≫ eqToHom p₁ ≫ eqToHom p₂ ≫ (eqToHom p₃ ≫ F.map f ≫ eqToHom p₄) ≫
      eqToHom p₅ = τ.app a' ≫ F.map (eqToHom p₇ ≫ f) ≫ eqToHom p₈ := by
  rw [hτ]
  subst p p₇ p₁ p₂ p₄ p₅
  simp

/-- Products of maps over a square of monoidal functors. -/
private theorem map_δ_comp_square {𝒜 ℬ 𝒜' ℬ' : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* ℬ] [MonoidalCategory ℬ] [Category* 𝒜'] [MonoidalCategory 𝒜'] [Category* ℬ']
    [MonoidalCategory ℬ'] {F : ℬ ⥤ 𝒜} [F.Monoidal] {F' : ℬ' ⥤ 𝒜'} [F'.Monoidal] {R : 𝒜' ⥤ 𝒜}
    [R.Monoidal] {T : ℬ' ⥤ ℬ} [T.Monoidal] (τ : F' ⋙ R ⟶ T ⋙ F) [NatTrans.IsMonoidal τ]
    {a' c' : ℬ'} {a c : ℬ} {α : T.obj a' ⟶ a} {κ : T.obj c' ⟶ c} {x' y' z' : 𝒜'} {x y z : 𝒜}
    {p' : F'.obj a' ⟶ x'} {q' : F'.obj c' ⟶ y'} {m' : x' ⊗ y' ⟶ z'} {p : F.obj a ⟶ x}
    {q : F.obj c ⟶ y} {m : x ⊗ y ⟶ z} {i : R.obj x' ⟶ x} {j : R.obj y' ⟶ y} {l : R.obj z' ⟶ z}
    (h : R.map m' ≫ l = δ R x' y' ≫ (i ⊗ₘ j) ≫ m)
    (hp : R.map p' ≫ i = τ.app a' ≫ F.map α ≫ p) (hq : R.map q' ≫ j = τ.app c' ≫ F.map κ ≫ q) :
    R.map (δ F' a' c' ≫ (p' ⊗ₘ q') ≫ m') ≫ l =
      τ.app (a' ⊗ c') ≫ F.map (δ T a' c' ≫ (α ⊗ₘ κ)) ≫ δ F a c ≫ (p ⊗ₘ q) ≫ m := by
  have hτ := NatTrans.IsMonoidal.tensor (τ := τ) a' c'
  simp only [comp_μ] at hτ
  have h₁ : τ.app (a' ⊗ c') ≫ F.map (δ T a' c') ≫ δ F _ _ =
      R.map (δ F' a' c') ≫ δ R _ _ ≫ (τ.app a' ⊗ₘ τ.app c') := by
    have h₂ : τ.app (a' ⊗ c') = R.map (δ F' a' c') ≫ δ R _ _ ≫ (τ.app a' ⊗ₘ τ.app c') ≫
        μ F _ _ ≫ F.map (μ T a' c') := by
      rw [← hτ, Category.assoc, Functor.Monoidal.δ_μ_assoc]
      simp [← Functor.map_comp_assoc]
    rw [h₂]
    simp [← Functor.map_comp_assoc]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h, ← δ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, hp, hq, Functor.map_comp, Category.assoc, ← δ_natural_assoc,
    reassoc_of% h₁, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

end SatakeTheory.MainEquivalence

namespace MainEquivalence.LabelWord

open NewLabels (allMarked)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} {B : Prestack k}

/-- All labels of a word go to one, which is marked. -/
def allMarks (a : LabelWord x 𝒱) : a.labelSet 1 ⟶ allMarked.{u + 1} 0 :=
  ⟨fun _ => 0, fun i => ⟨0, Subsingleton.elim (0 : Fin 1) i⟩,
    fun i => Subsingleton.elim (0 : Fin 1) i⟩

/-- The points of all labels are equal. -/
theorem spreadOf_allMarks (a : LabelWord x 𝒱) (j : Fin (a.length + 1)) :
    spreadOf X B a.allMarks ≫ entryValue X B (⟨j⟩ : Labels.{u} a.length) =
      entryValue X B (⟨0⟩ : Labels.{u} 0) :=
  spreadDiagonal_entryValue X B _ _

variable [Category* 𝒱] [MonoidalCategory 𝒱]

section

variable {𝒞 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] (F : 𝒱ᵒᵖ ⥤ 𝒞)

/-- A further factor of a word gives a further factor of the product of its labels. -/
theorem mulFactors_comp_totalFactors [F.LaxMonoidal] (U : 𝒱) (a : LabelWord x 𝒱) :
    a.mulFactors U (fun _ => F) ≫ ((mul U).obj a).totalFactors F =
      F.obj (op U) ◁ a.totalFactors F ≫ μ F (op U) a.total ≫
        F.map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  have h : μ F (op U) (op a.labels.1) ≫ F.leftUnitor.inv.app (op (U ⊗ a.labels.1)) =
      (𝟙 _ ⊗ₘ F.leftUnitor.inv.app (op a.labels.1)) ≫ μ F (op U) (op a.labels.1) ≫
        F.map (μ (𝟭 𝒱ᵒᵖ) (op U) (op a.labels.1)) := by
    rw [Functor.leftUnitor_inv_app, Functor.leftUnitor_inv_app, id_tensorHom_id, Category.id_comp]
    exact congrArg (_ ≫ ·) (F.map_id _).symm
  have h' := joinFactors_comp_μ F h (tupleMap F fun j => F.leftUnitor.inv.app (op (a.labels.2 j)))
  refine h'.trans ?_
  rw [id_tensorHom, Category.assoc]
  rfl

/-- The product of all labels is natural in the values. -/
theorem totalFactors_comp_app {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟]
    [F.LaxMonoidal] {F' : 𝒱ᵒᵖ ⥤ 𝒟} [F'.LaxMonoidal] {G : 𝒟 ⥤ 𝒞} [G.LaxMonoidal] (σ : F ⟶ F' ⋙ G)
    [NatTrans.IsMonoidal σ] (a : LabelWord x 𝒱) : a.totalFactors F ≫ σ.app a.total =
      a.pullFactors G (fun _ => σ) ≫ G.map (a.totalFactors F') := by
  let l : Fin (a.length + 1) → 𝒱ᵒᵖ := Fin.cons (op a.labels.1) fun j => op (a.labels.2 j)
  have h₁ := tupleMap_app σ fun j => 𝟙 (F.obj (l j))
  have h₂ := tupleMap_map F' G (fun j => σ.app (l j)) fun j => 𝟙 (F'.obj (l j))
  simp only [Category.id_comp] at h₁
  simp only [CategoryTheory.Functor.map_id] at h₂
  exact h₁.trans (Eq.trans (by simp) h₂.symm)

end

variable [BraidedCategory 𝒱] {Y Y' : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided]

/-- A further value of a word, pulled back to equal points, is a further factor of the product of
its labels. -/
theorem map_valuesMul_comp_pullTotal (U : 𝒱) (a : LabelWord x 𝒱) {g : Y ⟶ Y'} {v : Y ⟶ B}
    {v' : Fin (a.length + 1) → (Y' ⟶ B)} (h : ∀ j, g ≫ v' j = v) :
    (colourPullback g).map (a.valuesMul V U v') ≫ ((mul U).obj a).pullTotal V h =
      δ (colourPullback g) _ _ ≫
        (a.pullTotal V h ⊗ₘ eqToHom (colourPullback_obj_of_comp (h 0) (V.obj (op U))).symm) ≫
          (β_ _ _).hom ≫ μ (V ⋙ colourPullback v) (op U) a.total ≫
            (V ⋙ colourPullback v).map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  have h₁ := a.mulValues_comp_pullProduct (V := V) U (v := fun _ => v) h
  have h₂ := a.mulFactors_comp_totalFactors (V ⋙ colourPullback v) U
  exact map_braiding_comp_inv (colourPullback g) (by simp) h₁ h₂

/-- The product of the values of a word at one point pulls back. -/
theorem totalValue_comp (a : LabelWord x 𝒱) {g : Y ⟶ Y'} {v : Y ⟶ B} {v' : Y' ⟶ B}
    (h : g ≫ v' = v) : a.totalValue V v ≫ eqToHom (colourPullback_obj_of_comp h _) =
      pullProduct h (fun _ => h) _ _ ≫ (colourPullback g).map (a.totalValue V v') := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_comp_monoidal h
  have := isMonoidal_whiskerLeft V e
  have h₁ := a.totalFactors_comp_app (V ⋙ colourPullback v) (F' := V ⋙ colourPullback v')
    (G := colourPullback g) (Functor.whiskerLeft V e)
  rw [Functor.whiskerLeft_app, he] at h₁
  refine h₁.trans (congrArg (· ≫ _) ?_)
  simp only [pullFactors, Functor.whiskerLeft_app, he]
  rfl

variable {Y₀ Y₁ Y₁' Z Z' : Prestack k} {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'} {s : Z ⟶ Y₁} {s' : Z' ⟶ Y₁'}
  {f : Z ⟶ Y₀} {f' : Z' ⟶ Y₀} {r : Y ⟶ Y'} {t : Z ⟶ Z'} {r₁ : Y₁ ⟶ Y₁'}

/-- **The values of a word and a further value**, pulled back to equal points, where both go on to
one sheaf. -/
theorem map_pair_comp_pullTotal (w : r ≫ φ' = φ ≫ t) (w₁ : t ≫ s' = s ≫ r₁)
    (w₀ : t ≫ f' = f) (U : 𝒱) (a : LabelWord x 𝒱) {u v : Y ⟶ B} {v₁ : Y₁ ⟶ B} {v₀ : Y₀ ⟶ B}
    {u' : Y' ⟶ B} {v' : Fin (a.length + 1) → (Y' ⟶ B)} {v₁' : Fin (a.length + 1) → (Y₁' ⟶ B)}
    (h' : ∀ j, (φ' ≫ s') ≫ v₁' j = v' j) (h₀' : (φ' ≫ f') ≫ v₀ = u') (h : (φ ≫ s) ≫ v₁ = v)
    (h₀ : (φ ≫ f) ≫ v₀ = u) (hr : ∀ j, r ≫ v' j = v) (hu : r ≫ u' = u)
    (h₁ : ∀ j, r₁ ≫ v₁' j = v₁) {D : sheafColours Y'} {D' : sheafColours Y}
    {m : a.valuesAt V v' ⊗ (colourPullback u').obj (V.obj (op U)) ⟶ D}
    {l : (colourPullback r).obj D ⟶ D'} {n : (V ⋙ colourPullback v).obj a.total ⊗
      (colourPullback u).obj (V.obj (op U)) ⟶ D'}
    (e : (colourPullback r).map m ≫ l = δ (colourPullback r) _ _ ≫ (a.pullTotal V hr ⊗ₘ
      eqToHom (colourPullback_obj_of_comp hu (V.obj (op U))).symm) ≫ n) :
    (colourPullback r).map (δ (colourPullback φ') ((colourPullback s').obj (a.valuesAt V v₁')) _ ≫
        (eqToHom (colourPullback_obj_of_comp rfl (a.valuesAt V v₁')).symm ≫
          inv (pullProduct (h' 0) (fun j => h' j.succ) _ _) ⊗ₘ eqToHom
            ((colourPullback_obj_of_comp h₀' _).trans (colourPullback_obj_of_comp rfl _)).symm) ≫
              m) ≫ l =
      eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s).map (a.pullTotal V h₁) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm)) ≫
            δ (colourPullback φ) _ _ ≫ (eqToHom ((colourPullback_obj_of_comp h _).trans
              (colourPullback_obj_of_comp rfl _)).symm ⊗ₘ eqToHom
                ((colourPullback_obj_of_comp h₀ _).trans (colourPullback_obj_of_comp rfl _)).symm) ≫
                  n := by
  obtain ⟨τ, _, hτ⟩ := exists_colourPullback_square w
  rw [← hτ]
  refine map_δ_comp_square τ.hom e ?_ ?_
  · have w' : (φ ≫ s) ≫ r₁ = r ≫ φ' ≫ s' := by
      rw [← Category.assoc r, w, Category.assoc, Category.assoc, w₁]
    have ht (j) : (r ≫ φ' ≫ s') ≫ v₁' j = v := by
      rw [Category.assoc, h', hr]
    have e₁ := map_inv_comp_inv (colourPullback r) (colourPullback (φ ≫ s))
      (i' := eqToHom (colourPullback_obj_of_comp rfl _).symm)
      (l' := eqToHom (colourPullback_obj_of_comp h _).symm) (by simp)
      (pullProduct_comp rfl (h' 0) (fun j => h' j.succ) (hr 0) (fun j => hr j.succ) (ht 0)
        (fun j => ht j.succ) (V.obj (op a.labels.1)) fun j => V.obj (op (a.labels.2 j)))
      (pullProduct_comp w' (h₁ 0) (fun j => h₁ j.succ) h (fun _ => h) (ht 0)
        (fun j => ht j.succ) (V.obj (op a.labels.1)) fun j => V.obj (op (a.labels.2 j)))
      (by simp) (a.totalValue_comp V h)
    have e₂ : (colourPullback (φ ≫ s)).map (a.pullTotal V h₁) =
        eqToHom (colourPullback_obj_of_comp rfl _) ≫ (colourPullback φ).map
          ((colourPullback s).map (a.pullTotal V h₁)) ≫
            eqToHom (colourPullback_obj_of_comp rfl _).symm := by
      have e₂ := colourPullback_map_eqToHom (f := φ) (g := s) rfl (a.pullTotal V h₁)
      rw [← Category.assoc, ← e₂, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have e₃ := e₁.trans (congrArg (fun m => _ ≫ _ ≫ m ≫ _) e₂)
    rw [(colourPullback r).map_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) e₃).trans ?_
    exact map_eqToHom_comp τ.hom (hτ _) _
  · rw [hτ]
    simp only [eqToHom_map, eqToHom_trans]

/-- **The values of a word beside a further value**, pulled back to equal points. -/
theorem map_unionValues_comp_pullTotal (w : r ≫ φ' = φ ≫ t) (w₁ : t ≫ s' = s ≫ r₁)
    (w₀ : t ≫ f' = f) (U : 𝒱) (a : LabelWord x 𝒱) {v : Y ⟶ B} {v₁ : Y₁ ⟶ B} {v₀ : Y₀ ⟶ B}
    {v' : Fin (a.length + 1) → (Y' ⟶ B)} {v₁' : Fin (a.length + 1) → (Y₁' ⟶ B)}
    (h' : ∀ j, (φ' ≫ s') ≫ v₁' j = v' j) (h₀' : (φ' ≫ f') ≫ v₀ = v' 0) (h : (φ ≫ s) ≫ v₁ = v)
    (h₀ : (φ ≫ f) ≫ v₀ = v) (hr : ∀ j, r ≫ v' j = v) (h₁ : ∀ j, r₁ ≫ v₁' j = v₁) :
    (colourPullback r).map (a.unionValues (V := V) U h' h₀') ≫ ((mul U).obj a).pullTotal V hr =
      eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s).map (a.pullTotal V h₁) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm)) ≫
            (δ (colourPullback φ) _ _ ≫ (eqToHom ((colourPullback_obj_of_comp h _).trans
              (colourPullback_obj_of_comp rfl _)).symm ⊗ₘ eqToHom
                ((colourPullback_obj_of_comp h₀ _).trans (colourPullback_obj_of_comp rfl _)).symm) ≫
                  (β_ _ _).hom ≫ μ (V ⋙ colourPullback v) (op U) a.total) ≫
                    (V ⋙ colourPullback v).map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  have h₂ := a.map_pair_comp_pullTotal V w w₁ w₀ U h' h₀' h h₀ hr (hr 0) h₁
    (a.map_valuesMul_comp_pullTotal V U hr)
  simp only [Category.assoc] at h₂ ⊢
  exact h₂

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The values of a word beside a further value**, where all points are equal. -/
theorem map_unionValues_comp_diagonal {φ : Y ⟶ Z} {φ' : Y' ⟶ Z'} {s : Z ⟶ Y} {s' : Z' ⟶ Y'}
    {f : Z ⟶ Y} {f' : Z' ⟶ Y} {r : Y ⟶ Y'} {t : Z ⟶ Z'} (w : r ≫ φ' = φ ≫ t)
    (w₁ : t ≫ s' = s ≫ r) (w₀ : t ≫ f' = f) (hf : φ ≫ f = 𝟙 Y) (hs : φ ≫ s = 𝟙 Y) (U : 𝒱)
    (a : LabelWord x 𝒱) {v : Y ⟶ B} {v' : Fin (a.length + 1) → (Y' ⟶ B)}
    (h' : ∀ j, (φ' ≫ s') ≫ v' j = v' j) (h₀' : (φ' ≫ f') ≫ v = v' 0) (hr : ∀ j, r ≫ v' j = v) :
    (colourPullback r).map (a.unionValues (V := V) U h' h₀') ≫ ((mul U).obj a).pullTotal V hr =
      (eqToHom (colourPullback_obj_comm w _) ≫ (colourPullback φ).map (δ (colourPullback t) _ _ ≫
        (eqToHom (colourPullback_obj_comm w₁ _) ≫ (colourPullback s).map (a.pullTotal V hr) ⊗ₘ
          eqToHom (colourPullback_obj_of_comp w₀ _).symm))) ≫
            ((colourPullbacks hm).diagonalProduct hf hs ((colourPullback v).obj (V.obj (op U)))
              ((colourPullback v).obj (V.obj a.total)) ≪≫
                Functor.Monoidal.μIso (V ⋙ colourPullback v) (op U) a.total).hom ≫
                  (V ⋙ colourPullback v).map (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  obtain ⟨e, e', he⟩ := (isStrict_colourPullbacks hm).exists_diagonalProduct hf hs
    (A := (colourPullback v).obj (V.obj (op U))) (B := (colourPullback v).obj (V.obj a.total))
    (colourPullback_id_obj _) (colourPullback_id_obj _)
  have h := a.map_unionValues_comp_pullTotal V w w₁ w₀ U h' h₀' (v₁ := v)
    (by rw [hs, Category.id_comp]) (by rw [hf, Category.id_comp]) hr hr
  refine h.trans ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)))
  exact ((congrArg (· ≫ μ (V ⋙ colourPullback v) (op U) a.total) he).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm

/-- **The values of a word beside a further label**, where all labels are equal. -/
theorem map_joinedColour_comp_pullTotal (U : 𝒱) (a : LabelWord x 𝒱) :
    (colourPullback (spreadOf X B a.allMarks)).map (joinedColour (hm := hm) V U a).hom ≫
        ((mul U).obj a).pullTotal V a.spreadOf_allMarks =
      mapBesideFurther a.allMarks (a.pullTotal V a.spreadOf_allMarks) ≫
        (joinedPoint (hm := hm) V U a.total.unop).hom ≫
          (V ⋙ colourPullback (entryValue X B (⟨0⟩ : Labels.{u} 0))).map
            (a.mulFactors U fun _ => 𝟭 𝒱ᵒᵖ) := by
  have h := a.map_unionValues_comp_diagonal (hm := hm) (φ := joinSpread X B (allMarked 0))
    (φ' := joinSpread X B (a.labelSet 1)) (s := otherSpread X B (allMarked 0))
    (s' := otherSpread X B (a.labelSet 1)) (f := furtherSpread X B (allMarked 0))
    (f' := furtherSpread X B (a.labelSet 1)) (r := spreadOf X B a.allMarks)
    (t := spreadBeside X B a.allMarks) V (spreadOf_joinSpread _) (spreadBeside_otherSpread _)
    (spreadBeside_furtherSpread _) (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) U
    (join_secondLabels X B a) (join_firstLabels X B a) a.spreadOf_allMarks
  have e {Y Z : Prestack k} (f : Y ⟶ Z) : (colourPullbacks hm).map f = colourPullback f := rfl
  unfold mapBesideFurther joinedColour joinedPoint pointProduct
  dsimp +instances only [Functor.comp_obj, Functor.op_obj, CategoryTheory.Prod.fst_obj,
    CategoryTheory.Prod.snd_obj, CategoryTheory.Prod.sectR, CategoryTheory.uniformProd,
    NewLabels.withFirst, Nat.reduceAdd, besideFurther, asIso_hom, Iso.trans_hom, e,
    NewLabels.forgetMarks, NewLabels.allMarked, pointValue, colour, joinSpread, otherSpread,
    furtherSpread, spreadOf, spreadBeside, sheafColours, RankOne.ColoursQCoh, Labels,
    labelledSpreads] at h ⊢
  exact h

end MainEquivalence.LabelWord

end
