import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TotalColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColourMaps

/-!
# Maps of words where all labels are equal

The restriction of the colour of a word to equal labels is the colour of the product of its labels.
This is natural for all maps of words.

## Main results

* `SatakeTheory.MainEquivalence.pullProduct_comp`: products of values pull back along composites.
* `SatakeTheory.SheafColours.arrow_comp_arrow`: composites of arrows of colours.
* `MainEquivalence.LabelWord.colours_map_comp_toTotal`: maps of words where all labels are equal.
* `MainEquivalence.LabelWord.coloursWith_map_comp_toTotalWith`: the same with a constant factor.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat Functor.LaxMonoidal

open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue spreadDiagonal_entryValue)

namespace SatakeTheory.MainEquivalence

/-- Maps of functors on contravariant paths are natural if they are so on arrows. -/
theorem comp_map_of_toPath {V C : Type*} [Quiver V] [Category* C] {S T : (Paths V)ᵒᵖ ⥤ C}
    (τ : ∀ a, S.obj a ⟶ T.obj a) (h : ∀ {a b : V} (i : a ⟶ b),
      S.map (Quiver.Hom.op (V := Paths V) i.toPath) ≫ τ _ =
        τ _ ≫ T.map (Quiver.Hom.op (V := Paths V) i.toPath))
    {a b : (Paths V)ᵒᵖ} (i : a ⟶ b) : S.map i ≫ τ b = τ a ≫ T.map i :=
  congrArg Quiver.Hom.unop ((Paths.liftNatTrans (F := T.rightOp) (G := S.rightOp)
    (fun a => (τ (op a)).op) fun i => congrArg Quiver.Hom.op (h i).symm).naturality i.unop).symm

/-- Products of identities over monoidal functors whose composite is a third one. -/
private theorem tensor_tupleMap_comp {𝒜 𝒜' 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* 𝒜'] [MonoidalCategory 𝒜'] [Category* 𝒞] [MonoidalCategory 𝒞] {F' : 𝒜' ⥤ 𝒞}
    {G : 𝒜' ⥤ 𝒜} {F : 𝒜 ⥤ 𝒞} [F'.LaxMonoidal] [G.LaxMonoidal] [F.LaxMonoidal]
    (hF : ∀ A, F'.obj A = F.obj (G.obj A)) {e : F' ⟶ G ⋙ F} [NatTrans.IsMonoidal e]
    (he : ∀ A, e.app A = eqToHom (hF A)) {n : ℕ} {X : Fin (n + 1) → 𝒜} {Y : Fin (n + 1) → 𝒜'}
    {W : Fin (n + 1) → 𝒞} (u : ∀ j, W j = F'.obj (Y j)) (d : ∀ j, W j = F.obj (X j))
    (c : ∀ j, X j = G.obj (Y j)) :
    tupleMap F' (fun j => eqToHom (u j)) ≫ eqToHom (hF _) =
      tupleMap F (fun j => eqToHom (d j)) ≫ F.map (tupleMap G fun j => eqToHom (c j)) := by
  rw [← he, tupleMap_app, tupleMap_map]
  refine congrArg (tupleMap _) (funext fun j => ?_)
  rw [he, eqToHom_trans, eqToHom_map, eqToHom_trans]

private theorem tensor_tupleMap_comp' {𝒜 𝒜' 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* 𝒜'] [MonoidalCategory 𝒜'] [Category* 𝒞] [MonoidalCategory 𝒞] {F' : 𝒜' ⥤ 𝒞}
    {G : 𝒜' ⥤ 𝒜} {F : 𝒜 ⥤ 𝒞} [F'.LaxMonoidal] [G.LaxMonoidal] [F.LaxMonoidal]
    (hF : ∀ A, F'.obj A = F.obj (G.obj A)) {e : F' ⟶ G ⋙ F} [NatTrans.IsMonoidal e]
    (he : ∀ A, e.app A = eqToHom (hF A)) {n : ℕ} {a : 𝒜} {a' : 𝒜'} {a₀ : 𝒞} {b : Fin n → 𝒜}
    {b' : Fin n → 𝒜'} {b₀ : Fin n → 𝒞} (u : a₀ = F'.obj a') (m : ∀ j, b₀ j = F'.obj (b' j))
    (d : a₀ = F.obj a) (l : ∀ j, b₀ j = F.obj (b j)) (c : a = G.obj a')
    (k : ∀ j, b j = G.obj (b' j)) :
    ((eqToHom u ⊗ₘ tupleMap F' fun j => eqToHom (m j)) ≫ μ F' _ _) ≫ eqToHom (hF _) =
      ((eqToHom d ⊗ₘ tupleMap F fun j => eqToHom (l j)) ≫ μ F _ _) ≫
        F.map ((eqToHom c ⊗ₘ tupleMap G fun j => eqToHom (k j)) ≫ μ G _ _) :=
  tensor_tupleMap_comp hF he (X := Fin.cons a b) (Y := Fin.cons a' b') (W := Fin.cons a₀ b₀)
    (Fin.cases u m) (Fin.cases d l) (Fin.cases c k)

/-- Maps over a functor commute with totals if the maps before it do. -/
private theorem map_inv_comp_total {𝒜 𝒞 : Type*} [Category* 𝒜] [Category* 𝒞] (F : 𝒜 ⥤ 𝒞)
    {x z a : 𝒜} {x₀ a₀ y s t : 𝒞} {p : x ⟶ z} [IsIso p] {m : x ⟶ a} {q : a₀ ⟶ F.obj a} [IsIso q]
    {q' : x₀ ⟶ F.obj x} {m₀ : x₀ ⟶ a₀} (h₁ : m₀ ≫ q = q' ≫ F.map m) {p' : x₀ ⟶ y} [IsIso p']
    {e : y ⟶ F.obj z} {e' : F.obj z ⟶ y} (he : e' ≫ e = 𝟙 _) (h₂ : p' ≫ e = q' ≫ F.map p)
    {u : a₀ ⟶ s} {v : x₀ ⟶ t} {φ : t ⟶ s} (h₃ : m₀ ≫ u = v ≫ φ) :
    F.map (inv p ≫ m) ≫ inv q ≫ u = e' ≫ (inv p' ≫ v) ≫ φ := by
  have h₄ : F.map (inv p) = (e' ≫ inv p') ≫ q' := by
    rw [Functor.map_inv, IsIso.inv_eq_of_inv_hom_id]
    rw [Category.assoc, ← h₂, Category.assoc, IsIso.inv_hom_id_assoc, he]
  rw [F.map_comp, h₄, Category.assoc, Category.assoc, ← reassoc_of% h₁, IsIso.hom_inv_id_assoc, h₃]
  simp only [Category.assoc]

open Functor.OplaxMonoidal in
/-- Maps of products with a constant factor, for monoidal functors whose composite is a third. -/
private theorem map_tensor_comp {𝒜 𝒜' 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* 𝒜'] [MonoidalCategory 𝒜'] [Category* 𝒞] [MonoidalCategory 𝒞] {F' : 𝒜' ⥤ 𝒞}
    {G : 𝒜' ⥤ 𝒜} {F : 𝒜 ⥤ 𝒞} [F'.Monoidal] [G.Monoidal] [F.Monoidal]
    (hF : ∀ A, F'.obj A = F.obj (G.obj A)) {e : F' ⟶ G ⋙ F} [NatTrans.IsMonoidal e]
    (he : ∀ A, e.app A = eqToHom (hF A)) {a U : 𝒜'} {a' U' : 𝒜} {a'' c U'' : 𝒞} {f : G.obj a ⟶ a'}
    {f' : F.obj a' ⟶ a''} {f'' : F'.obj a ⟶ c} {h : c ⟶ a''}
    (H : F.map f ≫ f' = eqToHom (hF a).symm ≫ f'' ≫ h) (u : G.obj U = U') (u' : F.obj U' = U'')
    (u'' : F'.obj U = U'') :
    F.map (δ G a U ≫ (f ⊗ₘ eqToHom u)) ≫ δ F a' U' ≫ (f' ⊗ₘ eqToHom u') =
      eqToHom (hF _).symm ≫ (δ F' a U ≫ (f'' ⊗ₘ eqToHom u'')) ≫ h ▷ U'' := by
  have h₁ : e.app (a ⊗ U) ≫ F.map (δ G a U) ≫ δ F (G.obj a) (G.obj U) =
      δ F' a U ≫ (e.app a ⊗ₘ e.app U) := by
    change e.app (a ⊗ U) ≫ δ (G ⋙ F) a U = _
    rw [← cancel_epi (μ F' a U), NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ,
      Functor.Monoidal.μ_δ_assoc, Category.comp_id]
  rw [eq_comm, eqToHom_comp_iff, ← he]
  simp only [Functor.map_comp, Category.assoc]
  rw [← δ_natural_assoc, reassoc_of% h₁]
  subst u u'
  rw [tensorHom_comp_tensorHom (F.map f), H, tensorHom_comp_tensorHom]
  simp [he, ← tensorHom_id]

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y'' B : Prestack k} {n : ℕ} {g : Y' ⟶ Y''}
  {r : Y ⟶ Y'} {t : Y ⟶ Y''} {p : Y ⟶ B} {p' : Y' ⟶ B} {p'' : Y'' ⟶ B}

/-- **Products of values pull back along composites.** -/
theorem pullProduct_comp (w : r ≫ g = t) {v : Fin n → (Y ⟶ B)} {v' : Fin n → (Y' ⟶ B)}
    {v'' : Fin n → (Y'' ⟶ B)} (h : g ≫ p'' = p') (hv : ∀ j, g ≫ v'' j = v' j) (h' : r ≫ p' = p)
    (hv' : ∀ j, r ≫ v' j = v j) (h'' : t ≫ p'' = p) (hv'' : ∀ j, t ≫ v'' j = v j)
    (A : sheafColours B) (C : Fin n → sheafColours B) :
    pullProduct h'' hv'' A C ≫ eqToHom (colourPullback_obj_of_comp w _) =
      pullProduct h' hv' A C ≫ (colourPullback r).map (pullProduct h hv A C) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_comp_monoidal w
  exact tensor_tupleMap_comp' (colourPullback_obj_of_comp w) he _ _ _ _ _ _

end SatakeTheory.MainEquivalence

namespace SatakeTheory.SheafColours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {S : Type*} [Category* S]
  {𝒜 : S → Type*} [∀ A, Category* (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q Q' Q'' : NewLabels.{w} 0} {s : Q ⟶ Q'} {s' : Q' ⟶ Q''}
  {φ : Y.obj (op Q') ⟶ Y.obj (op Q)} {φ' : Y.obj (op Q'') ⟶ Y.obj (op Q')}
  {φ'' : Y.obj (op Q'') ⟶ Y.obj (op Q)} {A : 𝒜 (Y.obj (op Q))} {A' : 𝒜 (Y.obj (op Q'))}
  {A'' B : 𝒜 (Y.obj (op Q''))}

/-- Composites of arrows of colours, for strict pullbacks. -/
theorem arrow_comp_arrow (hF : F.IsStrict) {s'' : Q ⟶ Q''} (hs : s ≫ s' = s'')
    {hφ : Y.map s.op = φ} {hφ' : Y.map s'.op = φ'} {hφ'' : Y.map s''.op = φ''} (w : φ' ≫ φ = φ'')
    {e : (F.map φ').obj ((F.map φ).obj A) = (F.map φ'').obj A} {f : (F.map φ).obj A ⟶ A'}
    {f' : (F.map φ').obj A' ⟶ A''} {f'' : (F.map φ'').obj A ⟶ B} {h : B ⟶ A''}
    (H : (F.map φ').map f ≫ f' = eqToHom e ≫ f'' ≫ h) :
    K.arrow s hφ f ≫ K.arrow s' hφ' f' = K.arrow s'' hφ'' f'' ≫ (K.colour Q'').map h := by
  subst hs
  obtain ⟨e', he⟩ := hF w A
  have h₁ := (F.comp w).hom_inv_id_app A
  rw [he] at h₁
  rw [K.arrow_comp hφ hφ' hφ'' w f f', H, show (F.comp w).inv.app A = eqToHom e'.symm from
    ((eqToHom_comp_iff _ _ _).1 h₁).trans (Category.comp_id _), eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  subst hφ''
  exact (congrArg ((K.restrict _).app A ≫ ·) ((K.colour Q'').map_comp f'' h)).trans
    (Category.assoc _ _ _).symm

end SatakeTheory.SheafColours

namespace MainEquivalence.LabelWord

open NewLabels (forgetMarks)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] {B : Prestack k} (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Braided]

/-- **Maps of words give maps of the products of their values** where all points are equal. -/
theorem Hom.pullValues_comp_pullTotal {Y Y' Y'' : Prestack k} {a b : LabelWord x 𝒱} (i : a.Hom b)
    {g : Y' ⟶ Y''} {r : Y ⟶ Y'} {t : Y ⟶ Y''} (w : r ≫ g = t) {v : Y ⟶ B}
    {v' : Fin (a.length + 1) → (Y' ⟶ B)} {v'' : Fin (b.length + 1) → (Y'' ⟶ B)}
    (h : ∀ j, g ≫ v'' j = v' (i.labelMap j)) (h' : ∀ j, r ≫ v' j = v) (h'' : ∀ j, t ≫ v'' j = v) :
    (colourPullback r).map (i.pullValues (V := V) h) ≫ a.pullTotal V h' =
      eqToHom (colourPullback_obj_of_comp w _).symm ≫ b.pullTotal V h'' ≫
        (V ⋙ colourPullback v).map (i.mapFactors fun _ => 𝟭 𝒱ᵒᵖ) :=
  map_inv_comp_total _ (i.mapValues_comp_pullProduct h') (by simp)
    (pullProduct_comp w _ _ _ _ _ _ _ _) (i.mapFactors_comp_totalFactors (V ⋙ colourPullback v))

/-- Composites of maps from pullbacks of sheaves, with a factor from the point. -/
theorem mapWithFactor_comp {Y Y' Y'' : Prestack k} {g : Y' ⟶ Y''} {r : Y ⟶ Y'} {t : Y ⟶ Y''}
    (w : r ≫ g = t) (E : sheafColours (Prestack.point k)) {A : sheafColours Y''}
    {A' : sheafColours Y'} {A'' C : sheafColours Y} {f : (colourPullback g).obj A ⟶ A'}
    {f' : (colourPullback r).obj A' ⟶ A''} {f'' : (colourPullback t).obj A ⟶ C} {h : C ⟶ A''}
    (H : (colourPullback r).map f ≫ f' =
      eqToHom (colourPullback_obj_of_comp w A).symm ≫ f'' ≫ h) :
    (colourPullback r).map (mapWithFactor E f) ≫ mapWithFactor E f' =
      eqToHom (colourPullback_obj_of_comp w _).symm ≫ mapWithFactor E f'' ≫
        h ▷ (colourPullback (toPoint Y)).obj E := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_comp_monoidal w
  exact map_tensor_comp (colourPullback_obj_of_comp w) he H _ _ _

theorem totals_toPath {a b : LabelWord x 𝒱} (i : a ⟶ b) :
    totals.map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath) =
      Hom.mapFactors i fun _ => 𝟭 𝒱ᵒᵖ :=
  pathsOp_toPath i

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}

section

variable {Y : (NewLabels.{u + 1} 0)ᵒᵖ ⥤ Prestack k}
  {first : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : NewLabels.union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P (colourPullbacks hm) Y first second)
  {Q Q' Q'' : NewLabels.{u + 1} 0} {s : Q ⟶ Q'} {s' : Q' ⟶ Q''} {s'' : Q ⟶ Q''}
  {φ : Y.obj (op Q') ⟶ Y.obj (op Q)} {φ' : Y.obj (op Q'') ⟶ Y.obj (op Q')}
  {φ'' : Y.obj (op Q'') ⟶ Y.obj (op Q)}

/-- Composites of arrows of colours, for pullbacks of sheaves. -/
private theorem arrow_comp_arrow (hs : s ≫ s' = s'') (hφ : Y.map s.op = φ) (hφ' : Y.map s'.op = φ')
    (hφ'' : Y.map s''.op = φ'') (w : φ' ≫ φ = φ'')
    {A : sheafColours (Y.obj (op Q))} {A' : sheafColours (Y.obj (op Q'))}
    {A'' C : sheafColours (Y.obj (op Q''))}
    {f : (colourPullback φ).obj A ⟶ A'} {f' : (colourPullback φ').obj A' ⟶ A''}
    {f'' : (colourPullback φ'').obj A ⟶ C} {h : C ⟶ A''}
    (H : (colourPullback φ').map f ≫ f' =
      eqToHom (colourPullback_obj_of_comp w A).symm ≫ f'' ≫ h) :
    K.arrow s hφ f ≫ K.arrow s' hφ' f' = K.arrow s'' hφ'' f'' ≫ (K.colour Q'').map h :=
  K.arrow_comp_arrow (hφ := hφ) (hφ' := hφ') (hφ'' := hφ'') (isStrict_colourPullbacks hm) hs w H

private theorem arrow_comp_arrow_total (hs : s ≫ s' = s'')
    (hφ : Y.map s.op = φ) (hφ' : Y.map s'.op = φ') (hφ'' : Y.map s''.op = φ'') (w : φ' ≫ φ = φ'')
    {a b : LabelWord x 𝒱} (i : a.Hom b) {v : Y.obj (op Q'') ⟶ B}
    {v' : Fin (a.length + 1) → (Y.obj (op Q') ⟶ B)} {v'' : Fin (b.length + 1) → (Y.obj (op Q) ⟶ B)}
    (h : ∀ j, φ ≫ v'' j = v' (i.labelMap j)) (h' : ∀ j, φ' ≫ v' j = v)
    (h'' : ∀ j, φ'' ≫ v'' j = v) :
    K.arrow s hφ (i.pullValues (V := V) h) ≫ K.arrow s' hφ' (a.pullTotal V h') =
      K.arrow s'' hφ'' (b.pullTotal V h'') ≫
        (K.colour Q'').map ((V ⋙ colourPullback v).map (i.mapFactors fun _ => 𝟭 𝒱ᵒᵖ)) :=
  arrow_comp_arrow K hs hφ hφ' hφ'' w (Hom.pullValues_comp_pullTotal V i w h h' h'')

private theorem arrow_comp_arrow_totalWith (hs : s ≫ s' = s'')
    (hφ : Y.map s.op = φ) (hφ' : Y.map s'.op = φ') (hφ'' : Y.map s''.op = φ'') (w : φ' ≫ φ = φ'')
    (E : sheafColours (Prestack.point k)) {a b : LabelWord x 𝒱} (i : a.Hom b)
    {v : Y.obj (op Q'') ⟶ B} {v' : Fin (a.length + 1) → (Y.obj (op Q') ⟶ B)}
    {v'' : Fin (b.length + 1) → (Y.obj (op Q) ⟶ B)} (h : ∀ j, φ ≫ v'' j = v' (i.labelMap j))
    (h' : ∀ j, φ' ≫ v' j = v) (h'' : ∀ j, φ'' ≫ v'' j = v) :
    K.arrow s hφ (mapWithFactor E (i.pullValues (V := V) h)) ≫
        K.arrow s' hφ' (mapWithFactor E (a.pullTotal V h')) =
      K.arrow s'' hφ'' (mapWithFactor E (b.pullTotal V h'')) ≫
        (K.colour Q'').map ((V ⋙ colourPullback v).map (i.mapFactors fun _ => 𝟭 𝒱ᵒᵖ) ▷
          (colourPullback (toPoint (Y.obj (op Q'')))).obj E) :=
  arrow_comp_arrow K hs hφ hφ' hφ'' w (mapWithFactor_comp w E
    (Hom.pullValues_comp_pullTotal V i w h h' h''))

end

variable (K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
  (secondLabels X B))

private theorem Hom.overSpread_comp_toTotal {a b : LabelWord x 𝒱} (i : a.Hom b) :
    overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (Hom.colourMap i) ≫ a.toTotal V K =
      b.toTotal V K ≫ (pointColours V K).map (i.mapFactors fun _ => 𝟭 𝒱ᵒᵖ) := by
  exact arrow_comp_arrow_total V K (Q := (forgetMarks 0).obj (b.labelSet 0))
    (Q' := (forgetMarks 0).obj (a.labelSet 0)) (Q'' := ⟨0, Fin.elim0⟩)
    (s := (forgetMarks 0).map (Hom.labels 0 i)) (s' := a.allLabels) (s'' := b.allLabels)
    (φ := Hom.spread B i) (φ' := spreadDiagonal X B fun _ => ⟨0⟩)
    (φ'' := spreadDiagonal X B fun _ => ⟨0⟩) rfl rfl rfl rfl (spreadDiagonal_comp X B _ _).symm i
    (v := entryValue X B (⟨0⟩ : Labels.{u} 0)) (v' := fun j => entryValue X B ⟨j⟩)
    (v'' := fun j => entryValue X B ⟨j⟩) (Hom.spread_entryValue i)
    (fun _ => spreadDiagonal_entryValue X B _ _) fun _ => spreadDiagonal_entryValue X B _ _

/-- **Maps of words give maps of the products of their labels**, also on colours. -/
theorem colours_map_comp_toTotal {a b : (Paths (LabelWord x 𝒱))ᵒᵖ} (i : a ⟶ b) :
    (colours K V).map i ≫ b.unop.toTotal V K =
      a.unop.toTotal V K ≫ (pointColours V K).map (totals.map i) := by
  refine comp_map_of_toPath (S := colours K V) (T := totals ⋙ pointColours V K)
    (fun a => a.unop.toTotal V K) (fun i => ?_) i
  rw [colours_toPath, Functor.comp_map, totals_toPath]
  exact i.overSpread_comp_toTotal V K

variable (E : sheafColours (Prestack.point k))

theorem coloursWith_toPath {a b : LabelWord x 𝒱} (i : a ⟶ b) :
    (coloursWith V K E).map (Quiver.Hom.op (V := Paths (LabelWord x 𝒱)) i.toPath) =
      overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (mapWithFactor E (Hom.colourMap i)) :=
  pathsOp_toPath i

private theorem Hom.overSpread_comp_toTotalWith {a b : LabelWord x 𝒱} (i : a.Hom b) :
    overSpread K ((forgetMarks 0).map (Hom.labels 0 i)) rfl (mapWithFactor E (Hom.colourMap i)) ≫
        a.toTotalWith V K E =
      b.toTotalWith V K E ≫ (pointColoursWith V K E).map (i.mapFactors fun _ => 𝟭 𝒱ᵒᵖ) := by
  exact arrow_comp_arrow_totalWith V K (Q := (forgetMarks 0).obj (b.labelSet 0))
    (Q' := (forgetMarks 0).obj (a.labelSet 0)) (Q'' := ⟨0, Fin.elim0⟩)
    (s := (forgetMarks 0).map (Hom.labels 0 i)) (s' := a.allLabels) (s'' := b.allLabels)
    (φ := Hom.spread B i) (φ' := spreadDiagonal X B fun _ => ⟨0⟩)
    (φ'' := spreadDiagonal X B fun _ => ⟨0⟩) rfl rfl rfl rfl (spreadDiagonal_comp X B _ _).symm E i
    (v := entryValue X B (⟨0⟩ : Labels.{u} 0)) (v' := fun j => entryValue X B ⟨j⟩)
    (v'' := fun j => entryValue X B ⟨j⟩) (Hom.spread_entryValue i)
    (fun _ => spreadDiagonal_entryValue X B _ _) fun _ => spreadDiagonal_entryValue X B _ _

/-- **Maps of words give maps of the products of their labels**, with a factor from the point. -/
theorem coloursWith_map_comp_toTotalWith {a b : (Paths (LabelWord x 𝒱))ᵒᵖ} (i : a ⟶ b) :
    (coloursWith V K E).map i ≫ b.unop.toTotalWith V K E =
      a.unop.toTotalWith V K E ≫ (pointColoursWith V K E).map (totals.map i) := by
  refine comp_map_of_toPath (S := coloursWith V K E) (T := totals ⋙ pointColoursWith V K E)
    (fun a => a.unop.toTotalWith V K E) (fun i => ?_) i
  rw [coloursWith_toPath, Functor.comp_map, totals_toPath]
  exact i.overSpread_comp_toTotalWith V K E

end MainEquivalence.LabelWord

end
