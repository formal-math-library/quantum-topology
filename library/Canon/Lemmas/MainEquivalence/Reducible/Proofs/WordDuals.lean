import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordPairings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordParts

/-!
# Dual values of words

Let `V` and `V'` be functors from labels to sheaves with dual values.  The values of a word of
labels under `V` are paired with those of the dual labels under `V'`.  Maps of words `a ⟶ b` give
maps of the values of `a` to those of `b` and of the dual values of `b` to those of `a`, and these
are mates.

## Main definitions and results

* `MainEquivalence.LabelWord.labelPoints`: the points of the labels of a word.
* `MainEquivalence.LabelWord.Hom.splitValues`: maps of words on the values at given points.
* `MainEquivalence.LabelWord.pairing`: the pairing of the values of a word with the dual values.
* `MainEquivalence.LabelWord.Hom.values_pairing`: maps of words keep the pairings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal

open SatakeTheory.Tori (entryPoint)

namespace MainEquivalence

section Factors

variable {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]

/-- An isomorphism that keeps pairings with a map is the inverse of its mate. -/
private theorem areMates_inv {A A' B B' : 𝒮} {p : A ⊗ A' ⟶ 𝟙_ 𝒮} {q : B ⊗ B' ⟶ 𝟙_ 𝒮} {f : A ⟶ B}
    {g : A' ⟶ B'} [IsIso g] (h : (f ⊗ₘ g) ≫ q = p) : AreMates p q f (inv g) := by
  rw [AreMates, ← h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id,
    Category.id_comp, tensorHom_id]

/-- Mates of tuples multiply. -/
private theorem areMates_tupleMap [BraidedCategory 𝒮] {n : ℕ} {a a' b b' : Fin n → 𝒮}
    {p : ∀ j, a j ⊗ a' j ⟶ 𝟙_ 𝒮} {q : ∀ j, b j ⊗ b' j ⟶ 𝟙_ 𝒮} {f : ∀ j, a j ⟶ b j}
    {f' : ∀ j, b' j ⟶ a' j} (h : ∀ j, AreMates (p j) (q j) (f j) (f' j)) :
    AreMates (tuplePairing p) (tuplePairing q) (tensorTupleMap f) (tensorTupleMap f') := by
  induction n with
  | zero => exact .id _
  | succ n ih => exact (h 0).tensor (ih fun j => h j.succ)

private theorem areMates_associator_hom [BraidedCategory 𝒮] {A A' B B' C C' : 𝒮}
    (p : A ⊗ A' ⟶ 𝟙_ 𝒮) (q : B ⊗ B' ⟶ 𝟙_ 𝒮) (r : C ⊗ C' ⟶ 𝟙_ 𝒮) :
    AreMates (mulPairing (mulPairing p q) r) (mulPairing p (mulPairing q r)) (α_ A B C).hom
      (α_ A' B' C').inv := by
  rw [← IsIso.Iso.inv_hom]
  exact areMates_inv (associator_mulPairing p q r)

/-- The value in a product splits as the dual values come together. -/
private theorem areMates_δ [BraidedCategory 𝒮] {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
    {V : 𝒱 ⥤ 𝒮} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal] (h : DualPairing V V') (U W : 𝒱) :
    AreMates (h.exact (U ⊗ W)).evaluation'
      (mulPairing (h.exact U).evaluation' (h.exact W).evaluation') (δ V U W)
        (μ V' (op U) (op W)) := by
  rw [AreMates, ← h.μ_evaluation, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Functor.Monoidal.δ_μ, Category.id_comp, id_tensorHom]

/-- Products of the values of a monoidal transformation. -/
private theorem tensor_tupleMap_app {F : 𝒮 ⥤ 𝒮} [F.LaxMonoidal] (τ : 𝟭 𝒮 ⟶ F)
    [NatTrans.IsMonoidal τ] {n : ℕ} (a : 𝒮) (b : Fin n → 𝒮) :
    (τ.app a ⊗ₘ tupleMap F fun j => τ.app (b j)) ≫ μ F _ _ = τ.app (a ⊗ tensorTuple b) := by
  have h (a b : 𝒮) : (τ.app a ⊗ₘ τ.app b) ≫ μ F _ _ = τ.app (a ⊗ b) :=
    (NatTrans.IsMonoidal.tensor a b).symm.trans (Category.id_comp _)
  have h' : (tupleMap F fun j => τ.app (b j)) = τ.app (tensorTuple b) := by
    induction n with
    | zero => exact (NatTrans.IsMonoidal.unit (τ := τ)).symm.trans (Category.id_comp _)
    | succ n ih => exact (congrArg (fun t => (_ ⊗ₘ t) ≫ _) (ih fun j => b j.succ)).trans (h _ _)
  exact (congrArg (fun t => (_ ⊗ₘ t) ≫ _) h').trans (h _ _)

private theorem prod_tensor_mkHom_id {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲] (F : 𝒱 ⥤ 𝒮)
    (G : 𝒲 ⥤ 𝒮) {U U' : 𝒱} (u : U ⟶ U') (W : 𝒲) :
    (F.prod G ⋙ MonoidalCategory.tensor 𝒮).map (Prod.mkHom u (𝟙 W)) = F.map u ▷ G.obj W := by
  simp

private theorem tensorHom_split_comp {X X' Y S T U Z W : 𝒮} (a : X ⟶ X') (d : Y ⟶ S ⊗ T)
    (t : S ⊗ T ⊗ U ⟶ Z) (m : X' ⊗ Z ⟶ W) : (a ⊗ₘ d ▷ U ≫ (α_ S T U).hom ≫ t) ≫ m =
      X ◁ (d ▷ U ≫ (α_ S T U).hom) ≫ (a ⊗ₘ t) ≫ m := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]

end Factors

section Products

variable {k : Type u} [Field k] [CharZero k] {Y Y' B : Prestack k} {n : ℕ} {g : Y ⟶ Y'} {p : Y ⟶ B}
  {p' : Y' ⟶ B} {A A' : sheafColours B} {C C' : Fin n → sheafColours B}

/-- Maps to products of values, and their pullbacks. -/
private theorem areMates_comp_pullProduct {v : Fin n → (Y ⟶ B)} {v' : Fin n → (Y' ⟶ B)}
    (h : g ≫ p' = p) (h' : ∀ j, g ≫ v' j = v j) {e : A ⊗ A' ⟶ 𝟙_ _} {c : ∀ j, C j ⊗ C' j ⟶ 𝟙_ _}
    {S S' : sheafColours Y} {s : S ⊗ S' ⟶ 𝟙_ _} {m : S ⟶ productOfValues p v A C}
    {m' : productOfValues p v A' C' ⟶ S'} (hm : AreMates s (valuesPairing p v e c) m m') :
    AreMates s (SatakeTheory.MainEquivalence.mapPairing (colourPullback g)
      (valuesPairing p' v' e c)) (m ≫ pullProduct h h' A C) (inv (pullProduct h h' A' C') ≫ m') :=
  hm.comp (areMates_inv (tensor_mapPairing _ (eqToHom_mapPairing h e)
    (tupleMap_mapPairing _ fun j => eqToHom_mapPairing (h' j) (c j))))

/-- Products of values pull back along the identity. -/
theorem pullProduct_of_id {g : Y ⟶ Y} (hg : g = 𝟙 Y) {v : Fin n → (Y ⟶ B)} (h : g ≫ p = p)
    (h' : ∀ j, g ≫ v j = v j) (A : sheafColours B) (C : Fin n → sheafColours B) :
    pullProduct h h' A C =
      eqToHom (colourPullback_obj_of_id hg (productOfValues p v A C)).symm := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_id hg
  have h₁ := tensor_tupleMap_app e.hom ((colourPullback p).obj A)
    fun j => (colourPullback (v j)).obj (C j)
  simp only [he] at h₁
  exact h₁

end Products

namespace LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {Y Y' B : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱]

variable (x B) in
/-- The points of the labels of a word. -/
def labelPoints (n : ℕ) : Fin (n + 1) → (prod (localSystems X B) (pointTuples X n) ⟶ B) :=
  Fin.cons (prod.fst _ _ ≫ evaluationAt x B) (universalValue X B)

/-- Maps of words keep the points of the labels. -/
theorem Hom.tuples_labelPoints {a b : LabelWord x 𝒱} (i : a.Hom b) (j : Fin (b.length + 1)) :
    prod.map (𝟙 (localSystems X B)) i.tuples ≫ labelPoints x B b.length j =
      labelPoints x B a.length (i.labelMap j) := by
  cases j using Fin.cases with
  | zero =>
    change _ ≫ prod.fst _ _ ≫ evaluationAt x B = prod.fst _ _ ≫ evaluationAt x B
    rw [← Category.assoc, prod.map_fst, Category.comp_id]
  | succ j =>
    cases i with
    | map f => exact (congrArg (· ≫ _) (prodMap_eq_id rfl)).trans (Category.id_comp _)
    | exchange i hs U W p => exact prodMap_universalValue (hs j)
    | move h₀ hf u W p =>
      cases j using Fin.cases with
      | zero => exact prodMap_universalValue_of_point h₀
      | succ j => exact prodMap_universalValue (hf j)
    | join h₀ hf U W₀ W p =>
      cases j using Fin.cases with
      | zero => exact prodMap_universalValue h₀
      | succ j => exact prodMap_universalValue (hf j)

variable (V : 𝒱 ⥤ sheafColours B) [V.Monoidal]

/-- **Maps of words split values**: the map of the values of the labels at given points. -/
def Hom.splitValues : {a b : LabelWord x 𝒱} → (i : a.Hom b) → (v : Fin (a.length + 1) → (Y ⟶ B)) →
    (productOfValues (v 0) (fun j => v j.succ) (V.obj a.labels.1) (fun j => V.obj (a.labels.2 j)) ⟶
      productOfValues (v (i.labelMap 0)) (fun j => v (i.labelMap j.succ)) (V.obj b.labels.1)
        fun j => V.obj (b.labels.2 j))
  | _, _, .map f, v => (V ⋙ colourPullback (v 0)).map f.1.1 ⊗ₘ tensorTupleMap fun j =>
      (V ⋙ colourPullback (v j.succ)).map (f.1.2 j)
  | _, _, .exchange i _ U W _, v => (V ⋙ colourPullback (v 0)).obj U ◁
      exchangeFactors i fun j => (V ⋙ colourPullback (v j.succ)).obj (W j)
  | _, _, .move (U' := U') (W₀ := W₀) _ _ u _ _, v =>
      ((V ⋙ colourPullback (v 0)).map u ≫ δ (V ⋙ colourPullback (v 0)) U' W₀) ▷ _ ≫
        (α_ _ _ _).hom
  | _, _, .join _ _ U W₀ W _, v => (V ⋙ colourPullback (v 0)).obj U ◁
      (δ (V ⋙ colourPullback (v 1)) W₀ (W 0) ▷ _ ≫ (α_ _ _ _).hom)

/-- The maps of the values and of the dual values are mates. -/
private theorem Hom.areMates_splitValues {V : 𝒱 ⥤ sheafColours B} [V.Monoidal]
    {V' : 𝒱ᵒᵖ ⥤ sheafColours B} [V'.Monoidal] (h : DualPairing V V') {a b : LabelWord x 𝒱}
    (i : a.Hom b) (v : Fin (a.length + 1) → (Y ⟶ B)) :
    AreMates (valuesPairing (v 0) (fun j => v j.succ) (h.exact a.labels.1).evaluation'
      fun j => (h.exact (a.labels.2 j)).evaluation') (valuesPairing (v (i.labelMap 0))
        (fun j => v (i.labelMap j.succ)) (h.exact b.labels.1).evaluation'
          fun j => (h.exact (b.labels.2 j)).evaluation') (i.splitValues V v) (i.mapValues v) := by
  cases i with
  | map f =>
    exact AreMates.tensor ((h.comp (colourPullback (v 0))).map_evaluation f.1.1)
      (areMates_tupleMap fun j => (h.comp (colourPullback (v j.succ))).map_evaluation (f.1.2 j))
  | exchange i hs U W p =>
    exact (areMates_inv (exchangeFactors_tuplePairing i fun j =>
      SatakeTheory.MainEquivalence.mapPairing (colourPullback (v j.succ))
        (h.exact (W j)).evaluation')).whiskerLeft _
  | move h₀ hf u W p =>
    exact ((AreMates.comp ((h.comp (colourPullback (v 0))).map_evaluation u)
      (areMates_δ (h.comp (colourPullback (v 0))) _ _)).whiskerRight _).comp
        (areMates_associator_hom _ _ _)
  | join h₀ hf U W₀ W p =>
    exact (((areMates_δ (h.comp (colourPullback (v 1))) W₀ (W 0)).whiskerRight _).comp
      (areMates_associator_hom _ _ _)).whiskerLeft _

section Cases

variable {g : Y ⟶ Y'} {n : ℕ}

/-- The label at `x` splits, and the product is pulled back. -/
private theorem splitValues_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' W₀ : 𝒱}
    (u : U ⟶ U' ⊗ W₀) (W : Fin n → 𝒱) {P : sheafColours (pointTuples X n)}
    {P' : sheafColours (pointTuples X (n + 1))} (p : P ⟶ (colourPullback f).obj P')
    {v₀ : Y ⟶ B} {v : Fin n → (Y ⟶ B)} {v₀' : Y' ⟶ B} {v' : Fin (n + 1) → (Y' ⟶ B)}
    (k₀ : g ≫ v₀' = v₀) (k₁ : g ≫ v' 0 = v₀) (k₂ : ∀ j : Fin n, g ≫ v' j.succ = v j)
    (h : ∀ j, g ≫ (Fin.cons v₀' v' : Fin (n + 2) → (Y' ⟶ B)) j =
      (Fin.cons v₀ v : Fin (n + 1) → (Y ⟶ B)) ((Hom.move (x := x) h₀ hf u W p).labelMap j)) :
    (V ⋙ colourPullback v₀).map u ▷
        (tensorTuple fun j => (𝟭 𝒱 ⋙ V ⋙ colourPullback (v j)).obj (W j)) ≫
      δ (V ⋙ colourPullback v₀) U' W₀ ▷ _ ≫ (α_ _ _ _).hom ≫
        (eqToHom (colourPullback_obj_of_comp k₀ (V.obj U')) ⊗ₘ
          (eqToHom (colourPullback_obj_of_comp k₁ (V.obj W₀)) ⊗ₘ
            tupleMap (colourPullback g) fun j =>
              eqToHom (colourPullback_obj_of_comp (k₂ j) (V.obj (W j)))) ≫
                μ (colourPullback g) _ _) ≫ μ (colourPullback g) _ _ =
      (Hom.move (x := x) h₀ hf u W p).splitValues V (Fin.cons v₀ v) ≫
        pullProduct (h 0) (fun j => h j.succ) _ _ := by
  rw [← comp_whiskerRight_assoc, ← Category.assoc]
  rfl

/-- A moving label splits, and the product is pulled back. -/
private theorem splitValues_join {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱)
    (W : Fin (n + 1) → 𝒱) {P : sheafColours (pointTuples X (n + 1))}
    {P' : sheafColours (pointTuples X (n + 2))} (p : P ⟶ (colourPullback f).obj P')
    {v₀ : Y ⟶ B} {v : Fin (n + 1) → (Y ⟶ B)} {v₀' : Y' ⟶ B} {v' : Fin (n + 2) → (Y' ⟶ B)}
    (k₀ : g ≫ v₀' = v₀) (k₁ : g ≫ v' 0 = v 0) (k₂ : ∀ j : Fin (n + 1), g ≫ v' j.succ = v j)
    (h : ∀ j, g ≫ (Fin.cons v₀' v' : Fin (n + 3) → (Y' ⟶ B)) j =
      (Fin.cons v₀ v : Fin (n + 2) → (Y ⟶ B)) ((Hom.join (x := x) h₀ hf U W₀ W p).labelMap j)) :
    (eqToHom (colourPullback_obj_of_comp k₀ (V.obj U)) ⊗ₘ
      δ (𝟭 𝒱 ⋙ V ⋙ colourPullback (v 0)) W₀ (W 0) ▷
        (tensorTuple fun j : Fin n => (𝟭 𝒱 ⋙ V ⋙ colourPullback (v j.succ)).obj (W j.succ)) ≫
          (α_ _ _ _).hom ≫ (eqToHom (colourPullback_obj_of_comp k₁ (V.obj W₀)) ⊗ₘ
            tupleMap (colourPullback g) fun j =>
              eqToHom (colourPullback_obj_of_comp (k₂ j) (V.obj (W j)))) ≫
                μ (colourPullback g) _ _) ≫ μ (colourPullback g) _ _ =
      (Hom.join (x := x) h₀ hf U W₀ W p).splitValues V (Fin.cons v₀ v) ≫
        pullProduct (h 0) (fun j => h j.succ) _ _ := by
  have e : δ (𝟭 𝒱 ⋙ V ⋙ colourPullback (v 0)) W₀ (W 0) = δ (V ⋙ colourPullback (v 0)) W₀ (W 0) := by
    simp
  rw [e]
  exact tensorHom_split_comp _ _ _ _

end Cases

section Values

variable {n : ℕ}

private theorem values_map {L L' : 𝒱 × (Fin n → 𝒱)} {P P' : sheafColours (pointTuples X n)}
    (f : (L, P) ⟶ (L', P')) : (Hom.map (x := x) f).values V =
      (Hom.map (x := x) f).splitValues V (labelPoints x B _) ≫
        pullProduct ((Hom.map (x := x) f).tuples_labelPoints 0)
          (fun j => (Hom.map (x := x) f).tuples_labelPoints j.succ) _ _ :=
  congrArg (_ ≫ ·) (pullProduct_of_id (prodMap_eq_id rfl) _ _ _ _).symm

private theorem values_exchange (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒱) {P P' : sheafColours (pointTuples X (n + 1))}
    (p : P ⟶ (colourPullback s).obj P') : (Hom.exchange (x := x) i hs U W p).values V =
      (Hom.exchange (x := x) i hs U W p).splitValues V (labelPoints x B _) ≫
        pullProduct ((Hom.exchange (x := x) i hs U W p).tuples_labelPoints 0)
          (fun j => (Hom.exchange (x := x) i hs U W p).tuples_labelPoints j.succ) _ _ :=
  exchangeProduct_eq i _ _ (V.obj U) fun j => V.obj (W j)

private theorem values_move {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U U' W₀ : 𝒱}
    (u : U ⟶ U' ⊗ W₀) (W : Fin n → 𝒱) {P : sheafColours (pointTuples X n)}
    {P' : sheafColours (pointTuples X (n + 1))} (p : P ⟶ (colourPullback f).obj P') :
    (Hom.move (x := x) h₀ hf u W p).values V =
      (Hom.move (x := x) h₀ hf u W p).splitValues V (labelPoints x B _) ≫
        pullProduct ((Hom.move (x := x) h₀ hf u W p).tuples_labelPoints 0)
          (fun j => (Hom.move (x := x) h₀ hf u W p).tuples_labelPoints j.succ) _ _ := by
  have h := (Hom.move (x := x) h₀ hf u W p).tuples_labelPoints (B := B)
  refine Eq.trans (congrArg (· ≫ _) ?_) (splitValues_move (v₀ := prod.fst _ _ ≫ evaluationAt x B)
    (v := universalValue X B) (v₀' := prod.fst _ _ ≫ evaluationAt x B) (v' := universalValue X B) V
      h₀ hf u W p (h 0) (h 1) (fun j => h j.succ.succ) h)
  exact prod_tensor_mkHom_id (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B))
    (Functor.pi (fun j => 𝟭 𝒱 ⋙ V ⋙ colourPullback (universalValue X B j)) ⋙ tensorTuples _ n) u W

private theorem values_join {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
    (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U W₀ : 𝒱)
    (W : Fin (n + 1) → 𝒱) {P : sheafColours (pointTuples X (n + 1))}
    {P' : sheafColours (pointTuples X (n + 2))} (p : P ⟶ (colourPullback f).obj P') :
    (Hom.join (x := x) h₀ hf U W₀ W p).values V =
      (Hom.join (x := x) h₀ hf U W₀ W p).splitValues V (labelPoints x B _) ≫
        pullProduct ((Hom.join (x := x) h₀ hf U W₀ W p).tuples_labelPoints 0)
          (fun j => (Hom.join (x := x) h₀ hf U W₀ W p).tuples_labelPoints j.succ) _ _ := by
  have h := (Hom.join (x := x) h₀ hf U W₀ W p).tuples_labelPoints (B := B)
  exact splitValues_join (v₀ := prod.fst _ _ ≫ evaluationAt x B) (v := universalValue X B)
    (v₀' := prod.fst _ _ ≫ evaluationAt x B) (v' := universalValue X B) V h₀ hf U W₀ W p (h 0) (h 1)
      (fun j => h j.succ.succ) h

/-- **Maps of words split values** and pull them back. -/
theorem Hom.values_eq {a b : LabelWord x 𝒱} (i : a.Hom b) :
    i.values V = i.splitValues V (labelPoints x B a.length) ≫
      pullProduct (i.tuples_labelPoints 0) (fun j => i.tuples_labelPoints j.succ) _ _ := by
  cases i with
  | map f => exact values_map V f
  | exchange i hs U W p => exact values_exchange V i hs U W p
  | move h₀ hf u W p => exact values_move V h₀ hf u W p
  | join h₀ hf U W₀ W p => exact values_join V h₀ hf U W₀ W p

end Values

variable {V} {V' : 𝒱ᵒᵖ ⥤ sheafColours B} [V'.Monoidal] (h : DualPairing V V')

/-- The pairing of the values of a word with those of the dual labels. -/
def pairing (a : LabelWord x 𝒱) :
    a.values V ⊗ a.valuesAt V' (labelPoints x B a.length) ⟶ 𝟙_ _ :=
  valuesPairing (labelPoints x B a.length 0) (fun j => labelPoints x B a.length j.succ)
    (h.exact a.labels.1).evaluation' fun j => (h.exact (a.labels.2 j)).evaluation'

/-- **Maps of words keep the pairings of their values.** -/
theorem Hom.values_pairing {a b : LabelWord x 𝒱} (i : a.Hom b) :
    i.values V ▷ _ ≫ SatakeTheory.MainEquivalence.mapPairing
      (colourPullback (prod.map (𝟙 _) i.tuples)) (b.pairing h) =
        a.values V ◁ i.pullValues i.tuples_labelPoints ≫ a.pairing h := by
  rw [i.values_eq V]
  exact areMates_comp_pullProduct _ _ (i.areMates_splitValues h _)

end LabelWord

end MainEquivalence

end
