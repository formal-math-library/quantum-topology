/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Loop
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.RevTrace
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The second colouring by units

With all second colours the unit object and the canonical identifications at the coupons the
reversed invariant of a drawing is one, so the reversed formula of a presentation without link is
the inverse of the rank.

## Main definitions

* `ShortProofs.SurgeryHQFT.unitDecoration`: this second colouring.

## Main results

* `ShortProofs.SurgeryHQFT.revValue_unitDecoration`: its formula without link components.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim scalarDim_eq_scalarTrace_id
  scalarDim_eq_of_iso)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {ι : Type}

/-- A row of units, whatever the labels, is the unit. -/
def neutralUnitIso : ∀ r : List (G × ι), neutralRowObj (fun _ => 𝟙_ C) r ≅ 𝟙_ C
  | [] => Iso.refl _
  | _ :: r => whiskerLeftIso (𝟙_ C) (neutralUnitIso r) ≪≫ λ_ (𝟙_ C)

omit [Group G] [Preadditive C] [Linear k C] in
theorem neutralUnitIso_append : ∀ r r' : List (G × ι),
    (neutralRowAppendIso (fun _ => 𝟙_ C) r r').hom ≫
        ((neutralUnitIso r).hom ⊗ₘ (neutralUnitIso r').hom) ≫ (λ_ (𝟙_ C)).hom =
      (neutralUnitIso (r ++ r')).hom
  | [], r' => by
    have key : ∀ {A : C} (x : A ⟶ 𝟙_ C),
        (λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ x) ≫ (λ_ (𝟙_ C)).hom = x := fun x => by
      simp
    exact key (neutralUnitIso r').hom
  | a :: r, r' => by
    have key : ∀ {A B A' : C} (x : A' ⟶ A ⊗ B) (u : A ⟶ 𝟙_ C) (v : B ⟶ 𝟙_ C) (c : A' ⟶ 𝟙_ C),
        x ≫ (u ⊗ₘ v) ≫ (λ_ (𝟙_ C)).hom = c →
        (𝟙_ C ◁ x ≫ (α_ (𝟙_ C) A B).inv) ≫
            ((𝟙_ C ◁ u ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ v) ≫ (λ_ (𝟙_ C)).hom =
          𝟙_ C ◁ c ≫ (λ_ (𝟙_ C)).hom := by
      rintro A B A' x u v _ rfl
      monoidal
    exact key _ _ _ _ (neutralUnitIso_append r r')

omit [Preadditive C] [Linear k C] in
theorem neutralUnitIso_moveLabel (g : G) : ∀ r : List (G × ι),
    eqToHom (neutralRowObj_moveLabel (fun _ => 𝟙_ C) g r) ≫ (neutralUnitIso r).hom =
      (neutralUnitIso (r.map (moveLabel g))).hom
  | [] => Category.id_comp _
  | a :: r => by
    have key : ∀ {A B : C} (p : A = B) (u : B ⟶ 𝟙_ C) (v : A ⟶ 𝟙_ C), eqToHom p ≫ u = v →
        eqToHom (congrArg (𝟙_ C ⊗ ·) p) ≫ 𝟙_ C ◁ u ≫ (λ_ (𝟙_ C)).hom =
          𝟙_ C ◁ v ≫ (λ_ (𝟙_ C)).hom := by
      rintro A _ rfl u _ rfl
      simp
    exact key (neutralRowObj_moveLabel (fun _ => 𝟙_ C) g r) _ _ (neutralUnitIso_moveLabel g r)

omit [Group G] [Preadditive C] [Linear k C] in
/-- The renaming of labels keeps the identifications. -/
theorem neutralUnitIso_map {ι' : Type} (f : ι' → ι) : ∀ r : List (G × ι'),
    eqToHom (neutralRowObj_map (fun _ => 𝟙_ C) f r) ≫ (neutralUnitIso r).hom =
      (neutralUnitIso (r.map (Prod.map id f))).hom
  | [] => Category.id_comp _
  | a :: r => by
    have key : ∀ {A B : C} (p : A = B) (u : B ⟶ 𝟙_ C) (v : A ⟶ 𝟙_ C), eqToHom p ≫ u = v →
        eqToHom (congrArg (𝟙_ C ⊗ ·) p) ≫ 𝟙_ C ◁ u ≫ (λ_ (𝟙_ C)).hom =
          𝟙_ C ◁ v ≫ (λ_ (𝟙_ C)).hom := by
      rintro A _ rfl u _ rfl
      simp
    exact key (neutralRowObj_map (fun _ => 𝟙_ C) f r) _ _ (neutralUnitIso_map f r)

variable (S : BraidedGCrossed k G C) (d : ι → G)
  (h₀ : ∀ _ : ι, S.grading.component 1 (𝟙_ C))

theorem trivialBraiding_unit_unit (h : S.grading.component 1 (𝟙_ C)) :
    S.trivialBraiding (𝟙_ C) h (𝟙_ C) = Iso.refl _ := by
  refine Iso.ext ?_
  rw [trivialBraiding_unit_right, ← unitors_equal, Iso.hom_inv_id, Iso.refl_hom]

/-- A crossing of units is the identification. -/
theorem revCrossHom_unit : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    revCrossHom (fun _ => 𝟙_ C) S d h₀ i e r ≫ (neutralUnitIso (crossRow d i e r)).hom =
      (neutralUnitIso r).hom
  | 0, true, a :: b :: r => by
    have key : ∀ {A : C} (e : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) (x : 𝟙_ C ⊗ 𝟙_ C ⊗ A ⟶ 𝟙_ C),
        e = 𝟙 _ → ((α_ (𝟙_ C) (𝟙_ C) A).inv ≫ e ▷ A ≫ (α_ (𝟙_ C) (𝟙_ C) A).hom) ≫ x = x := by
      rintro A _ x rfl
      simp
    exact key _ _ (congrArg Iso.inv (trivialBraiding_unit_unit S (h₀ b.2)))
  | 0, false, a :: b :: r => by
    have key : ∀ {A : C} (e : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) (x : 𝟙_ C ⊗ 𝟙_ C ⊗ A ⟶ 𝟙_ C),
        e = 𝟙 _ → ((α_ (𝟙_ C) (𝟙_ C) A).inv ≫ e ▷ A ≫ (α_ (𝟙_ C) (𝟙_ C) A).hom) ≫ x = x := by
      rintro A _ x rfl
      simp
    exact key _ _ (congrArg Iso.hom (trivialBraiding_unit_unit S (h₀ a.2)))
  | _ + 1, _, [] => Category.id_comp _
  | i + 1, e, a :: r => by
    have key : ∀ {A B : C} (f : A ⟶ B) (u : B ⟶ 𝟙_ C) (v : A ⟶ 𝟙_ C), f ≫ u = v →
        𝟙_ C ◁ f ≫ 𝟙_ C ◁ u ≫ (λ_ (𝟙_ C)).hom = 𝟙_ C ◁ v ≫ (λ_ (𝟙_ C)).hom := by
      rintro A B f u _ rfl
      simp
    exact key _ _ _ (revCrossHom_unit i e r)
  | 0, true, [] => Category.id_comp _
  | 0, true, [_] => Category.id_comp _
  | 0, false, [] => Category.id_comp _
  | 0, false, [_] => Category.id_comp _

/-- A word on units is the identification. -/
theorem revWordHom_unit {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    revWordHom (fun _ => 𝟙_ C) S d h₀ w r ≫ (neutralUnitIso (wordRow d w r)).hom =
      (neutralUnitIso r).hom
  | [], _ => Category.id_comp _
  | a :: w, r => by
    simp only [revWordHom, wordRow, Category.assoc]
    exact (congrArg (revWordHom (fun _ => 𝟙_ C) S d h₀ w r ≫ ·)
      (revCrossHom_unit S d h₀ a.1.val a.2 _)).trans (revWordHom_unit w r)

variable {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)

omit [Preadditive C] [Linear k C] in
/-- A level of identifications is the identification. -/
theorem neutralLayerHom_unit : ∀ segs : List (Fin m ⊕ (G × ι)),
    neutralLayerHom (fun _ => 𝟙_ C) inputs outputs shift
        (fun c => (neutralUnitIso (inputs c)).hom ≫ (neutralUnitIso (outputs c)).inv) segs ≫
        (neutralUnitIso (layerBottom outputs shift segs)).hom =
      (neutralUnitIso (layerTop inputs shift segs)).hom
  | [] => Category.id_comp _
  | .inl c :: r => by
    simp only [neutralLayerHom, layerTop, layerBottom, ← neutralUnitIso_append, Category.assoc,
      Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, neutralLayerHom_unit r,
      ← neutralUnitIso_moveLabel, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]
  | .inr a :: r => by
    simp only [neutralLayerHom, layerTop, layerBottom, ← neutralUnitIso_append [a], Category.assoc,
      Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, neutralLayerHom_unit r,
      Category.id_comp]

variable [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The reversed invariant of a drawing of units is one. -/
theorem revTrace_unit (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) {V : ι → C}
    (hu : V = fun _ => 𝟙_ C) (hV : ∀ a, S.grading.component 1 (V a))
    (f : ∀ c, neutralRowObj V (inputs c) ⟶ neutralRowObj V (outputs c))
    (hf : ∀ c, f c = eqToHom (congrArg (neutralRowObj · (inputs c)) hu) ≫
      (neutralUnitIso (inputs c)).hom ≫ (neutralUnitIso (outputs c)).inv ≫
        eqToHom (congrArg (neutralRowObj · (outputs c)) hu).symm) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs) :
    revTrace V S d hV inputs outputs shift f w segs h = 1 := by
  subst hu
  obtain rfl : f = fun c => (neutralUnitIso (inputs c)).hom ≫ (neutralUnitIso (outputs c)).inv :=
    funext fun c => by simp [hf c]
  have e : ∀ {r r' : List (G × ι)} (p : r = r'),
      eqToHom (congrArg (neutralRowObj fun _ => 𝟙_ C) p) ≫ (neutralUnitIso r').hom =
        (neutralUnitIso r).hom := by
    rintro _ _ rfl
    simp
  have key : revWordHom (fun _ => 𝟙_ C) S d hV w (layerBottom outputs shift segs) ≫
      eqToHom (congrArg (neutralRowObj fun _ => 𝟙_ C) h) ≫
        neutralLayerHom (fun _ => 𝟙_ C) inputs outputs shift
          (fun c => (neutralUnitIso (inputs c)).hom ≫ (neutralUnitIso (outputs c)).inv) segs =
      𝟙 _ := by
    rw [← cancel_mono (neutralUnitIso (layerBottom outputs shift segs)).hom, Category.assoc,
      Category.assoc, neutralLayerHom_unit, e h, revWordHom_unit, Category.id_comp]
  rw [revTrace, key, ← scalarDim_eq_scalarTrace_id,
    scalarDim_eq_of_iso (k := k) (neutralUnitIso _)]
  exact PivotalCategoryB.scalarDim_unit k hunit

variable {X : Type v'} [TopologicalSpace X] {x : X} {S} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The second colouring by units. -/
def unitDecoration (P : Filling S φ) : NeutralDecoration P where
  colour _ := 𝟙_ C
  colour_mem _ := S.grading.unit_mem
  hom c := (neutralUnitIso (P.colouring.inputs c)).hom ≫
    (neutralUnitIso (P.colouring.outputs c)).inv

/-- **Without link components the reversed formula of the colouring by units is `D⁻¹`.** -/
theorem revValue_unitDecoration (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {P : Filling S φ} (Q : SurgeryPresentation P) (hQ : Q.components = 0) (D : k) {N : ℕ}
    (I : Fin N → C) (hI : ∀ i, S.grading.component 1 (I i)) :
    revValue Q (unitDecoration P) D I hI = D⁻¹ := by
  have : IsEmpty (Fin Q.components) := by rw [hQ]; infer_instance
  rw [revValue, Fintype.sum_unique]
  rw [revTrace_unit S _ _ _ _ hunit (funext fun a => match a with
    | .inl _ => rfl
    | .inr c => isEmptyElim c) _ _
    fun c => ?_]
  · simp [hQ]
  · have key : ∀ {A A' A'' B B' B'' : C} (p : A' = A) (p' : B' = B) (q : A' = A'') (q' : B' = B'')
        (u : A ≅ 𝟙_ C) (v : B ≅ 𝟙_ C) (u' : A'' ≅ 𝟙_ C) (v' : B'' ≅ 𝟙_ C),
        eqToHom p ≫ u.hom = eqToHom q ≫ u'.hom → eqToHom p' ≫ v.hom = eqToHom q' ≫ v'.hom →
        eqToHom p ≫ (u.hom ≫ v.inv) ≫ eqToHom p'.symm =
          eqToHom q ≫ u'.hom ≫ v'.inv ≫ eqToHom q'.symm := by
      rintro A _ _ B _ _ rfl rfl rfl rfl u v u' v' hu hv
      obtain rfl : u = u' := Iso.ext (by simpa using hu)
      obtain rfl : v = v' := Iso.ext (by simpa using hv)
      simp
    have hmap : ∀ {V : P.graph.Arc ⊕ Fin Q.components → C} (hv : V = fun _ => 𝟙_ C)
        (p : (fun a => V (Sum.inl a)) = (fun _ : P.graph.Arc => 𝟙_ C))
        (r : List (G × P.graph.Arc)),
        eqToHom ((neutralRowObj_map V Sum.inl r).trans (congrArg (neutralRowObj · r) p)) ≫
            (neutralUnitIso r).hom =
          eqToHom (congrArg (neutralRowObj · (r.map (Prod.map id Sum.inl))) hv) ≫
            (neutralUnitIso (r.map (Prod.map id Sum.inl))).hom := by
      rintro _ rfl p r
      exact (neutralUnitIso_map Sum.inl r).trans (Category.id_comp _).symm
    have hv : (Sum.elim (fun _ => 𝟙_ C) fun c => I ((default : Fin Q.components → Fin N) c) :
        P.graph.Arc ⊕ Fin Q.components → C) = fun _ => 𝟙_ C := funext fun a => match a with
      | .inl _ => rfl
      | .inr c => isEmptyElim c
    exact key (neutralRowObj_map (Sum.elim (unitDecoration P).colour _) Sum.inl _)
      (neutralRowObj_map (Sum.elim (unitDecoration P).colour _) Sum.inl _)
      (congrArg (neutralRowObj · _) hv) (congrArg (neutralRowObj · _) hv) _ _ _ _
      (hmap hv rfl _) (hmap hv rfl _)

end ShortProofs.SurgeryHQFT

end
