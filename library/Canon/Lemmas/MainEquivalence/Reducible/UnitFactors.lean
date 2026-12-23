import Canon.Lemmas.MainEquivalence.Reducible.JoinedTuples

/-!
# Products of arrows from products with the values of a functor

Let `H : ℬ ⥤ 𝒵` and `Φ : 𝒯 ⥤ 𝒵` be monoidal functors.  An arrow `A ⟶ Φ M` and arrows from products
`a j ⊗ H (b j) ⟶ Φ (c j)` have a product, a *word*, which is such an arrow too.  Words are natural,
and they restrict along maps of the functors: then two neighbouring factors may change places, a
factor may be split off, and the first factor may be split into two.

## Main definitions

* `SatakeTheory.MainEquivalence.withUnit`: an arrow from a product with the value at the unit.
* `SatakeTheory.MainEquivalence.restrictTimes`: restrictions of arrows from products.
* `SatakeTheory.MainEquivalence.timesWord`: words.

## Main results

* `SatakeTheory.MainEquivalence.timesWord_naturality`: words are natural.
* `SatakeTheory.MainEquivalence.isTensorUniversal_timesWord`: words of universal arrows are universal.
* `SatakeTheory.MainEquivalence.restrictTimes_timesWord_exchange`: neighbouring factors.
* `SatakeTheory.MainEquivalence.restrictTimes_timesWord_move`: a factor is split off.
* `SatakeTheory.MainEquivalence.restrictTimes_timesWord_join`: the first factor is split into two.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {ℬ 𝒵 𝒯 : Type*} [Category* ℬ] [Category* 𝒵] [Category* 𝒯] [MonoidalCategory ℬ]
  [MonoidalCategory 𝒵] [MonoidalCategory 𝒯] (H : ℬ ⥤ 𝒵)

/-- An arrow, from the product with the value at the unit. -/
def withUnit [H.OplaxMonoidal] {A N : 𝒵} (u : A ⟶ N) : A ⊗ H.obj (𝟙_ ℬ) ⟶ N :=
  (u ⊗ₘ η H) ≫ (ρ_ N).hom

variable {H} in
theorem withUnit_comp [H.OplaxMonoidal] {A N N' : 𝒵} (u : A ⟶ N) (v : N ⟶ N') :
    withUnit H (u ≫ v) = withUnit H u ≫ v := by
  rw [withUnit, withUnit, Category.assoc, ← rightUnitor_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

theorem whiskerRight_comp_withUnit [H.OplaxMonoidal] {A A' N : 𝒵} (p : A' ⟶ A) (u : A ⟶ N) :
    p ▷ _ ≫ withUnit H u = withUnit H (p ≫ u) := by
  rw [withUnit, withUnit, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

instance isIso_withUnit [H.Monoidal] {A N : 𝒵} (u : A ⟶ N) [IsIso u] : IsIso (withUnit H u) := by
  rw [withUnit]
  infer_instance

theorem id_tensorHom_map_ε_comp_withUnit [H.Monoidal] {A N : 𝒵} (u : A ⟶ N) :
    A ◁ ε H ≫ withUnit H u = (ρ_ A).hom ≫ u := by
  rw [withUnit, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Functor.Monoidal.ε_η, tensorHom_id, rightUnitor_naturality]

theorem withUnit_ε [H.Monoidal] {A N : 𝒵} (g : A ⊗ H.obj (𝟙_ ℬ) ⟶ N) :
    withUnit H ((ρ_ A).inv ≫ A ◁ ε H ≫ g) = g := by
  rw [← cancel_epi (A ◁ ε H), id_tensorHom_map_ε_comp_withUnit, Iso.hom_inv_id_assoc]

theorem μ_comp_map_leftUnitor_comp_η [H.Monoidal] :
    μ H (𝟙_ ℬ) (𝟙_ ℬ) ≫ H.map (λ_ (𝟙_ ℬ)).hom ≫ η H = (η H ⊗ₘ η H) ≫ (λ_ (𝟙_ 𝒵)).hom := by
  have h := Functor.LaxMonoidal.left_unitality H (𝟙_ ℬ)
  have h' := leftUnitor_naturality (η H)
  rw [h] at h'
  rw [← cancel_epi (ε H ▷ H.obj (𝟙_ ℬ)), ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Functor.Monoidal.ε_η, Category.id_comp, id_tensorHom, h', tensorHom_id]
  simp only [Category.assoc]

/-- Products with the values of a functor. -/
abbrev productsWith : 𝒵 × ℬ ⥤ 𝒵 := (𝟭 𝒵).prod H ⋙ tensor 𝒵

/-- **Products of arrows from products with the unit.** -/
theorem map_comp_joinArrows_withUnit [BraidedCategory 𝒵] [H.Monoidal] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal]
    {A₀ A A' : 𝒵} {c c' : 𝒯} (d : A₀ ⟶ A ⊗ A') (u : A ⟶ Φ.obj c) (u' : A' ⟶ Φ.obj c') :
    (productsWith H).map (Prod.mkHom d (λ_ (𝟙_ ℬ)).inv) ≫ joinArrows (F := productsWith H)
        (a := (A, 𝟙_ ℬ)) (a' := (A', 𝟙_ ℬ)) (withUnit H u) (withUnit H u') =
      withUnit H (d ≫ arrowMul Φ u u') := by
  let m : (A, 𝟙_ ℬ) ⊗ (A', 𝟙_ ℬ) ⟶ (A ⊗ A', 𝟙_ ℬ) := Prod.mkHom (𝟙 (A ⊗ A')) (λ_ (𝟙_ ℬ)).hom
  have h₁ : withUnit H (𝟙 A) ⊗ₘ withUnit H (𝟙 A') =
      (μ (productsWith H) (A, 𝟙_ ℬ) (A', 𝟙_ ℬ) ≫ (productsWith H).map m) ≫
        withUnit H (𝟙 (A ⊗ A')) := by
    have h₂ := μ_comp_map_leftUnitor_comp_η H
    have h₃ := tensorμ_natural (𝟙 A) (η H) (𝟙 A') (η H)
    have h₄ := rightUnitor_monoidal A A'
    have h₅ : μ (productsWith H) (A, 𝟙_ ℬ) (A', 𝟙_ ℬ) ≫ (productsWith H).map m =
        tensorμ A (H.obj (𝟙_ ℬ)) A' (H.obj (𝟙_ ℬ)) ≫
          (𝟙 (A ⊗ A') ⊗ₘ μ H (𝟙_ ℬ) (𝟙_ ℬ) ≫ H.map (λ_ (𝟙_ ℬ)).hom) := by
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (· ⊗ₘ _) (Category.comp_id _))
    rw [id_tensorHom_id] at h₃
    rw [h₅, withUnit, withUnit, withUnit, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.assoc, h₂, Category.comp_id, ← tensorHom_comp_tensorHom, h₄, reassoc_of% h₃,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₂ : arrowMul Φ (withUnit H u) (withUnit H u') =
      (withUnit H (𝟙 A) ⊗ₘ withUnit H (𝟙 A')) ≫ arrowMul Φ u u' := by
    rw [← comp_arrowMul, ← withUnit_comp, ← withUnit_comp, Category.id_comp, Category.id_comp]
  have h₃ : (productsWith H).map (Prod.mkHom d (λ_ (𝟙_ ℬ)).inv) ≫ (productsWith H).map m =
      d ▷ H.obj (𝟙_ ℬ) := by
    rw [← tensorHom_id, ← H.map_id, ← (λ_ (𝟙_ ℬ)).inv_hom_id, H.map_comp]
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg (· ⊗ₘ _) (Category.comp_id d))
  have h₄ : withUnit H (𝟙 (A ⊗ A')) ≫ arrowMul Φ u u' = withUnit H (arrowMul Φ u u') := by
    rw [← withUnit_comp, Category.id_comp]
  rw [joinArrows, h₂, h₁, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, h₄,
    ← Category.assoc, h₃, whiskerRight_comp_withUnit]

/-- Values at products, along a map of functors. -/
theorem δ_comp_arrowMul_app {𝒱 𝒬 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒬]
    [MonoidalCategory 𝒬] {P : 𝒱 ⥤ 𝒬} [P.Monoidal] {F : 𝒱 ⥤ 𝒵} [F.Monoidal] {r : 𝒵 ⥤ 𝒬}
    [r.LaxMonoidal] (i : P ⟶ F ⋙ r) [NatTrans.IsMonoidal i] (K K' : 𝒱) :
    δ P K K' ≫ arrowMul r (i.app K) (i.app K') = i.app (K ⊗ K') ≫ r.map (δ F K K') := by
  have h := NatTrans.IsMonoidal.tensor (τ := i) K K'
  rw [comp_μ] at h
  rw [← cancel_epi (μ P K K'), Functor.Monoidal.μ_δ_assoc, reassoc_of% h, ← r.map_comp,
    Functor.Monoidal.μ_δ, r.map_id, Category.comp_id, arrowMul]

/-- The unit of an adjunction at products. -/
theorem tensorHom_comp_joinArrows_unit [BraidedCategory 𝒵] [H.Monoidal] {𝒲 : Type*} [Category* 𝒲]
    [MonoidalCategory 𝒲] {P : 𝒲 ⥤ 𝒵} [P.Monoidal] {I : 𝒵 ⥤ 𝒯} {Φ : 𝒯 ⥤ 𝒵} [I.OplaxMonoidal]
    [Φ.LaxMonoidal] (adj : I ⊣ Φ) [adj.IsMonoidal] (w w' : 𝒲 × ℬ) :
    (δ P w.1 w'.1 ⊗ₘ H.map (𝟙 (w.2 ⊗ w'.2))) ≫ joinArrows (F := productsWith H) (Φ := Φ)
        (a := (P.obj w.1, w.2)) (a' := (P.obj w'.1, w'.2)) (c := I.obj _) (c' := I.obj _)
          (adj.unit.app (P.obj w.1 ⊗ H.obj w.2)) (adj.unit.app (P.obj w'.1 ⊗ H.obj w'.2)) =
      adj.unit.app (P.obj (w.1 ⊗ w'.1) ⊗ H.obj (w.2 ⊗ w'.2)) ≫
        Φ.map (δ (P.prod H ⋙ tensor 𝒵 ⋙ I) w w') := by
  have h := adj.unit_app_tensor_comp_map_δ (P.obj w.1 ⊗ H.obj w.2) (P.obj w'.1 ⊗ H.obj w'.2)
  have h₁ : (δ P w.1 w'.1 ⊗ₘ H.map (𝟙 (w.2 ⊗ w'.2))) ≫
      δ (productsWith H) (P.obj w.1, w.2) (P.obj w'.1, w'.2) = δ (P.prod H ⋙ tensor 𝒵) w w' := by
    rw [H.map_id]
    refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    exact congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _) (Category.id_comp _))
  have h₂ : δ (P.prod H ⋙ tensor 𝒵 ⋙ I) w w' =
      I.map (δ (P.prod H ⋙ tensor 𝒵) w w') ≫ δ I _ _ := by
    rw [comp_δ, comp_δ, comp_δ, I.map_comp, Category.assoc, Functor.comp_map]
    rfl
  have h₃ : adj.unit.app _ ≫ Φ.map (I.map (δ (P.prod H ⋙ tensor 𝒵) w w')) = _ :=
    (adj.unit.naturality (δ (P.prod H ⋙ tensor 𝒵) w w')).symm
  rw [joinArrows, ← Category.assoc, h₁, h₂, Φ.map_comp]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)).symm
  exact (congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm

section Restriction

variable {ℬ' 𝒵' : Type*} [Category* ℬ'] [Category* 𝒵'] [MonoidalCategory 𝒵'] {H : ℬ ⥤ 𝒵}
  {H' : ℬ' ⥤ 𝒵'} {t : 𝒵 ⥤ 𝒵'} [t.LaxMonoidal] {s : ℬ ⥤ ℬ'} {Φ : 𝒯 ⥤ 𝒵} {Φ' : 𝒯 ⥤ 𝒵'}

/-- Restrictions of products. -/
abbrev productsWithMap (j : s ⋙ H' ⟶ H ⋙ t) :
    t.prod s ⋙ productsWith H' ⟶ productsWith H ⋙ t :=
  exteriorMap (t.rightUnitor.hom ≫ t.leftUnitor.inv) j

/-- Restrictions of arrows from products. -/
abbrev restrictTimes (j : s ⋙ H' ⟶ H ⋙ t) (κ : Φ ⋙ t ⟶ Φ') {A : 𝒵} {P : ℬ} {M : 𝒯} {A' : 𝒵'}
    {P' : ℬ'} (p : A' ⟶ t.obj A) (p' : P' ⟶ s.obj P) (g : A ⊗ H.obj P ⟶ Φ.obj M) :
    A' ⊗ H'.obj P' ⟶ Φ'.obj M :=
  restrictValue (D := t.prod s) (F := productsWith H) (F' := productsWith H') (productsWithMap j) κ
    (a := (A, P)) (a' := (A', P')) (Prod.mkHom p p') g

omit [MonoidalCategory ℬ] [MonoidalCategory 𝒯] in
theorem restrictTimes_eq (j : s ⋙ H' ⟶ H ⋙ t) (κ : Φ ⋙ t ⟶ Φ') {A : 𝒵} {P : ℬ} {M : 𝒯} {A' : 𝒵'}
    {P' : ℬ'} (p : A' ⟶ t.obj A) (p' : P' ⟶ s.obj P) (g : A ⊗ H.obj P ⟶ Φ.obj M) :
    restrictTimes j κ p p' g = (p ⊗ₘ H'.map p' ≫ j.app P) ≫ μ t _ _ ≫ t.map g ≫ κ.app M := by
  refine (restrictValue_exteriorMap (G := 𝟭 𝒵) (G' := 𝟭 𝒵') _ j κ p p' g).trans ?_
  refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans
    (congrArg (fun q => (q ⊗ₘ _) ≫ _) ?_)
  exact (congrArg (p ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)

section Naturality

variable (j : s ⋙ H' ⟶ H ⋙ t) (κ : Φ ⋙ t ⟶ Φ') {A A₁ : 𝒵} {P P₁ : ℬ} {M M₁ : 𝒯} {A' A₁' : 𝒵'}
  {P' P₁' : ℬ'}

omit [MonoidalCategory ℬ] [MonoidalCategory 𝒯] in
theorem restrictTimes_comp_map (p : A' ⟶ t.obj A₁) (p' : P' ⟶ s.obj P₁) (f : A₁ ⟶ A) (e : P₁ ⟶ P)
    (g : A ⊗ H.obj P ⟶ Φ.obj M) : restrictTimes j κ (p ≫ t.map f) (p' ≫ s.map e) g =
      restrictTimes j κ p p' ((f ⊗ₘ H.map e) ≫ g) := by
  have h := j.naturality e
  rw [Functor.comp_map, Functor.comp_map] at h
  rw [restrictTimes_eq, restrictTimes_eq, H'.map_comp, Category.assoc, h, t.map_comp,
    Category.assoc, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc]

omit [MonoidalCategory ℬ] [MonoidalCategory 𝒯] in
theorem restrictTimes_comp (x : A₁' ⟶ A') (y : P₁' ⟶ P') (p : A' ⟶ t.obj A) (p' : P' ⟶ s.obj P)
    (g : A ⊗ H.obj P ⟶ Φ.obj M) : restrictTimes j κ (x ≫ p) (y ≫ p') g =
      (x ⊗ₘ H'.map y) ≫ restrictTimes j κ p p' g := by
  rw [restrictTimes_eq, restrictTimes_eq, tensorHom_comp_tensorHom_assoc, H'.map_comp,
    Category.assoc]

omit [MonoidalCategory ℬ] [MonoidalCategory 𝒯] in
theorem restrictTimes_map (p : A' ⟶ t.obj A) (p' : P' ⟶ s.obj P) (g : A ⊗ H.obj P ⟶ Φ.obj M)
    (m : M ⟶ M₁) : restrictTimes j κ p p' (g ≫ Φ.map m) =
      restrictTimes j κ p p' g ≫ Φ'.map m := by
  have h := κ.naturality m
  rw [Functor.comp_map] at h
  rw [restrictTimes_eq, restrictTimes_eq, t.map_comp, Category.assoc, h]
  simp only [Category.assoc]

end Naturality

variable [MonoidalCategory ℬ']

omit [MonoidalCategory 𝒯] in
/-- **Restrictions of arrows from products with the unit.** -/
theorem restrictTimes_withUnit [s.LaxMonoidal] [H.Monoidal] [H'.Monoidal] (j : s ⋙ H' ⟶ H ⋙ t)
    [NatTrans.IsMonoidal j] (κ : Φ ⋙ t ⟶ Φ') {A : 𝒵} {M : 𝒯} {A' : 𝒵'} (p : A' ⟶ t.obj A)
    (u : A ⟶ Φ.obj M) :
    restrictTimes j κ p (ε s) (withUnit H u) = withUnit H' (p ≫ t.map u ≫ κ.app M) := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := j)
  rw [comp_ε, comp_ε, Category.assoc] at h₁
  have h₂ : H'.map (ε s) ≫ j.app (𝟙_ ℬ) = η H' ≫ ε t ≫ t.map (ε H) := by
    rw [← h₁, Functor.Monoidal.η_ε_assoc]
  have h₃ : (𝟙 (t.obj A) ⊗ₘ ε t ≫ t.map (ε H)) ≫ μ t _ _ ≫ t.map (withUnit H u) =
      (ρ_ _).hom ≫ t.map u := by
    rw [id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      ← t.map_comp, id_tensorHom_map_ε_comp_withUnit, t.map_comp,
      Functor.LaxMonoidal.right_unitality t A, Category.assoc, Category.assoc]
  have h₅ : (p ⊗ₘ η H' ≫ ε t ≫ t.map (ε H)) = (p ⊗ₘ η H') ≫ (𝟙 _ ⊗ₘ ε t ≫ t.map (ε H)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [restrictTimes_eq, h₂, h₅, Category.assoc, reassoc_of% h₃, withUnit_comp, withUnit,
    Category.assoc]

/-- Restrictions of products of arrows. -/
theorem restrictTimes_joinArrows [BraidedCategory 𝒵] [SymmetricCategory 𝒵']
    {t : 𝒵 ⥤ 𝒵'} [t.Braided] [s.Monoidal] [H.Monoidal] [H'.Monoidal] [Φ.LaxMonoidal]
    [Φ'.LaxMonoidal] (j : s ⋙ H' ⟶ H ⋙ t) [NatTrans.IsMonoidal j] (κ : Φ ⋙ t ⟶ Φ')
    [NatTrans.IsMonoidal κ] {A A₁ : 𝒵} {P P₁ : ℬ} {M M₁ : 𝒯} {A' A₁' : 𝒵'} {P' P₁' : ℬ'}
    (p : A' ⟶ t.obj A) (p' : P' ⟶ s.obj P) (g : A ⊗ H.obj P ⟶ Φ.obj M) (q : A₁' ⟶ t.obj A₁)
    (q' : P₁' ⟶ s.obj P₁) (g₁ : A₁ ⊗ H.obj P₁ ⟶ Φ.obj M₁) :
    restrictTimes j κ (arrowMul t p q) (arrowMul s p' q')
        (joinArrows (F := productsWith H) (a := (A, P)) (a' := (A₁, P₁)) g g₁) =
      joinArrows (F := productsWith H') (a := (A', P')) (a' := (A₁', P₁'))
        (restrictTimes j κ p p' g) (restrictTimes j κ q q' g₁) :=
  restrictValue_joinArrows (D := t.prod s) (F := productsWith H) (F' := productsWith H')
    (productsWithMap j) κ (a₁ := (A, P)) (a₂ := (A₁, P₁)) (a₁' := (A', P')) (a₂' := (A₁', P₁'))
      (Prod.mkHom p p') (Prod.mkHom q q') g g₁

/-- Restrictions of an equation for a product of arrows. -/
theorem map_comp_joinArrows_restrictTimes [BraidedCategory 𝒵] [SymmetricCategory 𝒵'] {t : 𝒵 ⥤ 𝒵'}
    [t.Braided] [s.Monoidal] [H.Monoidal] [H'.Monoidal] [Φ.LaxMonoidal] [Φ'.LaxMonoidal]
    (j : s ⋙ H' ⟶ H ⋙ t) [NatTrans.IsMonoidal j] (κ : Φ ⋙ t ⟶ Φ') [NatTrans.IsMonoidal κ]
    {A A₁ A₂ : 𝒵} {P P₁ : ℬ} {M M₁ M₂ : 𝒯} {g : A ⊗ H.obj P ⟶ Φ.obj M}
    {g₁ : A₁ ⊗ H.obj P₁ ⟶ Φ.obj M₁} {g₂ : A₂ ⊗ H.obj (P ⊗ P₁) ⟶ Φ.obj M₂} {f : A₂ ⟶ A ⊗ A₁}
    {m : M₂ ⟶ M ⊗ M₁} (h : (f ⊗ₘ H.map (𝟙 (P ⊗ P₁))) ≫ joinArrows (F := productsWith H)
      (a := (A, P)) (a' := (A₁, P₁)) g g₁ = g₂ ≫ Φ.map m) {A' A₁' A₂' : 𝒵'} {q : A' ⟶ t.obj A}
    {q₁ : A₁' ⟶ t.obj A₁} {q₂ : A₂' ⟶ t.obj A₂} {d : A₂' ⟶ A' ⊗ A₁'}
    (hd : d ≫ arrowMul t q q₁ = q₂ ≫ t.map f) :
    (productsWith H').map (Prod.mkHom d (δ s P P₁)) ≫ joinArrows (F := productsWith H')
        (a := (A', s.obj P)) (a' := (A₁', s.obj P₁)) (restrictTimes j κ q (𝟙 _) g)
          (restrictTimes j κ q₁ (𝟙 _) g₁) =
      restrictTimes j κ q₂ (𝟙 _) g₂ ≫ Φ'.map m := by
  have h₁ : δ s P P₁ ≫ arrowMul s (𝟙 (s.obj P)) (𝟙 (s.obj P₁)) = 𝟙 _ ≫ s.map (𝟙 (P ⊗ P₁)) := by
    rw [arrowMul, id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ, s.map_id,
      Category.comp_id]
  refine (congrArg (_ ≫ ·) (restrictTimes_joinArrows j κ q (𝟙 _) g q₁ (𝟙 _) g₁).symm).trans ?_
  refine (restrictTimes_comp j κ d (δ s P P₁) (arrowMul t q q₁) (arrowMul s (𝟙 _) (𝟙 _))
    (joinArrows (F := productsWith H) (a := (A, P)) (a' := (A₁, P₁)) g g₁)).symm.trans ?_
  rw [hd, h₁, restrictTimes_comp_map, ← restrictTimes_map, ← h]

end Restriction

section Words

variable [BraidedCategory 𝒵] [H.Monoidal] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal]

/-- **Words**: the product of an arrow with a tuple of arrows from products. -/
def timesWord {A : 𝒵} {M : 𝒯} (u : A ⟶ Φ.obj M) {n : ℕ} {a : Fin n → 𝒵} {b : Fin n → ℬ}
    {c : Fin n → 𝒯} (g : ∀ j, a j ⊗ H.obj (b j) ⟶ Φ.obj (c j)) :
    (A ⊗ tensorTuple a) ⊗ H.obj (𝟙_ ℬ ⊗ tensorTuple b) ⟶ Φ.obj (M ⊗ tensorTuple c) :=
  joinArrows (F := productsWith H) (a := (A, 𝟙_ ℬ)) (a' := (tensorTuple a, tensorTuple b))
    (withUnit H u) (joinTuple (F := productsWith H) g)

/-- Words are natural. -/
theorem timesWord_naturality {A A' : 𝒵} {M M' : 𝒯} {u : A ⟶ Φ.obj M} {u' : A' ⟶ Φ.obj M'}
    {p : A' ⟶ A} {θ : M' ⟶ M} (h : p ≫ u = u' ≫ Φ.map θ) {n : ℕ} {a a' : Fin n → 𝒵}
    {b b' : Fin n → ℬ} {c c' : Fin n → 𝒯} {g : ∀ j, a j ⊗ H.obj (b j) ⟶ Φ.obj (c j)}
    {g' : ∀ j, a' j ⊗ H.obj (b' j) ⟶ Φ.obj (c' j)} {x : ∀ j, a' j ⟶ a j} {y : ∀ j, b' j ⟶ b j}
    {z : ∀ j, c' j ⟶ c j} (hg : ∀ j, (x j ⊗ₘ H.map (y j)) ≫ g j = g' j ≫ Φ.map (z j)) :
    ((p ⊗ₘ tensorTupleMap x) ⊗ₘ H.map (𝟙_ ℬ ◁ tensorTupleMap y)) ≫ timesWord H u g =
      timesWord H u' g' ≫ Φ.map (θ ⊗ₘ tensorTupleMap z) := by
  have h₁ : (productsWith H).map (Prod.mkHom p (𝟙 (𝟙_ ℬ))) ≫ withUnit H u =
      withUnit H u' ≫ Φ.map θ := by
    rw [← withUnit_comp, ← h, ← whiskerRight_comp_withUnit, ← tensorHom_id, ← H.map_id]
    rfl
  have h₂ := joinArrows_naturality (F := productsWith H) (a := (A, 𝟙_ ℬ)) (b := (A', 𝟙_ ℬ))
    (a' := (tensorTuple a, tensorTuple b)) (b' := (tensorTuple a', tensorTuple b')) h₁
      (joinTuple_naturality (F := productsWith H) hg)
  rw [← id_tensorHom]
  exact h₂

/-- **Words of universal arrows are universal.** -/
theorem isTensorUniversal_timesWord [BraidedCategory 𝒯] {Φ : 𝒯 ⥤ 𝒵} [Φ.Braided] {A : 𝒵} {M : 𝒯}
    (u : A ⟶ Φ.obj M) [IsIso u] {n : ℕ} {a : Fin n → 𝒵} {b : Fin n → ℬ} {c : Fin n → 𝒯}
    {g : ∀ j, a j ⊗ H.obj (b j) ⟶ Φ.obj (c j)} (hg : IsTensorUniversal Φ (tupleMap Φ g)) :
    IsTensorUniversal Φ (timesWord H u g) := by
  have h₁ : IsTensorUniversal Φ (joinTuple (F := productsWith H) g) := by
    obtain ⟨i, h⟩ := exists_joinTuple_eq (F := productsWith H) (Φ := Φ) g
    exact hg.of_iso i (Iso.refl _) (h.trans (by simp))
  refine (h₁.tensorLeft M).of_iso ((Functor.Monoidal.μIso (productsWith H) (A, 𝟙_ ℬ)
    (tensorTuple a, tensorTuple b)).symm ≪≫ (asIso (withUnit H u) ⊗ᵢ Iso.refl _)) (Iso.refl _) ?_
  have h₂ := comp_arrowMul (F := Φ) (a := 𝟙 _) (b := joinTuple (F := productsWith H) g)
    (withUnit H u) (𝟙 _)
  rw [Category.comp_id, Category.id_comp] at h₂
  rw [Iso.refl_hom, Φ.map_id, Category.comp_id]
  exact (congrArg (δ (productsWith H) _ _ ≫ ·) h₂).trans (Category.assoc _ _ _).symm

variable {ℬ' 𝒵' : Type*} [Category* ℬ'] [Category* 𝒵'] [MonoidalCategory ℬ'] [MonoidalCategory 𝒵']
  [SymmetricCategory 𝒵'] {H} {H' : ℬ' ⥤ 𝒵'} {t : 𝒵 ⥤ 𝒵'} [t.Braided] {s : ℬ ⥤ ℬ'} [s.Monoidal]
  {Φ' : 𝒯 ⥤ 𝒵'} {A : 𝒵} {M : 𝒯} {u : A ⟶ Φ.obj M} {A₁ : 𝒵'} {p : A₁ ⟶ t.obj A}
  {u₁ : A₁ ⟶ Φ'.obj M}

/-- **Two neighbouring factors of a word change places.** -/
theorem restrictTimes_timesWord_exchange [BraidedCategory 𝒯] [BraidedCategory ℬ'] [H'.Braided]
    [Φ'.LaxBraided] (j : s ⋙ H' ⟶ H ⋙ t) [NatTrans.IsMonoidal j] (κ : Φ ⋙ t ⟶ Φ')
    [NatTrans.IsMonoidal κ] (hp : p ≫ t.map u ≫ κ.app M = u₁) {n : ℕ} (i : Fin n)
    {a : Fin (n + 1) → 𝒵} {b : Fin (n + 1) → ℬ} {c : Fin (n + 1) → 𝒯}
    {g : ∀ r, a r ⊗ H.obj (b r) ⟶ Φ.obj (c (exchangeIndex i r))} {a' : Fin (n + 1) → 𝒵'}
    {b' : Fin (n + 1) → ℬ'} {g' : ∀ r, a' r ⊗ H'.obj (b' r) ⟶ Φ'.obj (c r)}
    {x : ∀ r, a' (exchangeIndex i r) ⟶ t.obj (a r)} {y : ∀ r, b' (exchangeIndex i r) ⟶ s.obj (b r)}
    (hg : ∀ r, restrictTimes j κ (x r) (y r) (g r) = g' (exchangeIndex i r)) :
    restrictTimes j κ (arrowMul t p (exchangeFactors i a' ≫ tupleMap t x))
        (arrowMul s (ε s) (exchangeFactors i b' ≫ tupleMap s y)) (timesWord H u g) =
      timesWord H' u₁ g' ≫ Φ'.map (M ◁ exchangeFactors i c) :=
  restrictValue_exchangeTuple (F := productsWith H) (F' := productsWith H') (productsWithMap j) κ
    (map_braiding_comp_δ (𝟭 𝒵') H') ((restrictTimes_withUnit j κ p u).trans (congrArg _ hp)) i hg

variable [H'.Monoidal] [Φ'.LaxMonoidal] (j : s ⋙ H' ⟶ H ⋙ t) [NatTrans.IsMonoidal j]
  (κ : Φ ⋙ t ⟶ Φ') [NatTrans.IsMonoidal κ] (hp : p ≫ t.map u ≫ κ.app M = u₁) {n : ℕ}

include hp

/-- **A factor is split off.** -/
theorem restrictTimes_timesWord_move {a : Fin (n + 1) → 𝒵} {b : Fin (n + 1) → ℬ}
    {c : Fin (n + 1) → 𝒯} {g : ∀ r, a r ⊗ H.obj (b r) ⟶ Φ.obj (c r)} {e : 𝟙_ ℬ ⟶ b 0}
    {v : a 0 ⟶ Φ.obj (c 0)} (hv : (𝟙 (a 0) ⊗ₘ H.map e) ≫ g 0 = withUnit H v) {A₂ : 𝒵'}
    {q : A₂ ⟶ t.obj (a 0)} {v₁ : A₂ ⟶ Φ'.obj (c 0)} (hq : q ≫ t.map v ≫ κ.app (c 0) = v₁)
    {a' : Fin n → 𝒵'} {b' : Fin n → ℬ'} {g' : ∀ r, a' r ⊗ H'.obj (b' r) ⟶ Φ'.obj (c r.succ)}
    {x : ∀ r, a' r ⟶ t.obj (a r.succ)} {y : ∀ r, b' r ⟶ s.obj (b r.succ)}
    (hg : ∀ r, restrictTimes j κ (x r) (y r) (g r.succ) = g' r) {A₀ : 𝒵'} {M₀ : 𝒯}
    {u₀ : A₀ ⟶ Φ'.obj M₀} {d : A₀ ⟶ A₁ ⊗ A₂} {m : M₀ ⟶ M ⊗ c 0}
    (h : d ≫ arrowMul Φ' u₁ v₁ = u₀ ≫ Φ'.map m) :
    restrictTimes j κ (d ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul t p (arrowMul t q (tupleMap t x)))
        ((λ_ (𝟙_ ℬ')).inv ▷ _ ≫ (α_ _ _ _).hom ≫
          arrowMul s (ε s) (arrowMul s (ε s ≫ s.map e) (tupleMap s y))) (timesWord H u g) =
      timesWord H' u₀ g' ≫ Φ'.map (m ▷ _ ≫ (α_ _ _ _).hom) := by
  have h₁ : restrictTimes j κ q (ε s ≫ s.map e) (g 0) = withUnit H' v₁ := by
    have h₂ := restrictTimes_comp_map j κ q (ε s) (𝟙 (a 0)) e (g 0)
    rwa [t.map_id, Category.comp_id, hv, restrictTimes_withUnit, hq] at h₂
  refine restrictValue_moveTuple (F := productsWith H) (F' := productsWith H') (productsWithMap j) κ
    ((restrictTimes_withUnit j κ p u).trans (congrArg _ hp)) h₁ hg ?_
  rw [map_comp_joinArrows_withUnit, h, withUnit_comp]

/-- **The first factor is split into two**, for words of pairs of labels in a relation `R`. -/
theorem restrictTimes_timesWord_join {𝒲 𝒬 : Type*} {R : 𝒲 → 𝒬 → Prop} {a : Fin (n + 2) → 𝒲 → 𝒵}
    {b : Fin (n + 2) → 𝒬 → ℬ} {c : 𝒬 → 𝒯}
    {g : ∀ r J v, R J v → (a r J ⊗ H.obj (b r v) ⟶ Φ.obj (c v))} {a' : Fin (n + 1) → 𝒲 → 𝒵'}
    {b' : Fin (n + 1) → 𝒬 → ℬ'} {g' : ∀ r J v, R J v → (a' r J ⊗ H'.obj (b' r v) ⟶ Φ'.obj (c v))}
    {L₀ J₀ : 𝒲} {L : Fin (n + 1) → 𝒲} {W₀ V₀ : 𝒬} {W : Fin (n + 1) → 𝒬}
    (hL : ∀ r, R ((Fin.cons L₀ L : Fin (n + 2) → 𝒲) r) ((Fin.cons W₀ W : Fin (n + 2) → 𝒬) r))
    (hJ : ∀ r, R ((Fin.cons J₀ fun r => L r.succ : Fin (n + 1) → 𝒲) r)
      ((Fin.cons V₀ fun r => W r.succ : Fin (n + 1) → 𝒬) r))
    {q : a' 0 L₀ ⟶ t.obj (a 0 L₀)} {q' : b' 0 W₀ ⟶ s.obj (b 0 W₀)}
    (hq : restrictTimes j κ q q' (g 0 L₀ W₀ (hL 0)) = g' 0 L₀ W₀ (hL 0))
    {x : ∀ r, a' r (L r) ⟶ t.obj (a r.succ (L r))} {y : ∀ r, b' r (W r) ⟶ s.obj (b r.succ (W r))}
    (hg : ∀ r, restrictTimes j κ (x r) (y r) (g r.succ (L r) (W r) (hL r.succ)) =
      g' r (L r) (W r) (hL r.succ)) {d : a' 0 J₀ ⟶ a' 0 L₀ ⊗ a' 0 (L 0)}
    {d' : b' 0 V₀ ⟶ b' 0 W₀ ⊗ b' 0 (W 0)} {m : c V₀ ⟶ c W₀ ⊗ c (W 0)}
    (h : (productsWith H').map (Prod.mkHom d d') ≫ joinArrows (F := productsWith H')
      (a := (a' 0 L₀, b' 0 W₀)) (a' := (a' 0 (L 0), b' 0 (W 0))) (g' 0 L₀ W₀ (hL 0))
        (g' 0 (L 0) (W 0) (hL 1)) = g' 0 J₀ V₀ (hJ 0) ≫ Φ'.map m) :
    restrictTimes j κ
        (arrowMul t p (d ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul t q (tupleMap t x)))
        (arrowMul s (ε s) (d' ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul s q' (tupleMap s y)))
        (timesWord H u fun r => g r _ _ (hL r)) =
      timesWord H' u₁ (fun r => g' r _ _ (hJ r)) ≫ Φ'.map (M ◁ (m ▷ _ ≫ (α_ _ _ _).hom)) :=
  restrictValue_splitTuple (F := productsWith H) (F' := productsWith H') (productsWithMap j) κ
    ((restrictTimes_withUnit j κ p u).trans (congrArg _ hp))
    (c := fun r => c ((Fin.cons W₀ W : Fin (n + 2) → 𝒬) r)) (f := fun r => g r _ _ (hL r)) hq
    (f' := fun r => g' r (L r) (W r) (hL r.succ)) hg h

end Words

end SatakeTheory.MainEquivalence

end
