import Canon.Lemmas.MainEquivalence.Reducible.LiftedLabels
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeProducts
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeValues

/-!
# Maps from products of labels to functions

Let `D : 𝒞 ⥤ 𝒞₀` be a monoidal functor, for example pullback of sheaves along an affine map, and `A`
the functions on its source, given by a telescope of products of labels with powers of a moving
label.  A map from a product of labels to a product with `A` is determined by its value under `D`.
If a map of labels and a power of the moving label have the same value, then two functors that agree
on products of labels agree on the map.

## Main results

* `SatakeTheory.MainEquivalence.LabelTelescope.exists_agree_of_hasValues`
-/

noncomputable section

universe w t v' v u' u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- Squares for an isomorphism of the target. -/
private theorem map_comp_mapIso {𝒞 𝒰 : Type*} [Category* 𝒞] [Category* 𝒰] {G G' : 𝒞 ⥤ 𝒰}
    {S X Y Z : 𝒞} {u : S ⟶ X} (b : X ≅ Y) {g : S ⟶ Z} {r : Z ⟶ Y} (h : u ≫ b.hom = g ≫ r)
    {φ : G.obj S ⟶ G'.obj S} {ψ : G.obj Z ⟶ G'.obj Z} {θ : G.obj Y ≅ G'.obj Y}
    (hg : G.map g ≫ ψ = φ ≫ G'.map g) (hr : G.map r ≫ θ.hom = ψ ≫ G'.map r) :
    G.map u ≫ (G.mapIso b ≪≫ θ ≪≫ (G'.mapIso b).symm).hom = φ ≫ G'.map u := by
  have h₁ : G.map u ≫ G.map b.hom ≫ θ.hom = φ ≫ G'.map u ≫ G'.map b.hom := by
    rw [← G.map_comp_assoc, ← G'.map_comp, h, G.map_comp_assoc, hr, reassoc_of% hg, G'.map_comp]
  simp [reassoc_of% h₁, ← G'.map_comp]

section Values

variable {𝒟 𝒞 𝒞₀ : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒞] [MonoidalCategory 𝒞]
  [Category* 𝒞₀] [MonoidalCategory 𝒞₀] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {D : 𝒞 ⥤ 𝒞₀} [D.Monoidal] {A B : 𝒞}
  {β : D.obj A ⟶ 𝟙_ 𝒞₀} {b : D.obj B ⟶ 𝟙_ 𝒞₀}

/-- The value of a product with a label that is the unit. -/
private theorem map_unit_comp {K : 𝒟} (i : K ≅ 𝟙_ 𝒟) {r : Ψ.obj K ⊗ B ⟶ A}
    (h : D.map r ≫ β = functionMul D ((Ψ ⋙ D).map i.hom ≫ η (Ψ ⋙ D)) b) :
    D.map (((λ_ B).inv ≫ (ε Ψ ≫ Ψ.map i.inv) ▷ B) ≫ r) ≫ β = b := by
  have h₁ : D.map (ε Ψ ≫ Ψ.map i.inv) ≫ (Ψ ⋙ D).map i.hom ≫ η (Ψ ⋙ D) = η D := by
    rw [Functor.comp_map, ← D.map_comp_assoc, Category.assoc, ← Ψ.map_comp, i.inv_hom_id, Ψ.map_id,
      Category.comp_id, comp_η, ← D.map_comp_assoc, Functor.Monoidal.ε_η, D.map_id,
      Category.id_comp]
  rw [D.map_comp, D.map_comp, Category.assoc, Category.assoc, h, map_whiskerRight_comp_functionMul,
    h₁, functionMul_η_left, ← D.map_comp_assoc, Iso.inv_hom_id, D.map_id, Category.id_comp]

/-- A map to a product with `A` is determined by its value. -/
private theorem comp_braiding_eq [BraidedCategory 𝒞] {S P L : 𝒞} {f : S ⟶ P ⊗ B} {u : S ⟶ P ⊗ A}
    {m : B ⟶ L ⊗ B} {q : L ⊗ B ⟶ A}
    (hβ : Function.Injective fun u : S ⟶ P ⊗ A => D.map u ≫ vectorMul D (𝟙 _) β)
    (hq : D.map (m ≫ q) ≫ β = b)
    (hu : D.map u ≫ vectorMul D (𝟙 _) β = D.map f ≫ vectorMul D (𝟙 _) b) :
    u ≫ (β_ P A).hom = (f ≫ (β_ P B).hom ≫ m ▷ P) ≫ q ▷ P := by
  obtain rfl : u = f ≫ P ◁ (m ≫ q) := hβ (by
    dsimp only
    rw [hu, D.map_comp, Category.assoc, map_whiskerLeft_comp_vectorMul, hq])
  rw [Category.assoc, BraidedCategory.braiding_naturality_right, comp_whiskerRight, Category.assoc,
    Category.assoc]

end Values

variable {𝒟 𝒲 𝒥 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲] [MonoidalCategory 𝒲]
  [Category* 𝒥] {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  {𝒞₀ : Type*} [Category* 𝒞₀] [MonoidalCategory 𝒞₀] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞}
  [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲} {ι : e ⋙ Ψ ⟶ j ⋙ C} {J : 𝒥} {D : 𝒞 ⥤ 𝒞₀} [D.Monoidal]
  {γ : D.obj (C.obj (j.obj J)) ⟶ 𝟙_ 𝒞₀} {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯]
  [HasZeroObject 𝒯] [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯]
  [HasCoproducts.{w} 𝒯] {Q : 𝒞 ⥤ 𝒯} {A : 𝒞} {β : D.obj A ⟶ 𝟙_ 𝒞₀} {l : 𝒟}
  {φ : (Ψ ⋙ D).obj l ⟶ 𝟙_ 𝒞₀} (F F' : 𝒯 ⥤ AddCommGrpCat.{t}) [F.IsHomological] [F'.IsHomological]
  [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesColimitsOfShape (Discrete ℕ) F']
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F']

/-- **Functors that agree on labels** agree on the maps of products of labels to the functions `A`
that are given by moving labels. -/
theorem LabelTelescope.exists_agree_of_hasValues [Q.Full] [IsIdempotentComplete 𝒯]
    [HasColimitsOfShape (Discrete ℕ) 𝒯] (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X))
    -- tensoring is exact
    (hQ : ∀ P : 𝒞, ∃ (t : 𝒯 ⥤ 𝒯) (_ : t.CommShift ℤ), t.IsTriangulated ∧
      PreservesColimitsOfShape (Discrete ℕ) t ∧
        PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) t ∧ Nonempty (Q ⋙ t ≅ tensorRight P ⋙ Q))
    (T : LabelTelescope.{w} (Ψ := Ψ) (J := e.obj J) (ι.app J) Q (Q.obj A))
    (hT : T.HasValues D β φ γ)
    -- maps to products with `A` have values
    (hβ : ∀ P N : 𝒞, Function.Injective fun u : N ⟶ P ⊗ A => D.map u ≫ vectorMul D (𝟙 _) β)
    (h : AgreeOnLabels ι (Q ⋙ F) (Q ⋙ F')) :
    ∃ (Φ : ∀ s, F.obj (Q.obj (labelProduct Ψ C s)) ≅ F'.obj (Q.obj (labelProduct Ψ C s)))
      (Θ : ∀ s, F.obj (Q.obj (labelProduct Ψ C s ⊗ A)) ≅ F'.obj (Q.obj (labelProduct Ψ C s ⊗ A))),
      ∀ {s t r} {f : labelProduct Ψ C s ⟶ labelProduct Ψ C (.tensor t (movingPower (j.obj J) r))}
        {u : labelProduct Ψ C s ⟶ labelProduct Ψ C t ⊗ A}, IsLabelMap ι f →
        D.map u ≫ vectorMul D (𝟙 _) β = D.map f ≫ vectorMul D (𝟙 _) (movingPowerValue γ r) →
          F.map (Q.map u) ≫ (Θ t).hom = (Φ s).hom ≫ F'.map (Q.map u) := by
  obtain ⟨Φ, Θ, h₁, h₂⟩ := T.exists_agree F F' h𝒯 hQ h
  obtain ⟨i, hi⟩ := hT
  refine ⟨Φ, fun s => (Q ⋙ F).mapIso (β_ _ _) ≪≫ Θ s ≪≫ ((Q ⋙ F').mapIso (β_ _ _)).symm,
    fun {s t r f u} hf hu => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hi 0 r
  let R : FreeMonoidalCategory (𝒟 ⊕ 𝒲) := movingPower (j.obj J) r
  let q := Ψ.obj (T.label 0) ◁ (movingPowerIso Ψ C (j.obj J) r).hom ≫ p
  have hm : IsLabelMap ι (s := R) (t := .tensor (fixedLabel (T.label 0)) R)
      ((λ_ (labelProduct Ψ C R)).inv ≫ (ε Ψ ≫ Ψ.map (i 0).inv) ▷ labelProduct Ψ C R) :=
    .comp (.leftUnitor_inv _) (.whiskerRight (.comp .unit (.fixed _)) _)
  have hq := map_unit_comp (r := q) (β := β) (b := movingPowerValue γ r) (i 0)
    ((D.map_comp_assoc _ _ _).trans ((_ ≫= hp').trans
      ((map_whiskerLeft_comp_functionMul _).trans (by rw [functionPower_zero]; rfl))))
  exact map_comp_mapIso (G := Q ⋙ F) (G' := Q ⋙ F') (β_ _ _) (comp_braiding_eq (hβ _ _) hq hu)
    (h₁ (.comp hf (.comp (.braiding t R) (.whiskerRight hm t)))).1 (h₂ 0 r t q (by
      rw [← hp, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]))

end SatakeTheory.MainEquivalence

end
