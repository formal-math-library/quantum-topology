import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiples
import Canon.Lemmas.MainEquivalence.Reducible.LiftedLabels

/-!
# Moving labels that come together, and their values

Let `C` be an oplax monoidal functor of labels `W` and crystals `Q`, for example the integrals over
a curve of labels that move.  A label `W ⊗ J ^ s`, with a crystal `Q`, maps to the product of `W`
with `Q` and the `s`-th power of `J`, through maps of labels.

Let `D` be a monoidal functor, and let `D C` map to `G F`, where `F` is a monoidal functor of the
labels and `G` is oplax monoidal.  A vector `b : F W ⟶ N` gives a value of `C (W, Q)` in `G (N, Q)`,
and a function `g : F J ⟶ 𝟙` a value of `C (J, 𝟙)` in the unit.  The product of these values is the
value of the product of `b` and the power of `g`.

## Main definition

* `SatakeTheory.MainEquivalence.labelValue c b Q`: the value of a label, with a crystal, in a vector.

## Main results

* `SatakeTheory.MainEquivalence.map_join_comp_vectorMul`: the value of one join.
* `SatakeTheory.MainEquivalence.exists_isLabelMap_comp_vectorMul`: the values of powers.
* `SatakeTheory.MainEquivalence.HasLift.of_labelValue`: objects that lift to products of labels.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidRep MainEquivalence Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Values

variable {𝒲 𝒮 𝒳 𝒞 𝒞₀ : Type*} [Category* 𝒲] [Category* 𝒮] [Category* 𝒳] [Category* 𝒞]
  [Category* 𝒞₀] {C : 𝒲 × 𝒮 ⥤ 𝒞} {D : 𝒞 ⥤ 𝒞₀} {F : 𝒲 ⥤ 𝒳} {G : 𝒳 × 𝒮 ⥤ 𝒞₀}
  (c : C ⋙ D ⟶ F.prod (𝟭 𝒮) ⋙ G)

/-- **The value of a label** `W`, with a crystal `Q`, in a vector `b`. -/
def labelValue {W : 𝒲} {N : 𝒳} (b : F.obj W ⟶ N) (Q : 𝒮) : D.obj (C.obj (W, Q)) ⟶ G.obj (N, Q) :=
  c.app (W, Q) ≫ G.map (Prod.mkHom b (𝟙 Q))

/-- The values of isomorphisms are isomorphisms. -/
instance isIso_labelValue [IsIso c] {W : 𝒲} {N : 𝒳} (b : F.obj W ⟶ N) [IsIso b] (Q : 𝒮) :
    IsIso (labelValue c b Q) :=
  have : IsIso (Prod.mkHom b (𝟙 Q)) := ((asIso b).prod (Iso.refl Q)).isIso_hom
  inferInstanceAs (IsIso (c.app (W, Q) ≫ G.map (Prod.mkHom b (𝟙 Q))))

variable {c}

/-- Values are natural in the label. -/
theorem map_map_comp_labelValue {W W' : 𝒲} (u : W ⟶ W') {Q : 𝒮} {N : 𝒳} (b : F.obj W' ⟶ N) :
    D.map (C.map (Prod.mkHom u (𝟙 Q))) ≫ labelValue c b Q = labelValue c (F.map u ≫ b) Q := by
  have h : (F.prod (𝟭 𝒮)).map (Prod.mkHom u (𝟙 Q)) ≫ Prod.mkHom b (𝟙 Q) =
      Prod.mkHom (F.map u ≫ b) (𝟙 Q) := Prod.hom_ext rfl (Category.comp_id _)
  exact ((Category.assoc _ _ _).symm.trans (c.naturality (Prod.mkHom u (𝟙 Q)) =≫ _)).trans
    ((Category.assoc _ _ _).trans (_ ≫= ((G.map_comp _ _).symm.trans (congrArg G.map h))))

end Values

variable {𝒲 𝒮 𝒳 𝒞 𝒞₀ : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒮]
  [MonoidalCategory 𝒮] [Category* 𝒳] [MonoidalCategory 𝒳] [Category* 𝒞] [MonoidalCategory 𝒞]
  [Category* 𝒞₀] [MonoidalCategory 𝒞₀] {C : 𝒲 × 𝒮 ⥤ 𝒞} [C.OplaxMonoidal] {D : 𝒞 ⥤ 𝒞₀} [D.Monoidal]
  {F : 𝒲 ⥤ 𝒳} [F.Monoidal] {G : 𝒳 × 𝒮 ⥤ 𝒞₀} [G.OplaxMonoidal] {c : C ⋙ D ⟶ F.prod (𝟭 𝒮) ⋙ G}
  (hc : ∀ w w', δ (C ⋙ D) w w' ≫ (c.app w ⊗ₘ c.app w') =
    c.app (w ⊗ w') ≫ δ (F.prod (𝟭 𝒮) ⋙ G) w w')

include hc

/-- **The value of a join** of a label, with a crystal, and a label is the product of the values. -/
theorem map_join_comp_vectorMul {W J : 𝒲} {Q : 𝒮} {N : 𝒳} (b : F.obj W ⟶ N)
    (g : F.obj J ⟶ 𝟙_ 𝒳) :
    D.map (C.map (Prod.mkHom (𝟙 (W ⊗ J)) (ρ_ Q).inv) ≫ δ C (W, Q) (J, 𝟙_ 𝒮)) ≫
      vectorMul D (labelValue c b Q) (labelValue c g (𝟙_ 𝒮) ≫ η G) =
        labelValue c (vectorMul F b g) Q := by
  have h {A A' B : 𝒳 × 𝒮} (b : A ⟶ B) (g : A' ⟶ 𝟙_ (𝒳 × 𝒮)) :
      δ G A A' ≫ (G.map b ⊗ₘ (G.map g ≫ η G)) ≫ (ρ_ _).hom = G.map ((b ⊗ₘ g) ≫ (ρ_ B).hom) := by
    rw [G.map_comp, ← Functor.OplaxMonoidal.right_unitality_hom, ← δ_natural_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₁ := hc (W, Q) (J, 𝟙_ 𝒮)
  rw [comp_δ, comp_δ, Category.assoc] at h₁
  have h₂ : (F.prod (𝟭 𝒮)).map (Prod.mkHom (𝟙 (W ⊗ J)) (ρ_ Q).inv) ≫
      δ (F.prod (𝟭 𝒮)) (W, Q) (J, 𝟙_ 𝒮) ≫
        (Prod.mkHom b (𝟙 Q) ⊗ₘ Prod.mkHom g (𝟙 (𝟙_ 𝒮))) ≫ (ρ_ (N, Q)).hom =
          Prod.mkHom (vectorMul F b g) (𝟙 Q) := by
    ext
    · simp [vectorMul]
    · simp
  rw [vectorMul, labelValue, labelValue, D.map_comp, Category.assoc (c.app (J, 𝟙_ 𝒮)),
    ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, reassoc_of% h₁]
  exact (((Category.assoc _ _ _).symm.trans
    (c.naturality (Prod.mkHom (𝟙 (W ⊗ J)) (ρ_ Q).inv) =≫ _)).trans (Category.assoc _ _ _)).trans
      (congrArg (c.app (W ⊗ J, Q) ≫ ·) ((_ ≫= (_ ≫= h (Prod.mkHom b (𝟙 Q))
        (Prod.mkHom g (𝟙 (𝟙_ 𝒮))))).trans (((G.map_comp _ _).trans
          (_ ≫= G.map_comp _ _)).symm.trans (congrArg G.map h₂))))

variable {𝒟 𝒥 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒥] [BraidedCategory 𝒞]
  {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲 × 𝒮} (ι : e ⋙ Ψ ⟶ j ⋙ C)

/-- **Labels and powers of a moving label come together**, and the value of the product of a label
and a power is the product of the values. -/
theorem exists_isLabelMap_comp_vectorMul (J : 𝒲) (Q : 𝒮) (s : ℕ) (W : 𝒲) :
    ∃ f : C.obj (W ⊗ tensorPow J s, Q) ⟶ C.obj (W, Q) ⊗ labelProduct Ψ C (movingPower (J, 𝟙_ 𝒮) s),
      IsLabelMap ι (s := movingLabel (W ⊗ tensorPow J s, Q))
        (t := .tensor (movingLabel (W, Q)) (movingPower (J, 𝟙_ 𝒮) s)) f ∧
      ∀ {N : 𝒳} (b : F.obj W ⟶ N) (g : F.obj J ⟶ 𝟙_ 𝒳),
        D.map f ≫ vectorMul D (labelValue c b Q)
          (movingPowerValue (labelValue c g (𝟙_ 𝒮) ≫ η G) s) =
            labelValue c (vectorMul F b (functionPower F g s)) Q := by
  induction s generalizing W with
  | zero =>
    have h {N : 𝒳} (b : F.obj W ⟶ N) {γ₀ : D.obj (𝟙_ 𝒞) ⟶ 𝟙_ 𝒞₀} (hγ : γ₀ = η D)
        {g₀ : F.obj (𝟙_ 𝒲) ⟶ 𝟙_ 𝒳} (hg : g₀ = η F) :
        D.map (C.map (Prod.mkHom (ρ_ W).hom (𝟙 Q)) ≫ (ρ_ _).inv) ≫
          vectorMul D (labelValue c b Q) γ₀ = labelValue c (vectorMul F b g₀) Q := by
      rw [hγ, hg, vectorMul_η, vectorMul_η, ← D.map_comp_assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, map_map_comp_labelValue]
    refine ⟨C.map (Prod.mkHom (ρ_ W).hom (𝟙 Q)) ≫ (ρ_ _).inv, ?_, fun b g =>
      h b movingPowerValue_zero functionPower_zero⟩
    rw [← leftUnitor_inv_braiding]
    exact .comp (.moving _) (.comp (.leftUnitor_inv (movingLabel (W, Q)))
      (IsLabelMap.braiding (ι := ι) .unit (movingLabel (W, Q))))
  | succ s ih =>
    have h {T : 𝒲} {P : 𝒞} {f : C.obj ((W ⊗ J) ⊗ T, Q) ⟶ C.obj (W ⊗ J, Q) ⊗ P} {N : 𝒳}
        {b : F.obj W ⟶ N} {g : F.obj J ⟶ 𝟙_ 𝒳} {γ' : D.obj P ⟶ 𝟙_ 𝒞₀} {g' : F.obj T ⟶ 𝟙_ 𝒳}
        (h : D.map f ≫ vectorMul D (labelValue c (vectorMul F b g) Q) γ' =
          labelValue c (vectorMul F (vectorMul F b g) g') Q) :
        D.map (C.map (Prod.mkHom (α_ W J T).inv (𝟙 Q)) ≫ f ≫
          (C.map (Prod.mkHom (𝟙 (W ⊗ J)) (ρ_ Q).inv) ≫ δ C (W, Q) (J, 𝟙_ 𝒮)) ▷ P ≫
            (α_ _ _ _).hom) ≫ vectorMul D (labelValue c b Q)
              (functionMul D (labelValue c g (𝟙_ 𝒮) ≫ η G) γ') =
        labelValue c (vectorMul F b (functionMul F g g')) Q := by
      rw [D.map_comp, D.map_comp, D.map_comp, Category.assoc, Category.assoc, Category.assoc,
        map_associator_comp_vectorMul, map_whiskerRight_comp_vectorMul, map_join_comp_vectorMul hc,
        h, map_map_comp_labelValue, map_associator_inv_comp_vectorMul]
    obtain ⟨f, hf, h'⟩ := ih (W ⊗ J)
    refine ⟨C.map (Prod.mkHom (α_ W J (tensorPow J s)).inv (𝟙 Q)) ≫ f ≫
      (C.map (Prod.mkHom (𝟙 (W ⊗ J)) (ρ_ Q).inv) ≫ δ C (W, Q) (J, 𝟙_ 𝒮)) ▷ _ ≫ (α_ _ _ _).hom,
        .comp (.moving _) (.comp hf (.comp (s := .tensor (.tensor (movingLabel (W, Q))
          (movingLabel (J, 𝟙_ 𝒮))) (movingPower (J, 𝟙_ 𝒮) s)) (.whiskerRight (.comp
            (.moving (Prod.mkHom (𝟙 (W ⊗ J)) (ρ_ Q).inv)) (.join (W, Q) (J, 𝟙_ 𝒮))) _)
              (.associator (movingLabel (W, Q)) (movingLabel (J, 𝟙_ 𝒮)) _))), fun b g => ?_⟩
    rw [movingPowerValue_succ, functionPower_eq_functionMul]
    exact h (h' _ g)

/-- **An object lifts to products of labels** if it maps to the product of a label and a power, with
the identity as value. -/
theorem HasLift.of_labelValue {q : 𝒞₀ ⥤ 𝒞} {i : q ⋙ D ≅ 𝟭 𝒞₀} {J W W' : 𝒲} {Q : 𝒮} {N : 𝒳}
    {g : F.obj J ⟶ 𝟙_ 𝒳} {b : F.obj W' ⟶ N} {s : ℕ} (f : W ⟶ W' ⊗ tensorPow J s)
    (p : q.obj (G.obj (N, Q)) ≅ C.obj (W, Q))
    (h : D.map p.hom ≫ labelValue c (F.map f ≫ vectorMul F b (functionPower F g s)) Q =
      i.hom.app (G.obj (N, Q))) :
    HasLift ι i (labelValue c g (𝟙_ 𝒮) ≫ η G) (t := movingLabel (W', Q)) (labelValue c b Q) := by
  obtain ⟨f', hf', h'⟩ := exists_isLabelMap_comp_vectorMul hc ι J Q s W'
  refine ⟨movingLabel (W, Q), p, s, C.map (Prod.mkHom f (𝟙 Q)) ≫ f', .comp (.moving _) hf', ?_⟩
  have h₁ {A A' : 𝒞} {x : A ⟶ C.obj (W, Q)} {y : C.obj (W' ⊗ tensorPow J s, Q) ⟶ A'} {N' : 𝒞₀}
      {v : D.obj A' ⟶ N'} {z : D.obj (C.obj (W' ⊗ tensorPow J s, Q)) ⟶ N'} (h : D.map y ≫ v = z) :
      D.map (x ≫ C.map (Prod.mkHom f (𝟙 Q)) ≫ y) ≫ v =
        D.map x ≫ D.map (C.map (Prod.mkHom f (𝟙 Q))) ≫ z := by
    rw [D.map_comp, D.map_comp, Category.assoc, Category.assoc, h]
  exact (h₁ (h' b g)).trans ((_ ≫= map_map_comp_labelValue f _).trans h)

end SatakeTheory.MainEquivalence

end
