import Canon.Lemmas.MainEquivalence.Doubled.ImageMaps
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeMaps

/-!
# Maps to direct images of objects that lift to products of labels

Let `D` be pullback along a section of an affine map, with the direct image `R`, and let the
functions `A` on its source be given by a telescope of moving labels.  If an object `N` lifts to
products of labels along two retractions, then two functors that agree on products of labels agree
on the maps from the two pullbacks of `N` to `R N`.

## Main results

* `SatakeTheory.MainEquivalence.LabelTelescope.exists_agree_toImage`
-/

noncomputable section

universe w t v' v u' u

open CategoryTheory Limits MonoidalCategory MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- Squares for isomorphisms of the source and of the target. -/
private theorem map_comp_conj {𝒞 𝒰 : Type*} [Category* 𝒞] [Category* 𝒰] {G G' : 𝒞 ⥤ 𝒰}
    {S X Y Z : 𝒞} (p : X ≅ S) (k : Y ≅ Z) {u : S ⟶ Y} {g : X ⟶ Z} (hg : p.hom ≫ u ≫ k.hom = g)
    {φ : G.obj S ≅ G'.obj S} {θ : G.obj Y ≅ G'.obj Y} (h : G.map u ≫ θ.hom = φ.hom ≫ G'.map u) :
    G.map g ≫ ((G.mapIso k).symm ≪≫ θ ≪≫ G'.mapIso k).hom =
      (G.mapIso p ≪≫ φ ≪≫ (G'.mapIso p).symm).hom ≫ G'.map g := by
  subst hg
  simp [reassoc_of% h]

section Images

variable {𝒞 𝒞₀ : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒞₀] [MonoidalCategory 𝒞₀]
  {D : 𝒞 ⥤ 𝒞₀} [D.Monoidal] {P A : 𝒞} {β : D.obj A ⟶ 𝟙_ 𝒞₀} {R : 𝒞₀ ⥤ 𝒞} (a : D ⊣ R) {N : 𝒞₀}
  (n : D.obj P ≅ N)

/-- Products with the functions `A` are direct images. -/
private theorem isIso_homEquiv_vectorMul
    (hβ : ∀ X : 𝒞, Function.Bijective fun u : X ⟶ P ⊗ A => D.map u ≫ vectorMul D (𝟙 _) β) :
    IsIso (a.homEquiv _ _ (vectorMul D n.hom β)) := by
  refine isIso_of_yoneda_map_bijective _ fun X => ?_
  have h : (fun u : X ⟶ P ⊗ A => u ≫ a.homEquiv _ _ (vectorMul D n.hom β)) =
      a.homEquiv X N ∘ n.homToEquiv ∘ fun u => D.map u ≫ vectorMul D (𝟙 _) β := by
    ext u
    simp [← a.homEquiv_naturality_left, vectorMul_comp]
  rw [h]
  exact (a.homEquiv X N).bijective.comp (n.homToEquiv.bijective.comp (hβ X))

/-- The map of a lift to the direct image. -/
private theorem comp_homEquiv_vectorMul {q : 𝒞₀ ⥤ 𝒞} {i : q ⋙ D ≅ 𝟭 _} {S Y : 𝒞} {p : q.obj N ⟶ S}
    {f : S ⟶ P ⊗ Y} {b : D.obj Y ⟶ 𝟙_ 𝒞₀} {u : S ⟶ P ⊗ A}
    (hf : D.map (p ≫ f) ≫ vectorMul D n.hom b = i.hom.app N)
    (hu : D.map u ≫ vectorMul D (𝟙 _) β = D.map f ≫ vectorMul D (𝟙 _) b) :
    p ≫ u ≫ a.homEquiv _ _ (vectorMul D n.hom β) = toImage a i (𝟙 N) := by
  have h : D.map u ≫ vectorMul D n.hom β = D.map f ≫ vectorMul D n.hom b := by
    simpa [vectorMul_comp] using hu =≫ n.hom
  rw [toImage, ← hf, ← a.homEquiv_naturality_left, ← a.homEquiv_naturality_left, h]
  simp

end Images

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
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F'] {q₁ q₂ : 𝒞₀ ⥤ 𝒞}

/-- **Functors that agree on labels** agree on the maps to the direct image of an object that
lifts to products of labels in two ways. -/
theorem LabelTelescope.exists_agree_toImage [Q.Full] [IsIdempotentComplete 𝒯]
    [HasColimitsOfShape (Discrete ℕ) 𝒯] (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X))
    -- tensoring is exact
    (hQ : ∀ P : 𝒞, ∃ (t : 𝒯 ⥤ 𝒯) (_ : t.CommShift ℤ), t.IsTriangulated ∧
      PreservesColimitsOfShape (Discrete ℕ) t ∧
        PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) t ∧ Nonempty (Q ⋙ t ≅ tensorRight P ⋙ Q))
    (T : LabelTelescope.{w} (Ψ := Ψ) (J := e.obj J) (ι.app J) Q (Q.obj A))
    (hT : T.HasValues D β φ γ)
    -- maps to products with `A` are their values
    (hβ : ∀ P N : 𝒞, Function.Bijective fun u : N ⟶ P ⊗ A => D.map u ≫ vectorMul D (𝟙 _) β)
    (h : AgreeOnLabels ι (Q ⋙ F) (Q ⋙ F')) {R : 𝒞₀ ⥤ 𝒞} (a : D ⊣ R) (i₁ : q₁ ⋙ D ≅ 𝟭 _)
    (i₂ : q₂ ⋙ D ≅ 𝟭 _) {N : 𝒞₀} {t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)}
    (n : D.obj (labelProduct Ψ C t) ≅ N) (h₁ : HasLift ι i₁ γ n.hom) (h₂ : HasLift ι i₂ γ n.hom) :
    ∃ (Φ₁ : F.obj (Q.obj (q₁.obj N)) ≅ F'.obj (Q.obj (q₁.obj N)))
      (Φ₂ : F.obj (Q.obj (q₂.obj N)) ≅ F'.obj (Q.obj (q₂.obj N)))
      (Θ : F.obj (Q.obj (R.obj N)) ≅ F'.obj (Q.obj (R.obj N))),
      F.map (Q.map (toImage a i₁ (𝟙 N))) ≫ Θ.hom =
          Φ₁.hom ≫ F'.map (Q.map (toImage a i₁ (𝟙 N))) ∧
        F.map (Q.map (toImage a i₂ (𝟙 N))) ≫ Θ.hom =
          Φ₂.hom ≫ F'.map (Q.map (toImage a i₂ (𝟙 N))) := by
  obtain ⟨Φ, Θ, key⟩ := T.exists_agree_of_hasValues F F' h𝒯 hQ hT (fun P N => (hβ P N).1) h
  obtain ⟨s₁, p₁, r₁, f₁, hf₁, k₁⟩ := h₁
  obtain ⟨s₂, p₂, r₂, f₂, hf₂, k₂⟩ := h₂
  obtain ⟨u₁, hu₁⟩ := (hβ _ _).2 (D.map f₁ ≫ vectorMul D (𝟙 _) (movingPowerValue γ r₁))
  obtain ⟨u₂, hu₂⟩ := (hβ _ _).2 (D.map f₂ ≫ vectorMul D (𝟙 _) (movingPowerValue γ r₂))
  have := isIso_homEquiv_vectorMul a n (hβ _)
  let k := asIso (a.homEquiv _ _ (vectorMul D n.hom β))
  exact ⟨_, _, _,
    map_comp_conj (G := Q ⋙ F) (G' := Q ⋙ F') p₁ k (comp_homEquiv_vectorMul a n k₁ hu₁)
      (key hf₁ hu₁),
    map_comp_conj (G := Q ⋙ F) (G' := Q ⋙ F') p₂ k (comp_homEquiv_vectorMul a n k₂ hu₂)
      (key hf₂ hu₂)⟩

end SatakeTheory.MainEquivalence

end
