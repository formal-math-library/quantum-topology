import Canon.Lemmas.MainEquivalence.LinearFunctions.Products
import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiplication
import Canon.Lemmas.MainEquivalence.Reducible.LabelMaps

/-!
# Lifts of labels

Let `D` be pullback along a section `d` of a map `p`, and `q` pullback along `p`.  An object `N`
lifts to products of labels if `q N` is a product of labels and maps, through labels, to the product
of a lift of `N` along `D` and a power of a moving label `J`, such that the value over `d` is the
identity of `N`, for a function of `J` over `d`.

Products of objects that lift to products of labels lift to products of labels: the powers of `J`
are joined.

## Main definitions

* `SatakeTheory.MainEquivalence.movingPowerValue`: the value of a power of a label that moves.
* `SatakeTheory.MainEquivalence.HasLift`: lifts to products of labels.

## Main results

* `MainEquivalence.map_tensorμ_comp_vectorMul`: products of two vectors and two functions.
* `SatakeTheory.MainEquivalence.exists_map_comp_movingPowerValue`: powers of `J` are joined.
* `SatakeTheory.MainEquivalence.HasLift.unit`, `SatakeTheory.MainEquivalence.HasLift.tensor`,
  `SatakeTheory.MainEquivalence.HasLift.comp_iso`: lifts of products, and of isomorphic objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory MainEquivalence Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

namespace MainEquivalence

/-- **Products of two vectors and two functions**: the factors may be exchanged. -/
theorem map_tensorμ_comp_vectorMul {C D : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D}
    [F.Braided] {X X' Y Y' : C} {M M' : D} (a : F.obj X ⟶ M) (a' : F.obj X' ⟶ M')
    (b : F.obj Y ⟶ 𝟙_ D) (b' : F.obj Y' ⟶ 𝟙_ D) :
    F.map (tensorμ X Y X' Y') ≫ vectorMul F (δ F X X' ≫ (a ⊗ₘ a')) (functionMul F b b') =
      δ F _ _ ≫ (vectorMul F a b ⊗ₘ vectorMul F a' b') := by
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ F X Y X' Y'
  rw [← cancel_epi (μ F (X ⊗ Y) (X' ⊗ Y')), ← cancel_epi (μ F X Y ⊗ₘ μ F X' Y'), ← reassoc_of% h,
    vectorMul, functionMul, vectorMul, vectorMul, μ_δ_assoc, μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, μ_δ_assoc, μ_δ_assoc, μ_δ_assoc,
    μ_δ_assoc, ← tensorHom_comp_tensorHom, rightUnitor_monoidal, tensorμ_natural_assoc,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

end MainEquivalence

namespace SatakeTheory.MainEquivalence

section Values

variable {𝒟 𝒲 𝒞 𝒞₀ : Type*} [Category* 𝒟] [Category* 𝒲] [Category* 𝒞] [MonoidalCategory 𝒞]
  [Category* 𝒞₀] [MonoidalCategory 𝒞₀] {Ψ : 𝒟 ⥤ 𝒞} {C : 𝒲 ⥤ 𝒞} {D : 𝒞 ⥤ 𝒞₀} [D.Monoidal] {J : 𝒲}
  (γ : D.obj (C.obj J) ⟶ 𝟙_ 𝒞₀)

/-- The value of a power of a label that moves. -/
abbrev movingPowerValue (r : ℕ) : D.obj (labelProduct Ψ C (movingPower J r)) ⟶ 𝟙_ 𝒞₀ :=
  D.map (movingPowerIso Ψ C J r).hom ≫ functionPower D γ r

variable {γ}

/-- The value of the empty power. -/
theorem movingPowerValue_zero : movingPowerValue (Ψ := Ψ) γ 0 = η D :=
  (D.map_id _ =≫ _).trans ((Category.id_comp _).trans functionPower_zero)

/-- Values of powers are products. -/
theorem movingPowerValue_succ (r : ℕ) :
    movingPowerValue (Ψ := Ψ) γ (r + 1) = functionMul D γ (movingPowerValue (Ψ := Ψ) γ r) :=
  (_ ≫= functionPower_eq_functionMul r).trans (map_whiskerLeft_comp_functionMul _)

end Values

variable {𝒟 𝒲 𝒥 𝒞 𝒞₀ : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]
  [Category* 𝒞₀] [MonoidalCategory 𝒞₀] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal]
  {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲} (ι : e ⋙ Ψ ⟶ j ⋙ C)

section Maps

variable {ι} {s t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)} {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}

/-- Products of a label with a map of labels. -/
theorem IsLabelMap.whiskerLeft (r) (hf : IsLabelMap ι f) :
    IsLabelMap ι (s := .tensor r s) (t := .tensor r t) (labelProduct Ψ C r ◁ f) :=
  id_tensorHom (labelProduct Ψ C r) f ▸ .tensor (.id r) hf

/-- Products of a map of labels with a label. -/
theorem IsLabelMap.whiskerRight (hf : IsLabelMap ι f) (r) :
    IsLabelMap ι (s := .tensor s r) (t := .tensor t r) (f ▷ labelProduct Ψ C r) :=
  tensorHom_id f (labelProduct Ψ C r) ▸ .tensor hf (.id r)

/-- The exchange of two products of labels. -/
theorem IsLabelMap.exchange (r s r' s') :
    IsLabelMap ι (s := .tensor (.tensor r s) (.tensor r' s'))
      (t := .tensor (.tensor r r') (.tensor s s')) (tensorμ (labelProduct Ψ C r)
        (labelProduct Ψ C s) (labelProduct Ψ C r') (labelProduct Ψ C s')) :=
  .comp (.associator r s (.tensor r' s')) (.comp (.whiskerLeft r (.associator_inv s r' s'))
    (.comp (.whiskerLeft r (.whiskerRight (.braiding s r') s'))
      (.comp (.whiskerLeft r (.associator r' s s')) (.associator_inv r r' (.tensor s s')))))

end Maps

variable {D : 𝒞 ⥤ 𝒞₀} [D.Monoidal] {q : 𝒞₀ ⥤ 𝒞} (i : q ⋙ D ≅ 𝟭 𝒞₀) {J : 𝒲}
  (γ : D.obj (C.obj J) ⟶ 𝟙_ 𝒞₀)

/-- **Powers of a moving label are joined** by a map of labels, and their values are multiplied. -/
theorem exists_map_comp_movingPowerValue (r r' : ℕ) :
    ∃ f : labelProduct Ψ C (.tensor (movingPower J r) (movingPower J r')) ⟶
      labelProduct Ψ C (movingPower J (r' + r)), IsLabelMap ι f ∧
        D.map f ≫ movingPowerValue γ (r' + r) =
          functionMul D (movingPowerValue γ r) (movingPowerValue γ r') := by
  induction r with
  | zero =>
    refine ⟨(λ_ _).hom, .leftUnitor _, ?_⟩
    rw [movingPowerValue_zero]
    exact functionMul_η_left.symm
  | succ r ih =>
    obtain ⟨f, hf, h⟩ := ih
    have h' {X Y Z U : 𝒞} {a : D.obj X ⟶ 𝟙_ 𝒞₀} {b : D.obj Y ⟶ 𝟙_ 𝒞₀} {c : D.obj Z ⟶ 𝟙_ 𝒞₀}
        {u : D.obj U ⟶ 𝟙_ 𝒞₀} {f : Y ⊗ Z ⟶ U} (h : D.map f ≫ u = functionMul D b c) :
        D.map ((α_ X Y Z).hom ≫ X ◁ f) ≫ functionMul D a u =
          functionMul D (functionMul D a b) c := by
      rw [D.map_comp, Category.assoc, map_whiskerLeft_comp_functionMul, h,
        map_associator_comp_functionMul]
    refine ⟨(α_ _ _ _).hom ≫ _ ◁ f, .comp (.associator _ _ _) (.whiskerLeft _ hf), ?_⟩
    rw [movingPowerValue_succ]
    exact (_ ≫= movingPowerValue_succ _).trans (h' h)

/-- The object `N` **lifts to products of labels**, with the value `h` of the lift. -/
def HasLift {N : 𝒞₀} {t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)} (h : D.obj (labelProduct Ψ C t) ⟶ N) :
    Prop :=
  ∃ (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) (p : q.obj N ≅ labelProduct Ψ C s) (r : ℕ)
    (f : labelProduct Ψ C s ⟶ labelProduct Ψ C (.tensor t (movingPower J r))), IsLabelMap ι f ∧
      D.map (p.hom ≫ f) ≫ vectorMul D h (movingPowerValue γ r) = i.hom.app N

variable {ι i γ}

/-- **The unit lifts** to the empty product of labels. -/
theorem HasLift.unit [q.Monoidal] [NatTrans.IsMonoidal i.hom] :
    HasLift ι i γ (t := .unit) (η D) := by
  have h : vectorMul D (X := 𝟙_ 𝒞) (Y := 𝟙_ 𝒞) (η D) (movingPowerValue (Ψ := Ψ) γ 0) =
      D.map (λ_ _).hom ≫ η D := by
    rw [movingPowerValue_zero]
    exact vectorMul_eq_functionMul.trans functionMul_η_left
  have h₁ : D.map (η q) ≫ η D = i.hom.app (𝟙_ 𝒞₀) := by
    have h₂ : ε (q ⋙ D) ≫ i.hom.app (𝟙_ 𝒞₀) = ε (𝟭 𝒞₀) := NatTrans.IsMonoidal.unit
    rw [← cancel_epi (ε (q ⋙ D)), h₂]
    simp
  have h₂ : D.map (η q ≫ (λ_ (𝟙_ 𝒞)).inv) ≫ D.map (λ_ _).hom ≫ η D = i.hom.app (𝟙_ 𝒞₀) := by
    simp [← h₁]
  exact ⟨.unit, (εIso q).symm, 0, (λ_ _).inv, .leftUnitor_inv _, (_ ≫= h).trans h₂⟩

/-- **Isomorphic objects** have the same lifts. -/
theorem HasLift.comp_iso {N N' : 𝒞₀} {t : FreeMonoidalCategory (𝒟 ⊕ 𝒲)}
    {h : D.obj (labelProduct Ψ C t) ⟶ N} (H : HasLift ι i γ h) (a : N ≅ N') :
    HasLift ι i γ (h ≫ a.hom) := by
  obtain ⟨s, p, r, f, hf, h'⟩ := H
  have h₁ : D.map (q.map a.inv) ≫ i.hom.app N = i.hom.app N' ≫ a.inv := i.hom.naturality a.inv
  have h₂ {S X Y : 𝒞} {p : q.obj N ⟶ S} {f : S ⟶ X ⊗ Y} {h : D.obj X ⟶ N} {b : D.obj Y ⟶ 𝟙_ 𝒞₀}
      (h' : D.map (p ≫ f) ≫ vectorMul D h b = i.hom.app N) :
      D.map ((q.map a.inv ≫ p) ≫ f) ≫ vectorMul D (h ≫ a.hom) b = i.hom.app N' := by
    rw [← vectorMul_comp, Category.assoc, D.map_comp, Category.assoc, reassoc_of% h',
      reassoc_of% h₁, a.inv_hom_id, Category.comp_id]
  exact ⟨s, (q.mapIso a).symm ≪≫ p, r, f, hf, h₂ h'⟩

/-- **Products of lifts** are lifts of products. -/
theorem HasLift.tensor {𝒞₀ : Type*} [Category* 𝒞₀] [MonoidalCategory 𝒞₀] [BraidedCategory 𝒞₀]
    {D : 𝒞 ⥤ 𝒞₀} [D.Braided] {q : 𝒞₀ ⥤ 𝒞} {i : q ⋙ D ≅ 𝟭 𝒞₀} {γ : D.obj (C.obj J) ⟶ 𝟙_ 𝒞₀}
    [q.Monoidal] [NatTrans.IsMonoidal i.hom] {N N' : 𝒞₀} {t t' : FreeMonoidalCategory (𝒟 ⊕ 𝒲)}
    {h : D.obj (labelProduct Ψ C t) ⟶ N} {h' : D.obj (labelProduct Ψ C t') ⟶ N'}
    (H : HasLift ι i γ h) (H' : HasLift ι i γ h') :
    HasLift ι i γ (t := .tensor t t') (δ D _ _ ≫ (h ⊗ₘ h')) := by
  obtain ⟨s, p, r, f, hf, k⟩ := H
  obtain ⟨s', p', r', f', hf', k'⟩ := H'
  obtain ⟨g, hg, l⟩ := exists_map_comp_movingPowerValue ι γ r r'
  have h₁ : D.map (δ q N N') ≫ δ D _ _ ≫ (i.hom.app N ⊗ₘ i.hom.app N') = i.hom.app (N ⊗ N') := by
    have h₂ : μ (q ⋙ D) N N' ≫ i.hom.app (N ⊗ N') =
      (i.hom.app N ⊗ₘ i.hom.app N') ≫ μ (𝟭 𝒞₀) N N' := NatTrans.IsMonoidal.tensor N N'
    rw [← cancel_epi (μ (q ⋙ D) N N'), h₂]
    simp
  have h₂ {S S' X X' Y Y' Z : 𝒞} {p : q.obj N ⟶ S} {p' : q.obj N' ⟶ S'} {f : S ⟶ X ⊗ Y}
      {f' : S' ⟶ X' ⊗ Y'} {h : D.obj X ⟶ N} {h' : D.obj X' ⟶ N'} {b : D.obj Y ⟶ 𝟙_ 𝒞₀}
      {b' : D.obj Y' ⟶ 𝟙_ 𝒞₀} {c : D.obj Z ⟶ 𝟙_ 𝒞₀} {g : Y ⊗ Y' ⟶ Z}
      (l : D.map g ≫ c = functionMul D b b') (k : D.map (p ≫ f) ≫ vectorMul D h b = i.hom.app N)
      (k' : D.map (p' ≫ f') ≫ vectorMul D h' b' = i.hom.app N') :
      D.map ((δ q N N' ≫ (p ⊗ₘ p')) ≫ (f ⊗ₘ f') ≫ tensorμ X Y X' Y' ≫ (X ⊗ X') ◁ g) ≫
        vectorMul D (δ D _ _ ≫ (h ⊗ₘ h')) c = i.hom.app (N ⊗ N') := by
    rw [← h₁, ← k, ← k', ← tensorHom_comp_tensorHom, δ_natural_assoc, ← map_tensorμ_comp_vectorMul,
      ← l, ← map_whiskerLeft_comp_vectorMul]
    simp
  exact ⟨.tensor s s', (μIso q N N').symm ≪≫ (p ⊗ᵢ p'), r' + r, (f ⊗ₘ f') ≫ tensorμ _ _ _ _ ≫
    labelProduct Ψ C (.tensor t t') ◁ g, .comp (.tensor hf hf')
      (.comp (.exchange _ _ _ _) (.whiskerLeft (.tensor t t') hg)), h₂ l k k'⟩

end SatakeTheory.MainEquivalence

end
