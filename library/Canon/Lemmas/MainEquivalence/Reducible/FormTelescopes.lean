import Canon.Lemmas.MainEquivalence.Reducible.ExteriorForms

/-!
# Telescopes of direct images of exterior products, with forms

Let the functions `S` on a space `B` over `C` be a telescope of products of `M` with values of
exterior products.  Then direct images from `B` are telescopes of products of direct images with
these values.  If the maps from the terms of the first telescope restrict to products of forms on a
smaller space, then the maps from the terms of the second one restrict to contractions with these
forms.

## Main results

* `MainEquivalence.exists_telescope_of_forms`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Pretriangulated Triangulated.CompactThick

namespace MainEquivalence

variable {A B C D T W D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* B] [MonoidalCategory B] [BraidedCategory B] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Category* D] [MonoidalCategory D] [Category* T] [MonoidalCategory T]
  [Category* W] [MonoidalCategory W] [BraidedCategory W] [Category* D'] [MonoidalCategory D']
  [Category* T'] [MonoidalCategory T'] {E : A ⥤ C} [E.Braided] {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C}
  [G.Monoidal] {F' : D' ⥤ A} [F'.Monoidal] {G' : T' ⥤ A} [G'.Monoidal] {d : D' ⥤ D} [d.Monoidal]
  {t : T' ⥤ T} [t.Monoidal] (ω : F' ⋙ E ≅ d ⋙ F) [NatTrans.IsMonoidal ω.hom] (θ : G' ⋙ E ≅ t ⋙ G)
  [NatTrans.IsMonoidal θ.hom] {P : C ⥤ D} (aP : F ⊣ P) [∀ Y X, IsIso (aP.projectionMapRight Y X)]
  {r : T ⥤ W} [r.Monoidal] {q : D ⥤ W} [q.Monoidal] {R : W ⥤ D} (aR : q ⊣ R) {I : C ⥤ B} [I.Braided]
  {s : B ⥤ W} [s.Braided] {r₁ : T ⥤ B} [r₁.Monoidal] (ρ : G ⋙ I ≅ r₁) (ρ' : r₁ ⋙ s ≅ r)
  {q₁ : D ⥤ B} [q₁.Monoidal] (κ : F ⋙ I ≅ q₁) (κ' : q₁ ⋙ s ≅ q) [NatTrans.IsMonoidal ρ.hom]
  [NatTrans.IsMonoidal ρ'.hom] [NatTrans.IsMonoidal κ.hom] [NatTrans.IsMonoidal κ'.hom] {Q : B ⥤ D}
  (aQ : q₁ ⊣ Q) [Preadditive C] [HasCoproducts.{u} C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasCoproducts.{u} D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Direct images of exterior products as telescopes**, with forms. -/
theorem exists_telescope_of_forms {M S : C} {γ : I.obj S ⟶ 𝟙_ _} {χ : ℕ → T'}
    (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (i : 𝟙_ _ ≅ χ 0) {v : ℕ → D'} (π : ∀ n, v 1 ⊗ v n ⟶ v (n + 1))
    (u : M ⟶ M ⊗ E.obj (G'.obj (χ 1) ⊗ F'.obj (v 1))) {a : _ ⟶ S} {b : S ⟶ _}
    (hS : Triangle.mk (telescopeMap.{u} (fun n => M ⊗ E.obj (G'.obj (χ n) ⊗ F'.obj (v n))) fun n =>
      u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ (μ E _ _ ≫ E.map (exteriorMul G' F' (p n).hom (π n)))) a b ∈
        distTriang C)
    -- the forms
    {ψ : (I ⋙ s).obj M ⟶ 𝟙_ W} {f : ∀ n, r.obj (t.obj (χ n)) ⊗ q.obj (d.obj (v n)) ⟶ 𝟙_ W}
    (hf : ∀ n : ℕ, s.map (I.map (Sigma.ι (fun n : ULift.{u} ℕ =>
        M ⊗ E.obj (G'.obj (χ n.down) ⊗ F'.obj (v n.down))) ⟨n⟩ ≫ a) ≫ γ) ≫ η s =
      unitMap (I ⋙ s) ψ _ ≫ (I ⋙ s).map (exteriorIso ω θ (χ n) (v n)).hom ≫
        (boxIso (compositeIso ρ ρ') (compositeIso κ κ') _ _).hom ≫ f n)
    {K : ℕ → T} (c : ∀ n, t.obj (χ 1) ⊗ K n ≅ K (n + 1)) (Y : D)
    [(tensorRight (G.obj (K 0) ⊗ F.obj Y) ⋙ P).CommShift ℤ]
    [(tensorRight (G.obj (K 0) ⊗ F.obj Y) ⋙ P).IsTriangulated]
    [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (tensorRight (G.obj (K 0) ⊗ F.obj Y) ⋙ P)]
    [IsIso (directImageArrow κ aP aQ (unitMap I γ (G.obj (K 0) ⊗ F.obj Y)))] :
    ∃ (y : _ ⟶ Q.obj (r₁.obj (K 0) ⊗ q₁.obj Y)) (b : _),
      Triangle.mk (telescopeMap.{u} (fun n => P.obj (M ⊗ G.obj (K n)) ⊗ d.obj (v n) ⊗ Y) fun n =>
        imageStep G (u ≫ M ◁ (exteriorIso ω θ (χ 1) (v 1)).hom) (c n).hom aP ▷ _ ≫
          (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (μ d _ _ ≫ d.map (π n)) ▷ Y)) y b ∈ distTriang D ∧
      ∀ {N : W} (φ : r.obj (K 0) ⊗ q.obj Y ⟶ N) (n : ℕ),
        Sigma.ι (fun n : ULift.{u} ℕ => P.obj (M ⊗ G.obj (K n.down)) ⊗ d.obj (v n.down) ⊗ Y) ⟨n⟩ ≫
            y ≫ directImageArrow κ' aQ aR ((boxIso ρ' κ' (K 0) Y).hom ≫ φ) =
          aR.homEquiv _ _ (δ q _ _ ≫ (imageCounit ψ aP (compositeIso κ κ')
            (compositeIso ρ ρ')).app (K n) ▷ _ ≫
              contraction r q (chainIso t p i c n).hom (f n) Y ≫ φ) := by
  obtain ⟨b₁, h₁⟩ := exists_telescope_functor hS (tensorRight (G.obj (K 0) ⊗ F.obj Y) ⋙ P)
    (asIso (directImageArrow κ aP aQ (unitMap I γ (G.obj (K 0) ⊗ F.obj Y))))
  obtain ⟨b₂, h₂⟩ := exists_telescope_of_iso h₁
    (fun n => imageIso ω θ M (v n) (chainIso t p i c n) aP Y)
    (fun n => imageIso_step ω θ aP (π n) (whiskerRight_chainIso t p i c n) u Y)
    (Q.mapIso (boxIso ρ κ (K 0) Y))
  refine ⟨_, b₂, h₂, fun φ n => ?_⟩
  have h := imageIso_comp_directImageArrow_comp ω θ aP aR (chainIso t p i c n) (f n) Y ρ ρ' κ κ' aQ
    (hf n) φ
  rw [Sigma.ι_desc_assoc]
  simpa using h

end MainEquivalence
