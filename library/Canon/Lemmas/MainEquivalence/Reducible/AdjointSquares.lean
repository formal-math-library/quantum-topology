import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.Quantization.OplaxComonoid

/-!
# Left adjoints in squares of monoidal functors

Let `I ⊣ P` and `I' ⊣ P'` be adjunctions, with monoidal functors `P` and `P'`, in a square
`P ⋙ G ≅ H ⋙ P'` of monoidal functors. If the square keeps the units universal, then `H` takes `I`
to `I'`. This respects the oplax monoidal structures, also after products of values.

## Main results

* `SatakeTheory.MainEquivalence.exists_leftAdjoint_iso`: left adjoints in a square.
* `SatakeTheory.MainEquivalence.δ_comp_leftAdjoint_iso`: their oplax monoidal structures.
* `SatakeTheory.MainEquivalence.exists_prod_leftAdjoint_iso`: products of values.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒲 𝒮 𝒬 𝒬' 𝒞 𝒞' : Type*} [Category* 𝒲] [Category* 𝒮] [Category* 𝒬] [Category* 𝒬']
  [Category* 𝒞] [Category* 𝒞'] {P : 𝒞 ⥤ 𝒬} {I : 𝒬 ⥤ 𝒞} (a : I ⊣ P) {P' : 𝒞' ⥤ 𝒬'} {I' : 𝒬' ⥤ 𝒞'}
  (a' : I' ⊣ P') {G : 𝒬 ⥤ 𝒬'} {H : 𝒞 ⥤ 𝒞'} (θ : P ⋙ G ≅ H ⋙ P')

/-- **Left adjoints in a square** agree if the square keeps the units universal. -/
theorem exists_leftAdjoint_iso (h : ∀ M, P'.IsUniversalArrowTo
    (G.map (a.unit.app M) ≫ θ.hom.app (I.obj M))) : ∃ n : I ⋙ H ≅ G ⋙ I', ∀ M,
      (G.map (a.unit.app M) ≫ θ.hom.app (I.obj M)) ≫ P'.map (n.hom.app M) =
        a'.unit.app (G.obj M) := by
  let m : G ⋙ I' ⟶ I ⋙ H := ((mateEquiv a a').symm (TwoSquare.mk _ _ _ _ θ.hom)).natTrans
  have hm (M : 𝒬) : G.map (a.unit.app M) ≫ θ.hom.app (I.obj M) =
      a'.unit.app (G.obj M) ≫ P'.map (m.app M) :=
    unit_mateEquiv_symm a a' (TwoSquare.mk _ _ _ _ θ.hom) M
  have (M : 𝒬) : IsIso (m.app M) := by
    have h₁ : (a'.homEquiv (G.obj M) _).symm (G.map (a.unit.app M) ≫ θ.hom.app (I.obj M)) =
        m.app M :=
      (a'.homEquiv _ _).symm_apply_eq.2 ((hm M).trans (a'.homEquiv_unit _ _ _).symm)
    exact h₁ ▸ (a'.isUniversalArrowTo_iff _).1 (h M)
  have := NatIso.isIso_of_isIso_app m
  refine ⟨(asIso m).symm, fun M => ?_⟩
  rw [hm, Category.assoc, ← P'.map_comp]
  simp

variable [MonoidalCategory 𝒬] [MonoidalCategory 𝒬']

section Monoidal

private theorem map_tensorHom_comp_δ [G.Monoidal] {M N X Y : 𝒬} (f : M ⟶ X) (g : N ⟶ Y)
    {X' Y' Z : 𝒬'} (s : G.obj X ⟶ X') (t : G.obj Y ⟶ Y') (r : X' ⊗ Y' ⟶ Z) :
    G.map (f ⊗ₘ g) ≫ δ G X Y ≫ (s ⊗ₘ t) ≫ r =
      δ G M N ≫ ((G.map f ≫ s) ⊗ₘ (G.map g ≫ t)) ≫ r := by
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc]

variable [MonoidalCategory 𝒞] [MonoidalCategory 𝒞'] [P.Monoidal] [P'.Monoidal] [I.OplaxMonoidal]
  [I'.OplaxMonoidal] [a.IsMonoidal] [a'.IsMonoidal] [G.Monoidal] [H.Monoidal]
  [NatTrans.IsMonoidal θ.hom] (h : ∀ M, P'.IsUniversalArrowTo
    (G.map (a.unit.app M) ≫ θ.hom.app (I.obj M)))

include a a' θ h

/-- Left adjoints in a square of monoidal functors have the same oplax monoidal structure. -/
theorem δ_comp_leftAdjoint_iso {n : I ⋙ H ≅ G ⋙ I'} (hn : ∀ M,
      (G.map (a.unit.app M) ≫ θ.hom.app (I.obj M)) ≫ P'.map (n.hom.app M) =
        a'.unit.app (G.obj M)) (M N : 𝒬) :
    δ (I ⋙ H) M N ≫ (n.hom.app M ⊗ₘ n.hom.app N) = n.hom.app (M ⊗ N) ≫ δ (G ⋙ I') M N := by
  have h₁ (X Y : 𝒞) : G.map (μ P X Y) ≫ θ.hom.app (X ⊗ Y) ≫ P'.map (δ H X Y) =
      δ G _ _ ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ μ P' _ _ := by
    have h₂ := NatTrans.IsMonoidal.tensor (τ := θ.hom) X Y
    rw [comp_μ, comp_μ, Category.assoc] at h₂
    rw [← cancel_epi (μ G _ _), reassoc_of% h₂, ← P'.map_comp]
    simp
  have h₂ : a'.unit.app (G.obj (M ⊗ N)) ≫ P'.map (δ (G ⋙ I') M N) =
      δ G M N ≫ (a'.unit.app (G.obj M) ⊗ₘ a'.unit.app (G.obj N)) ≫ μ P' _ _ := by
    rw [← a'.unit_app_tensor_comp_map_δ, comp_δ, P'.map_comp, ← a'.unit_naturality_assoc]
  have h₃ : (G.map (a.unit.app (M ⊗ N)) ≫ θ.hom.app (I.obj (M ⊗ N))) ≫ P'.map (δ (I ⋙ H) M N) =
      δ G M N ≫ ((G.map (a.unit.app M) ≫ θ.hom.app (I.obj M)) ⊗ₘ
        (G.map (a.unit.app N) ≫ θ.hom.app (I.obj N))) ≫ μ P' _ _ := by
    have h₄ := θ.hom.naturality (δ I M N)
    simp only [Functor.comp_map] at h₄
    rw [comp_δ, P'.map_comp, Category.assoc, ← reassoc_of% h₄, ← G.map_comp_assoc,
      a.unit_app_tensor_comp_map_δ, G.map_comp_assoc, h₁]
    exact map_tensorHom_comp_δ _ _ _ _ _
  refine (h (M ⊗ N) _).1 ?_
  calc
    _ = ((G.map (a.unit.app (M ⊗ N)) ≫ θ.hom.app (I.obj (M ⊗ N))) ≫ P'.map (δ (I ⋙ H) M N)) ≫
        P'.map (n.hom.app M ⊗ₘ n.hom.app N) :=
      (congrArg (_ ≫ ·) (P'.map_comp _ _)).trans (Category.assoc _ _ _).symm
    _ = δ G M N ≫ (a'.unit.app (G.obj M) ⊗ₘ a'.unit.app (G.obj N)) ≫ μ P' _ _ := by
      rw [h₃, Category.assoc, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, hn, hn]
      rfl
    _ = ((G.map (a.unit.app (M ⊗ N)) ≫ θ.hom.app (I.obj (M ⊗ N))) ≫
        P'.map (n.hom.app (M ⊗ N))) ≫ P'.map (δ (G ⋙ I') M N) := by rw [hn, h₂]
    _ = _ := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (P'.map_comp _ _).symm)

/-- **Left adjoints in a square, after oplax monoidal functors** that agree. -/
theorem exists_comp_leftAdjoint_iso [MonoidalCategory 𝒲] {F : 𝒲 ⥤ 𝒬} [F.OplaxMonoidal]
    {F' : 𝒲 ⥤ 𝒬'} [F'.OplaxMonoidal] (φ : F ⋙ G ≅ F')
    (hφ : ∀ w w', δ (F ⋙ G) w w' ≫ (φ.hom.app w ⊗ₘ φ.hom.app w') =
      φ.hom.app (w ⊗ w') ≫ δ F' w w') :
    ∃ c : (F ⋙ I) ⋙ H ≅ F' ⋙ I',
      (∀ w w', δ ((F ⋙ I) ⋙ H) w w' ≫ (c.hom.app w ⊗ₘ c.hom.app w') =
        c.hom.app (w ⊗ w') ≫ δ (F' ⋙ I') w w') ∧
      ∀ w, (G.map (a.unit.app (F.obj w)) ≫ θ.hom.app _) ≫ P'.map (c.hom.app w) =
        φ.hom.app w ≫ a'.unit.app _ := by
  obtain ⟨n, hn⟩ := exists_leftAdjoint_iso a a' θ h
  refine ⟨Functor.isoWhiskerLeft F n ≪≫ Functor.isoWhiskerRight φ I', fun w w' => ?_, fun w => ?_⟩
  · have h₁ := δ_comp_leftAdjoint_iso a a' θ h hn (F.obj w) (F.obj w')
    have h₂ := n.hom.naturality (δ F w w')
    have h₃ := congrArg I'.map (hφ w w')
    simp only [comp_δ, Functor.comp_map, Functor.map_comp, Category.assoc] at h₁ h₂ h₃
    calc
      _ = H.map (I.map (δ F w w')) ≫ (H.map (δ I _ _) ≫ δ H _ _ ≫
          (n.hom.app (F.obj w) ⊗ₘ n.hom.app (F.obj w'))) ≫
            (I'.map (φ.hom.app w) ⊗ₘ I'.map (φ.hom.app w')) := by
        change (H.map (I.map (δ F w w') ≫ δ I _ _) ≫ δ H _ _) ≫
          ((n.hom.app (F.obj w) ≫ I'.map (φ.hom.app w)) ⊗ₘ
            (n.hom.app (F.obj w') ≫ I'.map (φ.hom.app w'))) = _
        rw [← tensorHom_comp_tensorHom, H.map_comp]
        simp only [Category.assoc]
      _ = n.hom.app (F.obj (w ⊗ w')) ≫ I'.map (G.map (δ F w w')) ≫ I'.map (δ G _ _) ≫ δ I' _ _ ≫
            (I'.map (φ.hom.app w) ⊗ₘ I'.map (φ.hom.app w')) := by
        rw [h₁, ← reassoc_of% h₂, Category.assoc]
        simp only [Category.assoc]
      _ = n.hom.app (F.obj (w ⊗ w')) ≫ I'.map (φ.hom.app (w ⊗ w')) ≫ I'.map (δ F' w w') ≫
            δ I' _ _ := by
        rw [← reassoc_of% h₃, δ_natural]
      _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (comp_δ _ _ _ _).symm)
  · change _ ≫ P'.map (n.hom.app _ ≫ I'.map _) = _
    rw [P'.map_comp, ← Category.assoc, hn]
    exact (a'.unit.naturality _).symm

end Monoidal

section Products

variable [BraidedCategory 𝒬] [BraidedCategory 𝒬'] [G.Braided]

private theorem map_tensorδ_comp_δ (X X' Y Y' : 𝒬) :
    G.map (tensorδ X Y X' Y') ≫ δ G (X ⊗ Y) (X' ⊗ Y') ≫ (δ G X Y ⊗ₘ δ G X' Y') =
      δ G (X ⊗ X') (Y ⊗ Y') ≫ (δ G X X' ⊗ₘ δ G Y Y') ≫ tensorδ _ _ _ _ := by
  have hG : Quantization.IsBraidedOplax G := fun X Y => by simp
  have h := Quantization.map_tensorμ_δ hG X Y X' Y'
  rw [← Category.comp_id (δ G X Y ⊗ₘ _), ← tensorμ_tensorδ, ← reassoc_of% h, ← G.map_comp_assoc,
    tensorδ_tensorμ, G.map_id, Category.id_comp]

variable [MonoidalCategory 𝒲] [MonoidalCategory 𝒮] {A : 𝒲 ⥤ 𝒬} {S : 𝒮 ⥤ 𝒬} {A' : 𝒲 ⥤ 𝒬'}
  {S' : 𝒮 ⥤ 𝒬'} [A.Monoidal] [S.Monoidal] [A'.Monoidal] [S'.Monoidal]

omit [BraidedCategory 𝒬'] in
private theorem app_comp_δ {F : 𝒲 ⥤ 𝒬'} [F.Monoidal] (τ : F ⟶ A') [NatTrans.IsMonoidal τ]
    (X Y : 𝒲) : τ.app (X ⊗ Y) ≫ δ A' X Y = δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) := by
  rw [← cancel_epi (μ F X Y), NatTrans.IsMonoidal.tensor_assoc]
  simp

variable (α : A ⋙ G ≅ A') (β : S ⋙ G ≅ S') [NatTrans.IsMonoidal α.hom] [NatTrans.IsMonoidal β.hom]

/-- **Products of values** in a square. -/
theorem exists_product_iso : ∃ φ : (A.prod S ⋙ tensor 𝒬) ⋙ G ≅ A'.prod S' ⋙ tensor 𝒬',
    (∀ w w', δ ((A.prod S ⋙ tensor 𝒬) ⋙ G) w w' ≫ (φ.hom.app w ⊗ₘ φ.hom.app w') =
      φ.hom.app (w ⊗ w') ≫ δ (A'.prod S' ⋙ tensor 𝒬') w w') ∧
    ∀ W Q, φ.hom.app (W, Q) = δ G (A.obj W) (S.obj Q) ≫ (α.hom.app W ⊗ₘ β.hom.app Q) := by
  refine ⟨NatIso.ofComponents (fun X => (Functor.Monoidal.μIso G _ _).symm ≪≫
    (α.app X.1 ⊗ᵢ β.app X.2)) fun {X Y} f => ?_, fun w w' => ?_, fun W Q => rfl⟩
  · have h₁ := α.hom.naturality f.1
    have h₂ := β.hom.naturality f.2
    simp only [Functor.comp_map] at h₁ h₂
    simp [← δ_natural_assoc, h₁, h₂]
  · have hα := app_comp_δ α.hom w.1 w'.1
    have hβ := app_comp_δ β.hom w.2 w'.2
    have hδ := δ_natural (tensor 𝒬') ((α.hom.app w.1, β.hom.app w.2) : (_, _) ⟶ (_, _))
      ((α.hom.app w'.1, β.hom.app w'.2) : (_, _) ⟶ (_, _))
    change (G.map ((δ A w.1 w'.1 ⊗ₘ δ S w.2 w'.2) ≫ tensorδ _ _ _ _) ≫ δ G _ _) ≫
      ((δ G _ _ ≫ (α.hom.app w.1 ⊗ₘ β.hom.app w.2)) ⊗ₘ
        (δ G _ _ ≫ (α.hom.app w'.1 ⊗ₘ β.hom.app w'.2))) =
      (δ G _ _ ≫ (α.hom.app (w.1 ⊗ w'.1) ⊗ₘ β.hom.app (w.2 ⊗ w'.2))) ≫
        (δ A' w.1 w'.1 ⊗ₘ δ S' w.2 w'.2) ≫ tensorδ _ _ _ _
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hα, hβ, comp_δ, G.map_comp]
    simp only [← tensorHom_comp_tensorHom, Category.assoc, δ_natural_assoc]
    rw [reassoc_of% (map_tensorδ_comp_δ (G := G))]
    exact congrArg (fun t => G.map _ ≫ δ G _ _ ≫ (δ G _ _ ⊗ₘ δ G _ _) ≫ t) hδ

variable [MonoidalCategory 𝒞] [MonoidalCategory 𝒞'] [P.Monoidal] [P'.Monoidal] [I.OplaxMonoidal]
  [I'.OplaxMonoidal] [a.IsMonoidal] [a'.IsMonoidal] [H.Monoidal] [NatTrans.IsMonoidal θ.hom]

include θ

/-- **Left adjoints in a square, after products of values** that agree. -/
theorem exists_prod_leftAdjoint_iso (h : ∀ M, P'.IsUniversalArrowTo
    (G.map (a.unit.app M) ≫ θ.hom.app (I.obj M))) :
    ∃ c : (A.prod S ⋙ tensor 𝒬 ⋙ I) ⋙ H ≅ A'.prod S' ⋙ tensor 𝒬' ⋙ I',
      (∀ w w', δ ((A.prod S ⋙ tensor 𝒬 ⋙ I) ⋙ H) w w' ≫ (c.hom.app w ⊗ₘ c.hom.app w') =
        c.hom.app (w ⊗ w') ≫ δ (A'.prod S' ⋙ tensor 𝒬' ⋙ I') w w') ∧
      ∀ W Q, (G.map (a.unit.app (A.obj W ⊗ S.obj Q)) ≫ θ.hom.app _) ≫ P'.map (c.hom.app (W, Q)) =
        (δ G _ _ ≫ (α.hom.app W ⊗ₘ β.hom.app Q)) ≫ a'.unit.app _ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_product_iso α β
  obtain ⟨c, hc, hc'⟩ := exists_comp_leftAdjoint_iso a a' θ h φ hφ
  refine ⟨c, fun w w' => ?_, fun W Q => (hc' (W, Q)).trans (congrArg (· ≫ _) (hφ' W Q))⟩
  have h₁ : δ ((A.prod S ⋙ tensor 𝒬 ⋙ I) ⋙ H) w w' = δ (((A.prod S ⋙ tensor 𝒬) ⋙ I) ⋙ H) w w' := by
    simp only [comp_δ, Functor.comp_map, Functor.map_comp, Category.assoc]
    rfl
  have h₂ : δ (A'.prod S' ⋙ tensor 𝒬' ⋙ I') w w' = δ ((A'.prod S' ⋙ tensor 𝒬') ⋙ I') w w' := by
    simp only [comp_δ, Functor.comp_map, Functor.map_comp, Category.assoc]
    rfl
  rw [h₁, h₂]
  exact hc w w'

end Products

end SatakeTheory.MainEquivalence
