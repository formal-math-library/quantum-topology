import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.FormalDuality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.KernelTransformation

/-!
# Duality after base change

The formal duality for a map `X ⟶ Y` holds after base change along any map `Y' ⟶ Y`: the class,
its combination on the fibre product and the direct image of the unit along the diagonal are pulled
back.

## Main results

* `CategoryTheory.nonempty_dualAdjunction_of_baseChange`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

section Strict

variable {𝒳₀ ℰ₀ 𝒟₀ 𝒳 ℰ 𝒟 : Type*} [Category* 𝒳₀] [Category* ℰ₀] [Category* 𝒟₀] [Category* 𝒳]
  [Category* ℰ] [Category* 𝒟] {S₀ : 𝒳₀ ⥤ ℰ₀} {Q₁ Q₂ : ℰ₀ ⥤ 𝒟₀} {S : 𝒳 ⥤ ℰ} {R₁ R₂ : ℰ ⥤ 𝒟}
  {T : 𝒟 ⥤ ℰ} {X : 𝒳₀ ⥤ 𝒳} {E : ℰ₀ ⥤ ℰ} {D : 𝒟₀ ⥤ 𝒟} {e : S ⋙ R₁ ≅ S ⋙ R₂}
  (he : ∀ U, ∃ h, e.hom.app U = eqToHom h)

omit he in
/-- The inverse of an identification of objects is one. -/
theorem exists_inv_app_eq_eqToHom {F G : 𝒳 ⥤ ℰ} {i : F ≅ G} (hi : ∀ U, ∃ h, i.hom.app U = eqToHom h)
    (U : 𝒳) : ∃ h, i.inv.app U = eqToHom h := by
  obtain ⟨h, hU⟩ := hi U
  refine ⟨h.symm, ?_⟩
  rw [← cancel_epi (i.hom.app U), i.hom_inv_id_app, hU]
  simp

include he

/-- Identifications of objects along a square and its diagonal are compatible. -/
theorem map_app_comp_of_eqToHom {i₁ : R₁ ⋙ T ≅ 𝟭 ℰ} {i₂ : R₂ ⋙ T ≅ 𝟭 ℰ}
    (h₁ : ∀ F, ∃ h, i₁.hom.app F = eqToHom h) (h₂ : ∀ F, ∃ h, i₂.hom.app F = eqToHom h) (U : 𝒳) :
    T.map (e.hom.app U) ≫ i₂.hom.app (S.obj U) = i₁.hom.app (S.obj U) := by
  rw [(he U).choose_spec, (h₂ _).choose_spec, (h₁ _).choose_spec]
  simp [eqToHom_map]

/-- Identifications of objects along a cube are compatible. -/
theorem cube_of_eqToHom {σ : S₀ ⋙ E ≅ X ⋙ S} {ρ₁ : Q₁ ⋙ D ≅ E ⋙ R₁} {ρ₂ : Q₂ ⋙ D ≅ E ⋙ R₂}
    {e₀ : S₀ ⋙ Q₁ ≅ S₀ ⋙ Q₂} (hσ : ∀ U, ∃ h, σ.hom.app U = eqToHom h)
    (h₁ : ∀ F, ∃ h, ρ₁.hom.app F = eqToHom h) (h₂ : ∀ F, ∃ h, ρ₂.hom.app F = eqToHom h)
    (he₀ : ∀ U, ∃ h, e₀.hom.app U = eqToHom h) (U : 𝒳₀) :
    D.map (e₀.hom.app U) ≫ ρ₂.hom.app (S₀.obj U) ≫ R₂.map (σ.hom.app U) =
      ρ₁.hom.app (S₀.obj U) ≫ R₁.map (σ.hom.app U) ≫ e.hom.app (X.obj U) := by
  rw [(he₀ U).choose_spec, (h₂ _).choose_spec, (hσ U).choose_spec, (h₁ _).choose_spec,
    (he _).choose_spec]
  simp [eqToHom_map]

end Strict

variable {𝒳₀ ℰ₀ 𝒟₀ 𝒳 ℰ 𝒟 : Type*} [Category* 𝒳₀] [Category* ℰ₀] [Category* 𝒟₀] [Category* 𝒳]
  [Category* ℰ] [Category* 𝒟] [MonoidalCategory 𝒳₀] [MonoidalCategory ℰ₀] [MonoidalCategory 𝒟₀]
  [MonoidalCategory 𝒳] [MonoidalCategory ℰ] [MonoidalCategory 𝒟] [SymmetricCategory 𝒳₀]
  [SymmetricCategory 𝒳] [SymmetricCategory ℰ] [SymmetricCategory 𝒟]
  {S₀ : 𝒳₀ ⥤ ℰ₀} {Q₁ Q₂ : ℰ₀ ⥤ 𝒟₀} {T₀ : 𝒟₀ ⥤ ℰ₀} {S : 𝒳 ⥤ ℰ} {R₁ R₂ : ℰ ⥤ 𝒟} {T : 𝒟 ⥤ ℰ}
  {X : 𝒳₀ ⥤ 𝒳} {E : ℰ₀ ⥤ ℰ} {D : 𝒟₀ ⥤ 𝒟}
  [S₀.Monoidal] [Q₁.Monoidal] [Q₂.Monoidal] [T₀.Monoidal] [S.Braided] [R₁.Braided] [R₂.Braided]
  [T.Monoidal] [X.Braided] [E.Monoidal] [D.Monoidal]

variable {k : Type*} [Field k] [Preadditive 𝒳₀] [Linear k 𝒳₀] [Preadditive 𝒟₀] [Linear k 𝒟₀]
  [Preadditive 𝒳] [Linear k 𝒳] [MonoidalPreadditive 𝒳] [Preadditive ℰ] [Linear k ℰ]
  [MonoidalPreadditive ℰ] [MonoidalLinear k ℰ] [Preadditive 𝒟] [Linear k 𝒟]
  [MonoidalPreadditive 𝒟] [MonoidalLinear k 𝒟] [S.Additive] [S.Linear k] [R₁.Additive]
  [R₁.Linear k] [R₂.Additive] [R₂.Linear k] [X.Additive] [X.Linear k] [D.Additive] [D.Linear k]

/-- **Duality after base change**, from a class of the diagonal on the original square. -/
theorem nonempty_dualAdjunction_of_baseChange (e : S ⋙ R₁ ≅ S ⋙ R₂) [NatTrans.IsMonoidal e.hom]
    (hS : ∀ {F V} {η : F ⟶ S.obj V}, S.IsUniversalArrowTo η →
      ∀ K, S.IsUniversalArrowTo (η ▷ S.obj K ≫ μ S V K))
    (hR₁ : ∀ {F V} {η : F ⟶ S.obj V}, S.IsUniversalArrowTo η → ∀ K, R₁.IsUniversalArrowTo
      ((R₂.map η ≫ e.inv.app V) ▷ R₁.obj K ≫ μ R₁ (S.obj V) K))
    (hR₂ : ∀ {F V} {η : F ⟶ S.obj V}, S.IsUniversalArrowTo η → ∀ K, R₂.IsUniversalArrowTo
      ((R₁.map η ≫ e.hom.app V) ▷ R₂.obj K ≫ μ R₂ (S.obj V) K))
    (i₁ : R₁ ⋙ T ≅ 𝟭 ℰ) (i₂ : R₂ ⋙ T ≅ 𝟭 ℰ)
    (hi : ∀ U, T.map (e.hom.app U) ≫ i₂.hom.app (S.obj U) = i₁.hom.app (S.obj U))
    (σ : S₀ ⋙ E ≅ X ⋙ S) [NatTrans.IsMonoidal σ.hom] (ρ₁ : Q₁ ⋙ D ≅ E ⋙ R₁)
    [NatTrans.IsMonoidal ρ₁.hom] (ρ₂ : Q₂ ⋙ D ≅ E ⋙ R₂) [NatTrans.IsMonoidal ρ₂.hom]
    (τ : T₀ ⋙ E ≅ D ⋙ T) [NatTrans.IsMonoidal τ.hom] (e₀ : S₀ ⋙ Q₁ ≅ S₀ ⋙ Q₂)
    (hcube : ∀ U, D.map (e₀.hom.app U) ≫ ρ₂.hom.app (S₀.obj U) ≫ R₂.map (σ.hom.app U) =
      ρ₁.hom.app (S₀.obj U) ≫ R₁.map (σ.hom.app U) ≫ e.hom.app (X.obj U))
    {L : 𝒳₀} {c : k} (hc : c ≠ 0) (hL : (β_ L L).hom = c • 𝟙 (L ⊗ L)) {h : S₀.obj L ⟶ 𝟙_ ℰ₀}
    {V₁ : 𝒳₀} {θ : S₀.obj L ⟶ S₀.obj V₁} (hθ : S.IsUniversalArrowTo (E.map θ ≫ σ.hom.app V₁))
    {p : V₁ ⟶ 𝟙_ 𝒳₀} (hp : θ ≫ S₀.map p = h ≫ ε S₀) {q : V₁ ⟶ L}
    (hq : θ ≫ S₀.map q = 𝟙 (S₀.obj L)) {u : 𝟙_ 𝒳₀ ⟶ V₁}
    (hup : u ≫ p = 𝟙 (𝟙_ 𝒳₀)) (huq : u ≫ q = 0) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    {Δ : 𝒟₀} {d : 𝟙_ ℰ₀ ⟶ T₀.obj Δ}
    (hd : ∀ K, T.IsUniversalArrowTo ((E.map d ≫ τ.hom.app Δ) ▷ T.obj K ≫ μ T (D.obj Δ) K))
    {κ : Δ ⟶ 𝟙_ 𝒟₀} (hκ : d ≫ T₀.map κ = ε T₀) {g : Q₁.obj (S₀.obj L) ⟶ Δ}
    {z₁ z₂ : Q₁.obj (S₀.obj L) ⟶ 𝟙_ 𝒟₀} (hz₁ : Q₁.map h = z₁ ≫ ε Q₁)
    (hz₂ : e₀.hom.app L ≫ Q₂.map h = z₂ ≫ ε Q₂) (hg : g ≫ κ = a • z₁ + b • z₂)
    {A : ℰ ⥤ 𝒳} (adj : A ⊣ S) : Nonempty (S ⋙ tensorRight (S.obj (X.obj L)) ⊣ A) := by
  have hσ {A B : 𝒳₀} (f : A ⟶ B) :
      σ.hom.app A ≫ S.map (X.map f) = E.map (S₀.map f) ≫ σ.hom.app B := (σ.hom.naturality f).symm
  have hσε : E.map (ε S₀) ≫ σ.hom.app (𝟙_ 𝒳₀) = η E ≫ ε S ≫ S.map (ε X) := by
    have h1 := NatTrans.IsMonoidal.unit (τ := σ.hom)
    simp only [comp_ε, Category.assoc] at h1
    rw [← h1, Functor.Monoidal.η_ε_assoc]
  have hτε : E.map (ε T₀) ≫ τ.hom.app (𝟙_ 𝒟₀) = η E ≫ ε T ≫ T.map (ε D) := by
    have h1 := NatTrans.IsMonoidal.unit (τ := τ.hom)
    simp only [comp_ε, Category.assoc] at h1
    rw [← h1, Functor.Monoidal.η_ε_assoc]
  have hρ₁ : ρ₁.hom.app (𝟙_ ℰ₀) ≫ R₁.map (η E) ≫ η R₁ = D.map (η Q₁) ≫ η D := by
    have h1 := NatTrans.IsMonoidal.unit (τ := ρ₁.hom)
    simp only [comp_ε, Category.assoc] at h1
    rw [← cancel_epi (D.map (ε Q₁)), ← cancel_epi (ε D), reassoc_of% h1, ← R₁.map_comp_assoc,
      ← D.map_comp_assoc]
    simp
  have hρ₂ : ρ₂.hom.app (𝟙_ ℰ₀) ≫ R₂.map (η E) ≫ η R₂ = D.map (η Q₂) ≫ η D := by
    have h1 := NatTrans.IsMonoidal.unit (τ := ρ₂.hom)
    simp only [comp_ε, Category.assoc] at h1
    rw [← cancel_epi (D.map (ε Q₂)), ← cancel_epi (ε D), reassoc_of% h1, ← R₂.map_comp_assoc,
      ← D.map_comp_assoc]
    simp
  let h' : S.obj (X.obj L) ⟶ 𝟙_ ℰ := σ.inv.app L ≫ E.map h ≫ η E
  let θ' : S.obj (X.obj L) ⟶ S.obj (X.obj V₁) := σ.inv.app L ≫ E.map θ ≫ σ.hom.app V₁
  let g' : R₁.obj (S.obj (X.obj L)) ⟶ D.obj Δ :=
    R₁.map (σ.inv.app L) ≫ ρ₁.inv.app (S₀.obj L) ≫ D.map g
  have hκ' : (ε E ≫ E.map d ≫ τ.hom.app Δ) ≫ T.map (D.map κ ≫ η D) = ε T := by
    have h1 : τ.hom.app Δ ≫ T.map (D.map κ) = E.map (T₀.map κ) ≫ τ.hom.app (𝟙_ 𝒟₀) :=
      (τ.hom.naturality κ).symm
    rw [T.map_comp, Category.assoc, Category.assoc, reassoc_of% h1, ← E.map_comp_assoc, hκ,
      reassoc_of% hτε, Functor.Monoidal.ε_η_assoc, ← T.map_comp, Functor.Monoidal.ε_η]
    simp
  let z₂' : R₁.obj (S.obj (X.obj L)) ⟶ 𝟙_ 𝒟 := e.hom.app (X.obj L) ≫ R₂.map h' ≫ η R₂
  have hg' : g' ≫ D.map κ ≫ η D = a • (R₁.map h' ≫ η R₁) + b • z₂' := by
    have h1 : D.map z₁ ≫ η D = ρ₁.hom.app _ ≫ R₁.map (E.map h ≫ η E) ≫ η R₁ := by
      have h2 : ρ₁.hom.app _ ≫ R₁.map (E.map h) = D.map (Q₁.map h) ≫ ρ₁.hom.app _ :=
        (ρ₁.hom.naturality h).symm
      rw [R₁.map_comp_assoc, reassoc_of% h2, hρ₁, hz₁, D.map_comp_assoc, ← D.map_comp_assoc (ε Q₁)]
      simp
    have h2 : D.map z₂ ≫ η D =
        D.map (e₀.hom.app L) ≫ ρ₂.hom.app _ ≫ R₂.map (E.map h ≫ η E) ≫ η R₂ := by
      have h2 : ρ₂.hom.app _ ≫ R₂.map (E.map h) = D.map (Q₂.map h) ≫ ρ₂.hom.app _ :=
        (ρ₂.hom.naturality h).symm
      rw [R₂.map_comp_assoc, reassoc_of% h2, hρ₂, ← D.map_comp_assoc, hz₂, D.map_comp_assoc,
        ← D.map_comp_assoc (ε Q₂)]
      simp
    simp only [g', Category.assoc]
    rw [← D.map_comp_assoc, hg, D.map_add, D.map_smul, D.map_smul]
    simp only [Preadditive.add_comp, Linear.smul_comp, Preadditive.comp_add, Linear.comp_smul, h1,
      h2]
    congr 2
    · simp [h']
    · have h3 : D.map (e₀.hom.app L) ≫ ρ₂.hom.app (S₀.obj L) = ρ₁.hom.app (S₀.obj L) ≫
          R₁.map (σ.hom.app L) ≫ e.hom.app (X.obj L) ≫ R₂.map (σ.inv.app L) := by
        rw [← reassoc_of% hcube, ← R₂.map_comp]
        simp
      rw [reassoc_of% h3]
      simp only [z₂', h', R₂.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc,
        ← R₁.map_comp_assoc, Functor.comp_obj, Iso.inv_hom_id_app, R₁.map_id, Category.id_comp]
  obtain ⟨χ, hχ⟩ := exists_kernelTransformation e i₁ i₂ hi (D := D.obj Δ)
    (d := ε E ≫ E.map d ≫ τ.hom.app Δ) (κ := D.map κ ≫ η D) (fun K => by
      have h1 := (Functor.IsUniversalArrowTo.precomp_iff (ε E ▷ T.obj K) _).2 (hd K)
      rwa [← comp_whiskerRight_assoc] at h1) hκ' g'
  rw [hg'] at hχ
  refine nonempty_dualAdjunction (L := X.obj L) (c := c) e hS hR₁ hR₂ hc ?_ (h := h') (θ := θ')
    (hθ := (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hθ) (p := X.map p ≫ η X) ?_
    (q := X.map q) ?_ (u := ε X ≫ X.map u) ?_ ?_ ha hb (z₁ := R₁.map h' ≫ η R₁)
    (z₂ := z₂') (by simp) (by simp [z₂']) χ hχ adj
  · have h1 := Functor.LaxBraided.braided (F := X) L L
    rw [hL, X.map_smul, X.map_id] at h1
    rw [← cancel_mono (μ X L L), ← h1]
    simp
  · simp only [θ', h', Category.assoc, S.map_comp]
    rw [reassoc_of% hσ p, ← E.map_comp_assoc, hp, E.map_comp_assoc, reassoc_of% hσε, ← S.map_comp,
      Functor.Monoidal.ε_η]
    simp
  · simp only [θ', Category.assoc]
    rw [hσ, ← E.map_comp_assoc, hq]
    simp
  · rw [Category.assoc, ← X.map_comp_assoc, hup]
    simp
  · rw [Category.assoc, ← X.map_comp, huq]
    simp

end CategoryTheory

end
