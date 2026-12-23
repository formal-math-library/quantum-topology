import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Pairings of two vectors under monoidal functors

A vector of an object of a monoidal category is a map from the unit.  If `P'` is the dual of `P`,
the maps from `P` to the unit are the pairings with the vectors of `P'`.  Monoidal functors and
their isomorphisms take vectors to vectors and pairings to pairings.

## Main results

* `SatakeTheory.MainEquivalence.exists_pairing_transport_eq`: a map from an image of `P` to the unit
  as the pairing with a vector of the image of `P'`, after transport along an isomorphism.
* `SatakeTheory.MainEquivalence.ε_map_comp_inv_eq`: two vectors as a map between pairs of objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒯 ℒ 𝒮 𝒴 𝒳 : Type*} [Category* 𝒯] [Category* ℒ] [Category* 𝒮] [Category* 𝒴] [Category* 𝒳]

/-- Transport of a vector, for an object that is given up to equality. -/
theorem comp_inv_app_eq {D : 𝒯 ⥤ ℒ} {K : ℒ ⥤ 𝒳} {W : 𝒯 ⥤ 𝒴} {F : 𝒴 ⥤ 𝒳} (Θ : D ⋙ K ≅ W ⋙ F)
    {A A' : 𝒯} (hA : A = A') {I V V' : 𝒳} {y : I ⟶ V} {y' : I ⟶ V'} {e₁ e₂}
    (h : y ≫ eqToHom e₁ ≫ Θ.hom.app A' = y' ≫ eqToHom e₂) {z : I ⟶ F.obj (W.obj A)} {e₃}
    (hz : z = y' ≫ eqToHom e₃) : ∃ e, z ≫ Θ.inv.app A = y ≫ eqToHom e := by
  subst hA
  refine ⟨e₁, ?_⟩
  rw [← cancel_mono (Θ.hom.app A), Category.assoc, Θ.inv_hom_id_app, Category.assoc, h, hz]
  exact Category.comp_id _

variable [MonoidalCategory 𝒯] [MonoidalCategory 𝒮] [MonoidalCategory 𝒴]

/-- Covectors of an object are vectors of its dual. -/
theorem exists_vector_eq {A A' : 𝒯} [ExactPairing A' A] (w : A ⟶ 𝟙_ 𝒯) :
    ∃ a : 𝟙_ 𝒯 ⟶ A', (ρ_ _).inv ≫ A ◁ a ≫ ε_ A' A = w := by
  refine ⟨η_ A' A ≫ A' ◁ w ≫ (ρ_ _).hom, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ A ◁ η_ A' A ⊗≫ ((A ⊗ A') ◁ w ≫ ε_ A' A ▷ 𝟙_ 𝒯) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ A' A ⊗≫ ε_ A' A ▷ A) ⊗≫ w := by rw [whisker_exchange]; monoidal
    _ = w := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Covectors of an image are vectors of the image of the dual. -/
theorem exists_vector_map_eq (M : 𝒯 ⥤ 𝒮) [M.Monoidal] {A A' : 𝒯} [ExactPairing A' A]
    (w : M.obj A ⟶ 𝟙_ 𝒮) :
    ∃ a : 𝟙_ 𝒮 ⟶ M.obj A', (ρ_ _).inv ≫ M.obj A ◁ a ≫ μ M A A' ≫ M.map (ε_ A' A) ≫ η M = w := by
  let := Functor.Monoidal.mapExactPairing M A' A
  exact exists_vector_eq (A' := M.obj A') w

/-- Two vectors as a map between pairs of objects. -/
theorem ε_map_comp_inv_eq {𝒜 ℬ : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] [Category* ℬ]
    [MonoidalCategory ℬ] [BraidedCategory 𝒴] {P : 𝒜 ⥤ 𝒴} {Q : ℬ ⥤ 𝒴} [P.Monoidal] [Q.Monoidal]
    {W : 𝒯 ⥤ 𝒴} [W.Monoidal] {A B : 𝒯} {K : 𝒜} {L : ℬ} (κ : 𝟙_ 𝒜 ⟶ K) (l : 𝟙_ ℬ ⟶ L)
    {t : W.obj (A ⊗ B) ⟶ P.obj K ⊗ Q.obj L} {t' : P.obj K ⊗ Q.obj L ⟶ W.obj (A ⊗ B)}
    (ht : t ≫ t' = 𝟙 _) {g : W.obj A ⟶ P.obj K} {g' : W.obj B ⟶ Q.obj L}
    (hg : t = δ W A B ≫ (g ⊗ₘ g')) {a : 𝟙_ 𝒴 ⟶ W.obj A} {b : 𝟙_ 𝒴 ⟶ W.obj B}
    (ha : ε P ≫ P.map κ = a ≫ g) (hb : ε Q ≫ Q.map l = b ≫ g') :
    (ε (P.prod Q ⋙ MonoidalCategory.tensor 𝒴) ≫ (P.prod Q ⋙ MonoidalCategory.tensor 𝒴).map
      (show 𝟙_ (𝒜 × ℬ) ⟶ (K, L) from (κ, l))) ≫ t' = (λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ W A B := by
  have h₁ : ε (P.prod Q ⋙ MonoidalCategory.tensor 𝒴) ≫ (P.prod Q ⋙ MonoidalCategory.tensor 𝒴).map
      (show 𝟙_ (𝒜 × ℬ) ⟶ (K, L) from (κ, l)) =
        (λ_ _).inv ≫ ((ε P ≫ P.map κ) ⊗ₘ (ε Q ≫ Q.map l)) := by
    rw [← tensorHom_comp_tensorHom]
    exact Category.assoc _ _ _
  have h₂ : μ W A B ≫ t = g ⊗ₘ g' := by rw [hg, Functor.Monoidal.μ_δ_assoc]
  rw [h₁, ha, hb, Category.assoc, ← tensorHom_comp_tensorHom, Category.assoc, ← h₂, Category.assoc,
    ht, Category.comp_id]

variable [MonoidalCategory 𝒳]

/-- Vectors under a composite of functors. -/
theorem map_vector_comp_eq {G : 𝒮 ⥤ 𝒴} {F : 𝒴 ⥤ 𝒳} {N : 𝒮 ⥤ 𝒳} [G.Monoidal] [F.Monoidal]
    [N.Monoidal] (d : G ⋙ F ≅ N) [NatTrans.IsMonoidal d.hom]
    (hd : ∀ A, ∃ h, d.hom.app A = eqToHom h) {C : 𝒮} (u : 𝟙_ 𝒮 ⟶ C)
    (e : N.obj C = F.obj (G.obj C)) :
    ε F ≫ F.map (ε G ≫ G.map u) = ε N ≫ N.map u ≫ eqToHom e := by
  have h₁ : ε F ≫ F.map (ε G) ≫ d.hom.app (𝟙_ _) = ε N := by
    simpa using NatTrans.IsMonoidal.unit (τ := d.hom)
  have h₂ := d.hom.naturality u
  obtain ⟨p, hp⟩ := hd C
  rw [hp] at h₂
  dsimp only [Functor.comp_map] at h₂
  rw [← h₁, F.map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% h₂]
  simp

/-- The value of a vector under a composite, followed by an image. -/
theorem ε_comp_map_comp_eq {Ψ : 𝒯 ⥤ 𝒴} {F : 𝒴 ⥤ 𝒳} [Ψ.Monoidal] [F.Monoidal] {A : 𝒯} {B : 𝒴} {C : 𝒳}
    {κ : 𝟙_ 𝒯 ⟶ A} {t : Ψ.obj A ⟶ B} {b : 𝟙_ 𝒴 ⟶ B} (h : (ε Ψ ≫ Ψ.map κ) ≫ t = b)
    (r : F.obj B ⟶ C) : ε (Ψ ⋙ F) ≫ (Ψ ⋙ F).map κ ≫ F.map t ≫ r = ε F ≫ F.map b ≫ r := by
  subst h
  simp [Functor.LaxMonoidal.comp_ε]

variable [MonoidalCategory ℒ]

/-- **Pairings of two vectors along a transport**, where the second vector comes from `𝒮`. -/
theorem exists_pairing_transport_eq {D : 𝒯 ⥤ ℒ} {K : ℒ ⥤ 𝒳} {W : 𝒯 ⥤ 𝒴} {F : 𝒴 ⥤ 𝒳} {S : ℒ ⥤ 𝒮}
    {N : 𝒮 ⥤ 𝒳} {Y : 𝒮 ⥤ 𝒴} [D.Monoidal] [K.Monoidal] [W.Monoidal] [F.Monoidal] [S.Monoidal]
    [N.Monoidal] [Y.Monoidal] (Θ : D ⋙ K ≅ W ⋙ F) (hΘ : NatTrans.IsMonoidal Θ.hom) (c : S ⋙ N ≅ K)
    (hc : NatTrans.IsMonoidal c.hom) (hc' : ∀ A, ∃ h, c.hom.app A = eqToHom h) (y : Y ⋙ F ≅ N)
    (hy : NatTrans.IsMonoidal y.hom) (hy' : ∀ A, ∃ h, y.hom.app A = eqToHom h) {A B : 𝒯} {P P' : ℒ}
    (hA : D.obj A = P) (hB : D.obj B = P') [ExactPairing P' P]
    (hΘB : ∃ h, Θ.hom.app B = eqToHom h) (q : S.obj P ⟶ 𝟙_ 𝒮) :
    ∃ w : 𝟙_ 𝒮 ⟶ S.obj P', ∀ (a : 𝟙_ 𝒴 ⟶ W.obj A) e₁ e₂,
      ε F ≫ F.map ((λ_ _).inv ≫ (a ⊗ₘ (ε Y ≫ Y.map w ≫ eqToHom e₁)) ≫ μ W A B) ≫
        Θ.inv.app (A ⊗ B) ≫ K.map (δ D A B ≫ (eqToHom hA ⊗ₘ eqToHom hB) ≫ ε_ P' P) ≫ η K =
      (ε F ≫ F.map a ≫ Θ.inv.app A) ≫ eqToHom e₂ ≫ N.map q ≫ η N := by
  subst hA hB
  obtain ⟨w, hw⟩ := exists_vector_map_eq S (A' := D.obj B) q
  refine ⟨w, fun a e₁ e₂ => ?_⟩
  -- vectors and pairings under the functors
  have h₁ {V V' : 𝒳} {x : 𝟙_ 𝒳 ⟶ V} {z : 𝟙_ 𝒳 ⟶ V'} :
      x ≫ (ρ_ _).inv ≫ _ ◁ z = (λ_ _).inv ≫ (x ⊗ₘ z) := by
    rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal, MonoidalCategory.tensorHom_def]
  have h₂ (b : 𝟙_ 𝒴 ⟶ W.obj B) : ε F ≫ F.map ((λ_ _).inv ≫ (a ⊗ₘ b) ≫ μ W A B) = (λ_ _).inv ≫
      ((ε F ≫ F.map a) ⊗ₘ (ε F ≫ F.map b)) ≫ μ F _ _ ≫ F.map (μ W A B) := by
    have h : ((ε F ≫ F.map a) ⊗ₘ (ε F ≫ F.map b)) = 𝟙_ 𝒳 ◁ ε F ≫ ε F ▷ F.obj (𝟙_ 𝒴) ≫
        (F.map a ⊗ₘ F.map b) := by
      rw [← tensorHom_comp_tensorHom, tensorHom_def', Category.assoc]
    rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv, h]
    simp only [Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, μ_natural_assoc]
  have h₃ : μ F (W.obj A) (W.obj B) ≫ F.map (μ W A B) ≫ Θ.inv.app (A ⊗ B) =
      (Θ.inv.app A ⊗ₘ Θ.inv.app B) ≫ μ K _ _ ≫ K.map (μ D A B) := by
    simpa using NatTrans.IsMonoidal.tensor (τ := Θ.inv) A B
  -- the identifications
  obtain ⟨p, hp⟩ := hΘB
  have hp' : Θ.inv.app B = eqToHom p.symm := by
    rw [← cancel_epi (Θ.hom.app B), Iso.hom_inv_id_app, hp]
    simp
  have hcA (A) (h : K.obj A = N.obj (S.obj A)) : c.inv.app A = eqToHom h := by
    obtain ⟨p, hp⟩ := hc' A
    rw [← cancel_epi (c.hom.app A), Iso.hom_inv_id_app, hp]
    simp
  -- the pairing
  have h₄ : μ K (D.obj A) (D.obj B) ≫ K.map (ε_ (D.obj B) (D.obj A)) ≫ η K =
      (c.inv.app (D.obj A) ⊗ₘ c.inv.app (D.obj B)) ≫ μ N _ _ ≫
        N.map (μ S _ _ ≫ S.map (ε_ _ _) ≫ η S) ≫ η N := by
    have h₅ : (c.inv.app (D.obj A) ⊗ₘ c.inv.app (D.obj B)) ≫ μ N _ _ ≫ N.map (μ S _ _) =
        μ K _ _ ≫ c.inv.app _ := by
      simp
    have h₆ := c.inv.naturality (ε_ (D.obj B) (D.obj A))
    have h₇ : c.inv.app (𝟙_ _) ≫ N.map (η S) ≫ η N = η K := by
      simpa using NatTrans.IsMonoidal.app_unit_comp_η c.inv
    dsimp only [Functor.comp_map] at h₆
    rw [N.map_comp, N.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h₅, ← reassoc_of% h₆, h₇]
  have h₈ : ε F ≫ F.map (ε Y ≫ Y.map w ≫ eqToHom e₁) ≫ Θ.inv.app B ≫ c.inv.app _ =
      ε N ≫ N.map w := by
    have h := map_vector_comp_eq y hy' w (hy' _).1.symm
    rw [hp', hcA _ (hc' _).1.symm, ← Category.assoc (ε Y), F.map_comp, Category.assoc,
      reassoc_of% h]
    simp [eqToHom_map]
  have h₉ : N.map q = (ρ_ _).inv ≫ N.obj _ ◁ (ε N ≫ N.map w) ≫ μ N _ _ ≫
      N.map (μ S _ _ ≫ S.map (ε_ (D.obj B) (D.obj A)) ≫ η S) := by
    rw [← hw]
    simp
  have h := h₁ (x := ε F ≫ F.map a ≫ Θ.inv.app A ≫ c.inv.app _) (z := ε N ≫ N.map w)
  rw [eqToHom_refl, eqToHom_refl, reassoc_of% h₂, reassoc_of% h₃]
  simp only [Category.assoc] at h
  simp only [Category.assoc, Functor.map_comp_assoc, id_tensorHom_id, Category.id_comp,
    Functor.Monoidal.map_μ_δ_assoc]
  rw [h₄, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ← hcA _ e₂, h₉]
  simp only [Category.assoc]
  rw [h₈, reassoc_of% h]

end SatakeTheory.MainEquivalence
