import Canon.Lemmas.MainEquivalence.Deformations.TransportedOperators

/-!
# Integrals of transported maps, on tensor products

## Main results

* `SatakeTheory.MainEquivalence.exists_integratesTo_leibniz`: the Leibniz rule.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- The Leibniz rule, up to isomorphisms of the factors. -/
theorem leibniz_conj {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] {M M₁ N N₁ L : C} (x : M ⟶ M ⊗ L) (y : N ⟶ N ⊗ L) (i : M₁ ≅ M) (j : N₁ ≅ N) :
    leibniz (𝟙 _) (i.hom ≫ x ≫ i.inv ▷ L) (𝟙 _) (j.hom ≫ y ≫ j.inv ▷ L) =
      (i.hom ⊗ₘ j.hom) ≫ leibniz (𝟙 _) x (𝟙 _) y ≫ (i.inv ⊗ₘ j.inv) ▷ L := by
  have h₁ := tensorHom_comp_leibnizRight i j.hom y j.inv (𝟙 L)
  have h₂ := tensorHom_comp_leibnizRight j i.hom x i.inv (𝟙 L)
  simp only [tensorHom_id] at h₁ h₂
  have h₃ : leibnizLeft (i.hom ≫ x ≫ i.inv ▷ L) (𝟙 N₁) =
      (i.hom ⊗ₘ j.hom) ≫ leibnizLeft x (𝟙 N) ≫ (i.inv ⊗ₘ j.inv) ▷ L := by
    rw [leibnizLeft_id_eq, leibnizLeft_id_eq, ← h₂]
    simp only [assoc, ← comp_whiskerRight, BraidedCategory.braiding_inv_naturality,
      BraidedCategory.braiding_naturality_assoc]
  rw [leibniz, leibniz, h₃, ← h₁, Preadditive.add_comp, Preadditive.comp_add]

variable {S S' D E : Type*} [Category* S] [Category* S'] [Category* D] [Category* E]
  [MonoidalCategory S] [MonoidalCategory S'] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory S] [BraidedCategory S'] [BraidedCategory D] [BraidedCategory E]
  [Preadditive S'] [Preadditive D] [Preadditive E] [MonoidalPreadditive D]
  {P : S ⥤ S'} [P.Braided] {Q : S ⥤ D} [Q.Braided] {G : S' ⥤ E} [G.Braided] [G.Additive] {R : D ⥤ E}
  [R.Braided] [R.Additive] {e : P ⋙ G ≅ Q ⋙ R} [NatTrans.IsMonoidal e.hom] {C : S'} {L : E}
  {l : G.obj C ⟶ L} {H ℓ : D} {h : 𝟙_ E ⟶ R.obj H} {c : ℓ ⟶ H} {T : D} {u : L ⟶ R.obj (T ⊗ ℓ)}

/-- **The Leibniz rule** for integrals of transported maps. -/
theorem exists_integratesTo_leibniz {B B₁ : S} {d : P.obj B ⟶ P.obj B ⊗ C}
    {d' : P.obj B₁ ⟶ P.obj B₁ ⊗ C} {M M₁ : D} {b : M ⟶ M ⊗ T} {b' : M₁ ⟶ M₁ ⊗ T}
    (hb : ∃ j : Q.obj B ≅ M, IntegratesTo R h c u (transportedOperator e l d)
      (j.hom ≫ b ≫ j.inv ▷ T))
    (hb' : ∃ j : Q.obj B₁ ≅ M₁, IntegratesTo R h c u (transportedOperator e l d')
      (j.hom ≫ b' ≫ j.inv ▷ T)) :
    ∃ j : Q.obj (B ⊗ B₁) ≅ M ⊗ M₁, IntegratesTo R h c u
      (transportedOperator e l (δ P B B₁ ≫ leibniz (𝟙 _) d (𝟙 _) d' ≫ μ P B B₁ ▷ C))
        (j.hom ≫ leibniz (𝟙 _) b (𝟙 _) b' ≫ j.inv ▷ T) := by
  obtain ⟨j, hj⟩ := hb
  obtain ⟨j', hj'⟩ := hb'
  refine ⟨(Functor.Monoidal.μIso Q B B₁).symm ≪≫ (j ⊗ᵢ j'), ?_⟩
  have h₁ := (hj.leibniz hj').comp (δ Q B B₁) (μ Q B B₁)
  rw [leibniz_conj] at h₁
  rw [transportedOperator_leibniz e l d d']
  convert h₁ using 1
  simp

end SatakeTheory.MainEquivalence
