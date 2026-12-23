import Canon.Lemmas.MainEquivalence.Deformations.ContinuedOperators

/-!
# Operators from maps of values

Let two objects `A` and `A'` act on an object `F` by tensor products, and let a map join the two
values.  If the unit maps to `A`, this is a map from `F` to itself with coefficients in `A'`.  For
two objects that act in turn, the Leibniz rule adds the map of the first object to that of the
second one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valueOperator`: maps of values as maps with coefficients.
* `SatakeTheory.MainEquivalence.map_valueOperator`: braided functors keep them.
* `SatakeTheory.MainEquivalence.exists_leibniz_eq`: objects that act in turn.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A map `k` between the values of two objects on `F`, as a map with coefficients. -/
def valueOperator {A A' F K K' : C} (u : 𝟙_ C ⟶ A) (α : A ⊗ F ⟶ K) (k : K ⟶ K')
    (α' : A' ⊗ F ≅ K') : F ⟶ F ⊗ A' :=
  (λ_ F).inv ≫ u ▷ F ≫ α ≫ k ≫ α'.inv ≫ (β_ A' F).hom

/-- Braided functors keep these maps. -/
theorem map_valueOperator {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (P : C ⥤ D) [P.Braided] {A A' F K K' : C} (u : 𝟙_ C ⟶ A) (α : A ⊗ F ⟶ K) (k : K ⟶ K')
    (α' : A' ⊗ F ≅ K') : P.map (valueOperator u α k α') ≫ δ P F A' =
      valueOperator (ε P ≫ P.map u) (μ P A F ≫ P.map α) (P.map k)
        (Functor.Monoidal.μIso P A' F ≪≫ P.mapIso α') := by
  simp [valueOperator, Functor.map_braiding]

/-- The same map between isomorphic objects. -/
theorem valueOperator_of_iso {A A' F K K' A₁ A₁' F₁ : C} (u : 𝟙_ C ⟶ A) (α : A ⊗ F ⟶ K)
    (k : K ⟶ K') (α' : A' ⊗ F ≅ K') (a : A ≅ A₁) (a' : A' ≅ A₁') (f : F ≅ F₁) :
    f.inv ≫ valueOperator u α k α' ≫ (f.hom ⊗ₘ a'.hom) = valueOperator (u ≫ a.hom)
      ((a.inv ⊗ₘ f.inv) ≫ α) k ((a'.symm ⊗ᵢ f.symm) ≪≫ α') := by
  have h : u ▷ F₁ ≫ a.hom ▷ F₁ ≫ (a.inv ⊗ₘ f.inv) = 𝟙_ C ◁ f.inv ≫ u ▷ F := by
    rw [tensorHom_def, hom_inv_whiskerRight_assoc, whisker_exchange]
  simp [valueOperator, reassoc_of% h]

/-- **The Leibniz rule for the values of two objects that act in turn** on `F`: here `g` is the map
of the first one, and `d` is a map of their tensor products. -/
theorem exists_leibniz_eq [Preadditive C] {V A A' F K K' N N' : C}
    (u : 𝟙_ C ≅ A) (α : A ⊗ F ≅ K) (α' : A' ⊗ F ≅ K') (γ : V ⊗ K ≅ N) (γ' : V ⊗ K' ≅ N')
    {k : K ⟶ K'} {g d₁ : N ⟶ N'} (hg : γ.hom ≫ g = V ◁ k ≫ γ'.hom) {d : V ⊗ A ⟶ V ⊗ A'}
    (hd : ((α_ V A F).hom ≫ V ◁ α.hom ≫ γ.hom) ≫ d₁ =
      d ▷ F ≫ (α_ V A' F).hom ≫ V ◁ α'.hom ≫ γ'.hom) :
    ∃ (p : V ⊗ F ≅ N) (q : N' ≅ (V ⊗ F) ⊗ A'),
      leibniz (𝟙 V) ((ρ_ V).inv ≫ V ◁ u.hom ≫ d) (𝟙 F) (valueOperator u.hom α.hom k α') =
        p.hom ≫ (g + d₁) ≫ q.hom := by
  refine ⟨whiskerRightIso ((ρ_ V).symm ≪≫ whiskerLeftIso V u) F ≪≫ α_ V A F ≪≫
      whiskerLeftIso V α ≪≫ γ, γ'.symm ≪≫ whiskerLeftIso V (α'.symm ≪≫ β_ A' F) ≪≫
        (α_ V F A').symm, ?_⟩
  have hx : leibnizLeft ((ρ_ V).inv ≫ V ◁ u.hom ≫ d) (𝟙 F) =
      ((ρ_ V).inv ≫ V ◁ u.hom ≫ d) ▷ F ≫ (α_ V A' F).hom ≫ V ◁ (β_ A' F).hom ≫
        (α_ V F A').inv := by
    rw [← cancel_mono (α_ V F A').hom, leibnizLeft_id_comp_associator]
    simp
  simp only [assoc] at hd
  rw [leibniz, add_comm, leibnizRight_id, hx, Preadditive.add_comp, Preadditive.comp_add]
  congr 1
  · simp [valueOperator, reassoc_of% hg]
  · simp [reassoc_of% (Iso.eq_inv_comp _).2 hd]

end SatakeTheory.MainEquivalence
