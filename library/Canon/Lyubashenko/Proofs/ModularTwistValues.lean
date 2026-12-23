import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.Pivotal.Ribbon
import Canon.TensorCat.CoendTwist
import Canon.TensorCat.ThreeModular

/-!
# The twist values of the integral of a modular category

In a 2-modular category the loop coloured by the integral `μ` encircles the object `X` as
`λ^(±1) ν_X^(∓1)`. At the unit object this says that the twist and its inverse have the values `λ`
and `λ⁻¹` on `μ`, and so on every element of the coend over it.

## Main results

* `TensorCat.IsRightMonodromy.eq_id`: the monodromy with the unit object is trivial.
* `TensorCat.IsModularIntegral.comp_twist`: the two values.
-/

universe v u v₁ u₁ w

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- The right monodromy with the unit object is the identity. -/
theorem IsRightMonodromy.eq_id {ι : C ⥤ D} [ι.Monoidal] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {Ω : F ⊗ ι.obj (𝟙_ C) ⟶ F ⊗ ι.obj (𝟙_ C)}
    (h : IsRightMonodromy ι F i (𝟙_ C) Ω) : Ω = 𝟙 _ := by
  rw [← cancel_epi ((ρ_ F).inv ≫ F ◁ ε ι)]
  refine h.1.hom_ext fun L => ?_
  have h1 := h.2 L
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right] at h1
  have h2 : i L ▷ ι.obj (𝟙_ C) ≫ Ω = i L ▷ ι.obj (𝟙_ C) := by simpa [onTensor] using h1
  rw [Category.assoc, Category.comp_id, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    h2, whisker_exchange, ← rightUnitor_inv_naturality_assoc]

omit [BraidedCategory C] [RigidCategory C] in
/-- An endomorphism of the unit object beside an object of the image of a functor. -/
theorem leftUnitor_map_whiskerRight (ι : C ⥤ D) [ι.Monoidal] (a : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (ι.obj (𝟙_ C))).inv ≫ (ε ι ≫ ι.map a ≫ η ι) ▷ ι.obj (𝟙_ C) ≫ (λ_ _).hom = ι.map a := by
  rw [← cancel_epi (ε ι), leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc]
  simp [← unitors_equal]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Abelian D]

/-- In a 2-modular category whose coend comes from the category, an element over the integral
`μ` has the values `λ` and `λ⁻¹` at the twist and its inverse. -/
theorem IsModularIntegral.comp_twist {ι : C ⥤ D} [ι.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : ι.obj F ⊗ ι.obj F ⟶ 𝟙_ D} {f : D} {π : ι.obj F ⟶ f}
    {μ : 𝟙_ D ⟶ f} {l : kˣ}
    (h : IsModularIntegral k ι θ (ι.obj F) (fun X => ι.map (i X)) w π μ l)
    (hF : IsDualCoend (𝟭 C) F i) {e : F ⟶ 𝟙_ C} (he : IsCoendCounit (𝟭 C) F i e)
    {σ : 𝟙_ C ⟶ F} (hσ : ε ι ≫ ι.map σ ≫ π = μ) {T T' : F ⟶ F} (hT : IsCoendTwist θ hF T)
    (hT' : IsCoendTwist θ.symm hF T') :
    σ ≫ T ≫ e = (l : k) • 𝟙 (𝟙_ C) ∧ σ ≫ T' ≫ e = ((l⁻¹ : kˣ) : k) • 𝟙 (𝟙_ C) := by
  obtain ⟨⟨hN, hι, -⟩, hF', m, mf, ε', εf, N, S, hm, hmf, hε', rfl, hμ, hNi, hNS, hX⟩ := h
  have := hι.faithful
  obtain ⟨Ω, E, hΩ, hE, h1, h2⟩ := hX (𝟙_ C)
  obtain rfl := hΩ.eq_id
  have e1 : π ≫ εf = ι.map e ≫ η ι := hF'.hom_ext fun L => by
    refine (hε'.2 L).trans ?_
    rw [← ι.map_comp_assoc]
    exact congrArg (ι.map · ≫ η ι) ((he.2 L).trans (by simp)).symm
  have e2 : N = ι.map T := hF'.hom_ext fun L => by
    rw [hNi L, ← ι.map_comp, ← ι.map_comp]
    exact congrArg ι.map (hT L).symm
  have e3 : T' ≫ T = 𝟙 F := hF.hom_ext fun L => by
    change i L ≫ T' ≫ T = i L ≫ 𝟙 F
    rw [reassoc_of% hT' L, hT L, ← comp_whiskerRight_assoc]
    simp
  subst e2
  have key : ∀ (A : F ⟶ F) (B : f ⟶ f), ι.map A ≫ π = π ≫ B →
      (λ_ (ι.obj (𝟙_ C))).inv ≫ (μ ≫ B) ▷ ι.obj (𝟙_ C) ≫ E = ι.map (σ ≫ A ≫ e) := fun A B hAB => by
    subst hσ
    rw [Category.assoc, Category.assoc, ← hAB]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hE, Category.id_comp, e1, ← leftUnitor_map_whiskerRight]
    simp
  have hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := hN.1.1.app_unit
  have hθ' : θ.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
    simpa [hθ] using θ.hom_inv_id_app (𝟙_ C)
  have hNS' : ι.map T' ≫ π = π ≫ S.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hNS, ← ι.map_comp_assoc, e3, ι.map_id, Category.id_comp]
  exact ⟨ι.map_injective ((key T S.hom hNS).symm.trans (by rw [h1, hθ'])),
    ι.map_injective ((key T' S.inv hNS').symm.trans (by rw [h2, hθ]))⟩

end TensorCat
