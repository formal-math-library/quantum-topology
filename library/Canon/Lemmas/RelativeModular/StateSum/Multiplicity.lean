/-
The multiplicative law of a state sum weight, over triples of degrees with sum zero.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives

/-!
# The multiplicative law over multiplicity spaces

The source states the multiplicative law of a weight for three degrees whose sum is zero, with the
multiplicity space of three objects, the morphisms from the unit object to their product.  By
duality this is the law over the morphisms from one simple object to a product of two.

## Main results

* `RelativeModular.isStateSumWeight_iff_multiplicity`
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- Morphisms from the dual of an object are morphisms from the unit object to a product with it. -/
theorem finrank_hom_rightDual (V W : C) :
    Module.finrank k ((Vᘁ : C) ⟶ W) = Module.finrank k (𝟙_ C ⟶ V ⊗ W) :=
  LinearEquiv.finrank_eq
    { toFun := fun f => tensorLeftHomEquiv (𝟙_ C) V (Vᘁ : C) W ((ρ_ _).hom ≫ f)
      invFun := fun f => (ρ_ _).inv ≫ (tensorLeftHomEquiv (𝟙_ C) V (Vᘁ : C) W).symm f
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_add' := fun f g => by simp [tensorLeftHomEquiv]
      map_smul' := fun c f => by simp [tensorLeftHomEquiv] }

variable [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}

/-- A member of a generic degree has a dual member in the opposite degree, with the same weight. -/
private theorem exists_dual_member {b : C → k}
    (hi : ∀ V W : C, IsGenericSimple k 𝒞 X V → (V ≅ W) → b V = b W)
    (hd : ∀ V : C, IsGenericSimple k 𝒞 X V → b (Vᘁ : C) = b V) (A : RepresentativeSystem k 𝒞 X)
    {g : G} (hg : g ∉ X) {V : C} (hV : V ∈ A.reps g) :
    -g ∉ X ∧ ∃ W ∈ A.reps (-g), b W = b V ∧ ∀ Y : C,
      Module.finrank k (W ⟶ Y) = Module.finrank k (𝟙_ C ⟶ V ⊗ Y) ∧
      Module.finrank k (V ⟶ Y) = Module.finrank k (𝟙_ C ⟶ W ⊗ Y) := by
  obtain ⟨d, hA⟩ := A.exists_isRelativeSpherical
  obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_dual g V hV
  have hg' : -g ∉ X := fun h => hg (hA.small.1.subset (Set.mem_neg.2 h))
  have hVs : IsGenericSimple k 𝒞 X V := ⟨(A.mem g V hV).2, g, hg, (A.mem g V hV).1⟩
  have hWs : IsGenericSimple k 𝒞 X W := ⟨(A.mem _ W hW).2, -g, hg', (A.mem _ W hW).1⟩
  let p : ExactPairing W ((Vᘁ : C)ᘁ : C) := exactPairingCongrLeft e.symm
  let e' : V ≅ (Wᘁ : C) := PivotalCategoryB.pivotalIso V ≪≫ rightDualIso p inferInstance
  refine ⟨hg', W, hW, (hi W _ hWs e.symm).trans (hd V hVs), fun Y => ⟨?_, ?_⟩⟩
  · rw [← finrank_hom_rightDual]
    exact (Linear.homCongr k e.symm (Iso.refl Y)).finrank_eq
  · rw [← finrank_hom_rightDual]
    exact (Linear.homCongr k e' (Iso.refl Y)).finrank_eq

/-- The multiplicative law of a state sum weight in the form of the source: for generic degrees with
`g + g₁ + g₂ = 0` and `V` of degree `g`, the weight `b V` is the sum of the `b V₁ * b V₂` times the
dimension of the multiplicity space of `V`, `V₁`, `V₂`. -/
theorem isStateSumWeight_iff_multiplicity {b : C → k} : IsStateSumWeight k 𝒞 X b ↔
    (∀ V W : C, IsGenericSimple k 𝒞 X V → (V ≅ W) → b V = b W) ∧
    (∀ V : C, IsGenericSimple k 𝒞 X V → b (Vᘁ : C) = b V) ∧
    ∀ (A : RepresentativeSystem k 𝒞 X) (g g₁ g₂ : G) (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X), g ∉ X →
      g + g₁ + g₂ = 0 → ∀ V ∈ A.reps g,
        b V = ∑ V₁ ∈ (A.finite g₁ h₁).toFinset, ∑ V₂ ∈ (A.finite g₂ h₂).toFinset,
          b V₁ * b V₂ * (Module.finrank k (𝟙_ C ⟶ V ⊗ V₁ ⊗ V₂) : k) := by
  refine ⟨fun h => ⟨h.eq_of_iso, h.rightDual, fun A g g₁ g₂ h₁ h₂ hg h0 V hV => ?_⟩,
    fun ⟨hi, hd, h⟩ => ⟨hi, hd, fun A g₁ g₂ h₁ h₂ hg V hV => ?_⟩⟩
  · obtain ⟨hn, W, hW, hb, hf⟩ := exists_dual_member h.eq_of_iso h.rightDual A hg hV
    have hg' : -g = g₁ + g₂ := neg_eq_of_add_eq_zero_right (by rw [← add_assoc, h0])
    rw [← hb, h.fusion A g₁ g₂ h₁ h₂ (hg' ▸ hn) W (hg' ▸ hW)]
    simp only [hf]
  · obtain ⟨hn, W, hW, hb, hf⟩ := exists_dual_member hi hd A hg hV
    rw [← hb, h A _ g₁ g₂ h₁ h₂ hn (by abel) W hW]
    simp only [hf]

end RelativeModular
