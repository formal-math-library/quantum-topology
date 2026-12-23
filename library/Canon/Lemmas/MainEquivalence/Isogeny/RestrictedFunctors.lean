import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Functors restricted to full subcategories

Universal arrows and invariant maps on full subcategories compared with those in the categories, as
for half-twisted crystals among all crystals on gerbes of square roots.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_of_negated`: universal arrows.
* `SatakeTheory.MainEquivalence.restrictedIso`: isomorphisms of functors.
* `SatakeTheory.MainEquivalence.bijective_sum_of_fullyFaithful`: families of invariant maps.
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {i : C' ⥤ C} [i.Full] [i.Faithful] {j : D' ⥤ D} {T : D ⥤ C} {T' : D' ⥤ C'}
  (α : T' ⋙ i ≅ j ⋙ T)

/-- Let involutions of two categories be minus one on full subcategories, through which the maps
that they negate factor. Then **universal arrows in the subcategories are universal**. -/
theorem isUniversalArrowTo_of_negated [Preadditive C] [Preadditive D] [j.Full] [T.Additive]
    (h2 : ∀ X : C, IsIso (𝟙 X + 𝟙 X)) {s : ∀ X : C, X ⟶ X}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), f ≫ s Y = s X ≫ f) (hi : ∀ M, s (i.obj M) = -𝟙 _)
    {t : ∀ Y : D, Y ⟶ Y} (ht : ∀ Y, t Y ≫ t Y = 𝟙 Y) (hT : ∀ Y, T.map (t Y) = s (T.obj Y))
    (hj : ∀ {N Y} (f : j.obj N ⟶ Y), f ≫ t Y = -f)
    (h : ∀ Y, ∃ (B : D') (a : j.obj B ⟶ Y) (r : Y ⟶ j.obj B), ∀ {X} (f : X ⟶ Y), f ≫ t Y = -f →
      f ≫ r ≫ a = f) {M : C'} {N : D'} {v : M ⟶ T'.obj N} (hv : T'.IsUniversalArrowTo v) :
    T.IsUniversalArrowTo (i.map v ≫ α.hom.app N) := fun Y => by
  obtain ⟨B, a, r, h⟩ := h Y
  have he (φ : N ⟶ B) : (i.map v ≫ α.hom.app N) ≫ T.map (j.map φ) =
      i.map (v ≫ T'.map φ) ≫ α.hom.app B := by
    have := α.hom.naturality φ
    dsimp at this
    rw [Category.assoc, ← this, i.map_comp, Category.assoc]
  refine ⟨fun φ φ' hφ => ?_, fun ψ => ?_⟩
  · dsimp only at hφ
    obtain ⟨φ₁, hφ₁⟩ := j.map_surjective (φ ≫ r)
    obtain ⟨φ₂, hφ₂⟩ := j.map_surjective (φ' ≫ r)
    have h₁ : φ₁ = φ₂ := (hv B).1 (i.map_injective ((cancel_mono (α.hom.app B)).1 (by
      rw [← he, ← he, hφ₁, hφ₂, T.map_comp, T.map_comp, ← Category.assoc, hφ, Category.assoc])))
    rw [← h φ (hj φ), ← h φ' (hj φ'), ← Category.assoc, ← Category.assoc, ← hφ₁, ← hφ₂, h₁]
  · obtain ⟨ψ', hψ'⟩ := i.map_surjective (ψ ≫ T.map r ≫ α.inv.app B)
    obtain ⟨φ, rfl⟩ := (hv B).2 ψ'
    refine ⟨j.map φ ≫ a, ?_⟩
    dsimp only at hψ' ⊢
    have h₁ : (𝟙 Y - t Y) ≫ r ≫ a = 𝟙 Y - t Y := h _ (by
      rw [Preadditive.sub_comp, ht, Category.id_comp, neg_sub])
    have h₂ : ψ ≫ (𝟙 _ - s (T.obj Y)) = (𝟙 _ + 𝟙 _) ≫ ψ := by
      rw [Preadditive.comp_sub, hs, hi, Preadditive.neg_comp, sub_neg_eq_add, Preadditive.add_comp,
        Category.comp_id, Category.id_comp]
    have := h2 (i.obj M)
    have h₃ : ψ ≫ T.map r ≫ T.map a = ψ := (cancel_epi (𝟙 (i.obj M) + 𝟙 _)).1 (by
      rw [← Category.assoc, ← h₂, ← hT, ← T.map_id, ← T.map_sub, Category.assoc, ← T.map_comp,
        ← T.map_comp, h₁])
    rw [T.map_comp, ← Category.assoc, he, hψ']
    simpa using h₃

section Iso

variable {S : C ⥤ C} {S' : C' ⥤ C'} (β : S' ⋙ i ≅ i ⋙ S) (ν : T ⋙ S ≅ T)

/-- An isomorphism of functors restricted to full subcategories. -/
def restrictedIso : T' ⋙ S' ≅ T' :=
  Functor.fullyFaithfulCancelRight i (Functor.isoWhiskerLeft T' β ≪≫ Functor.isoWhiskerRight α S ≪≫
    Functor.isoWhiskerLeft j ν ≪≫ α.symm)

theorem map_restrictedIso_hom_app (N : D') : i.map ((restrictedIso α β ν).hom.app N) ≫ α.hom.app N =
    β.hom.app (T'.obj N) ≫ S.map (α.hom.app N) ≫ ν.hom.app (j.obj N) := by
  simp [restrictedIso]

/-- An inverse that comes from an isomorphism with the identity restricts to such an inverse. -/
theorem exists_comp_restrictedIso_eq_id (τ : 𝟭 C ≅ S)
    (h : ∀ N, τ.hom.app (T.obj N) ≫ ν.hom.app N = 𝟙 _) :
    ∃ τ' : 𝟭 C' ≅ S', ∀ N, τ'.hom.app _ ≫ (restrictedIso α β ν).hom.app N = 𝟙 _ := by
  refine ⟨Functor.fullyFaithfulCancelRight i (Functor.isoWhiskerLeft i τ ≪≫ β.symm), fun N =>
    i.map_injective ((cancel_mono (α.hom.app N)).1 ?_)⟩
  have hα := τ.hom.naturality_assoc (α.hom.app N) (ν.hom.app (j.obj N))
  rw [i.map_comp, Category.assoc, map_restrictedIso_hom_app]
  simpa [h] using hα.symm

end Iso

variable [Preadditive C] [Preadditive C'] [i.Additive] {Ξ : Type*} [Fintype Ξ] {S : Ξ → C ⥤ C}
  {S' : Ξ → C' ⥤ C'} (β : ∀ ξ, S' ξ ⋙ i ≅ i ⋙ S ξ) (ν : ∀ ξ, T ⋙ S ξ ≅ T) {Γ : Type*}
  {ρ : Γ → ∀ B : C, B ⟶ B} {ρ' : Γ → ∀ B : C', B ⟶ B}

/-- **Families of invariant maps** in a full subcategory. -/
theorem bijective_sum_of_fullyFaithful (hρ : ∀ z B, i.map (ρ' z B) = ρ z (i.obj B))
    (hnat : ∀ z {A B : C} (f : A ⟶ B), f ≫ ρ z B = ρ z A ≫ f) {M A : C'} {N : D'}
    {v : M ⟶ T'.obj N}
    (h : Function.Bijective fun g : ∀ ξ, {g : i.obj A ⟶ (S ξ).obj (i.obj M) //
      ∀ z, g ≫ ρ z _ = g} =>
        ∑ ξ, (g ξ).1 ≫ (S ξ).map (i.map v ≫ α.hom.app N) ≫ (ν ξ).hom.app (j.obj N)) :
    Function.Bijective fun g : ∀ ξ, {g : A ⟶ (S' ξ).obj M // ∀ z, g ≫ ρ' z _ = g} =>
      ∑ ξ, (g ξ).1 ≫ (S' ξ).map v ≫ (restrictedIso α (β ξ) (ν ξ)).hom.app N := by
  let E (ξ : Ξ) : {g : A ⟶ (S' ξ).obj M // ∀ z, g ≫ ρ' z _ = g} ≃
      {g : i.obj A ⟶ (S ξ).obj (i.obj M) // ∀ z, g ≫ ρ z _ = g} :=
    ((Functor.FullyFaithful.ofFullyFaithful i).homEquiv.trans
      ((β ξ).app M).homToEquiv).subtypeEquiv fun g => forall_congr' fun z => by
        simp only [Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, Iso.homToEquiv_apply,
          Iso.app_hom, Category.assoc]
        rw [hnat]
        change _ ↔ i.map g ≫ ρ z (i.obj _) ≫ _ = _
        rw [← hρ, ← Category.assoc, ← i.map_comp, cancel_mono, i.map_injective.eq_iff]
  refine (Function.Bijective.of_comp_iff' (((α.app N).homToEquiv (Z := i.obj A)).bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful i).homEquiv.bijective) _).1 ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    (h.comp (Equiv.piCongrRight E).bijective)
  have hβ (ξ : Ξ) {Z : C} (a : (S ξ).obj (i.obj (T'.obj N)) ⟶ Z) :
      i.map ((S' ξ).map v) ≫ (β ξ).hom.app _ ≫ a = (β ξ).hom.app M ≫ (S ξ).map (i.map v) ≫ a :=
    (β ξ).hom.naturality_assoc v a
  simp [E, Preadditive.sum_comp, map_restrictedIso_hom_app, hβ]

end SatakeTheory.MainEquivalence

end
