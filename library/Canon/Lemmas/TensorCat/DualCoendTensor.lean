import Canon.Lemmas.TensorCat.DualCoend

/-!
# The coend of `X ⊗ X∨` tensored with an object that has a dual

Tensoring with an object that has a dual is an adjoint functor, so that it preserves the coend
`F = ∫ X ⊗ X∨`.

* `TensorCat.IsDualCoend.existsUnique_whiskerRight_comp`: if `W` has a right dual, `F ⊗ W` with
  the morphisms `i_L ⊗ W` is the coend of `(X ⊗ X∨) ⊗ W`.
* `TensorCat.IsDualCoend.existsUnique_whiskerLeft_comp`: if `W` has a left dual, `W ⊗ F` with
  the morphisms `W ⊗ i_L` is the coend of `W ⊗ (X ⊗ X∨)`.
* `TensorCat.IsDualCoend.existsUnique_tensorHom_comp`: in a rigid category, `F ⊗ F` with the
  morphisms `i_X ⊗ i_Y` is the coend of `(X ⊗ X∨) ⊗ (Y ⊗ Y∨)` in the two variables.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- If `W` has a right dual, the morphisms `i_L ⊗ W` out of the coend are jointly
epimorphic. -/
theorem IsDualCoend.whiskerRight_hom_ext (h : IsDualCoend ι F i) (W W' : D) [ExactPairing W W']
    {Z : D} {k₁ k₂ : F ⊗ W ⟶ Z} (hk : ∀ L : C, i L ▷ W ≫ k₁ = i L ▷ W ≫ k₂) : k₁ = k₂ := by
  apply (tensorRightHomEquiv F W W' Z).injective
  refine h.hom_ext fun L => ?_
  apply (tensorRightHomEquiv _ W W' Z).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hk L

/-- If `W` has a right dual, the object `F ⊗ W` with the morphisms `i_L ⊗ W` is the coend of
`(X ⊗ X∨) ⊗ W`: every family of morphisms `(L ⊗ L∨) ⊗ W ⟶ Z` that is dinatural in `L` factors
through them, in one way. -/
theorem IsDualCoend.existsUnique_whiskerRight_comp (h : IsDualCoend ι F i) (W W' : D)
    [ExactPairing W W'] {Z : D} (g : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⊗ W ⟶ Z)
    (hg : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      ι.map (f ▷ (ᘁB : C)) ▷ W ≫ g B = ι.map (A ◁ (ᘁf)) ▷ W ≫ g A) :
    ∃! k : F ⊗ W ⟶ Z, ∀ L : C, i L ▷ W ≫ k = g L := by
  have hd : IsDinaturalDual ι fun L => tensorRightHomEquiv _ W W' Z (g L) := by
    intro A B f
    apply (tensorRightHomEquiv _ W W' Z).symm.injective
    rw [tensorRightHomEquiv_symm_naturality, tensorRightHomEquiv_symm_naturality,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hg f
  obtain ⟨k', hk', -⟩ := h.2 _ hd
  refine ⟨(tensorRightHomEquiv F W W' Z).symm k', fun L => ?_, fun k₂ hk₂ => ?_⟩
  · rw [← tensorRightHomEquiv_symm_naturality, hk', Equiv.symm_apply_apply]
  · refine h.whiskerRight_hom_ext W W' fun L => ?_
    rw [hk₂ L, ← tensorRightHomEquiv_symm_naturality, hk', Equiv.symm_apply_apply]

/-- If `W` has a left dual, the object `W ⊗ F` with the morphisms `W ⊗ i_L` is the coend of
`W ⊗ (X ⊗ X∨)`: every family of morphisms `W ⊗ (L ⊗ L∨) ⟶ Z` that is dinatural in `L` factors
through them, in one way. -/
theorem IsDualCoend.existsUnique_whiskerLeft_comp (h : IsDualCoend ι F i) (V W : D)
    [ExactPairing V W] {Z : D} (g : ∀ L : C, W ⊗ ι.obj (L ⊗ (ᘁL : C)) ⟶ Z)
    (hg : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      W ◁ ι.map (f ▷ (ᘁB : C)) ≫ g B = W ◁ ι.map (A ◁ (ᘁf)) ≫ g A) :
    ∃! k : W ⊗ F ⟶ Z, ∀ L : C, W ◁ i L ≫ k = g L := by
  have hd : IsDinaturalDual ι fun L => tensorLeftHomEquiv _ V W Z (g L) := by
    intro A B f
    apply (tensorLeftHomEquiv _ V W Z).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, tensorLeftHomEquiv_symm_naturality,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hg f
  obtain ⟨k', hk', huniq⟩ := h.2 _ hd
  refine ⟨(tensorLeftHomEquiv F V W Z).symm k', fun L => ?_, fun k₂ hk₂ => ?_⟩
  · rw [← tensorLeftHomEquiv_symm_naturality, hk', Equiv.symm_apply_apply]
  · have h2 : tensorLeftHomEquiv F V W Z k₂ = k' := huniq _ fun L => by
      apply (tensorLeftHomEquiv _ V W Z).symm.injective
      rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hk₂ L
    rw [← h2, Equiv.symm_apply_apply]

/-- If the coend `F` has a left dual and the objects of `Ĉ` have right duals, as in a rigid
category, the object `F ⊗ F` with the morphisms `i_X ⊗ i_Y` is the coend of
`(X ⊗ X∨) ⊗ (Y ⊗ Y∨)` in the two variables: every family of morphisms
`(X ⊗ X∨) ⊗ (Y ⊗ Y∨) ⟶ Z` that is dinatural in `X` and in `Y` factors through them, in one
way. -/
theorem IsDualCoend.existsUnique_tensorHom_comp [RightRigidCategory D] [HasLeftDual F]
    (h : IsDualCoend ι F i) {Z : D}
    (t : ∀ X Y : C, ι.obj (X ⊗ (ᘁX : C)) ⊗ ι.obj (Y ⊗ (ᘁY : C)) ⟶ Z)
    (ht₁ : ∀ ⦃A B : C⦄ (f : A ⟶ B) (Y : C),
      ι.map (f ▷ (ᘁB : C)) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ t B Y =
        ι.map (A ◁ (ᘁf)) ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ t A Y)
    (ht₂ : ∀ (X : C) ⦃A B : C⦄ (f : A ⟶ B),
      ι.obj (X ⊗ (ᘁX : C)) ◁ ι.map (f ▷ (ᘁB : C)) ≫ t X B =
        ι.obj (X ⊗ (ᘁX : C)) ◁ ι.map (A ◁ (ᘁf)) ≫ t X A) :
    ∃! ω : F ⊗ F ⟶ Z, ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = t X Y := by
  choose k hk huniq using fun Y : C =>
    h.existsUnique_whiskerRight_comp (ι.obj (Y ⊗ (ᘁY : C))) ((ι.obj (Y ⊗ (ᘁY : C)))ᘁ : D)
      (fun X => t X Y) (fun A B f => ht₁ f Y)
  have hkd : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      F ◁ ι.map (f ▷ (ᘁB : C)) ≫ k B = F ◁ ι.map (A ◁ (ᘁf)) ≫ k A := by
    intro A B f
    refine h.whiskerRight_hom_ext (ι.obj (A ⊗ (ᘁB : C))) ((ι.obj (A ⊗ (ᘁB : C)))ᘁ : D)
      fun X => ?_
    rw [← whisker_exchange_assoc, hk, ← whisker_exchange_assoc, hk]
    exact ht₂ X f
  obtain ⟨ω, hω, hωuniq⟩ := h.existsUnique_whiskerLeft_comp (ᘁF) F k hkd
  refine ⟨ω, fun X Y => ?_, fun ω₂ hω₂ => hωuniq ω₂ fun Y => ?_⟩
  · rw [MonoidalCategory.tensorHom_def, Category.assoc, hω, hk]
  · refine (huniq Y _ fun X => ?_).symm ▸ rfl
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def]
    exact hω₂ X Y

end TensorCat
