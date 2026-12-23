import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.Lemmas.TensorCat.StrandTwist
import Canon.TensorCat.CoendMonodromy

/-!
# The monodromies of the coend are invertible

In a rigid braided category with the coend `F = ∫ X ⊗ X∨` the double braidings of one strand of
`X ⊗ X∨` with another object, and of the inner strands of two factors, are natural isomorphisms, so
they induce automorphisms of `F ⊗ X` and of `F ⊗ F`.

## Main results

* `StatementNotions.exists_rightMonodromyIso`: the right monodromy as an automorphism.
* `StatementNotions.exists_coendMonodromyIso`: the monodromy of the coend with itself as an
  automorphism.
-/

universe v₁ v₂ u₁ u₂

namespace StatementNotions

open CategoryTheory MonoidalCategory TensorCat

section Endo

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- A natural family of automorphisms of the objects `A ⊗ B∨` induces an automorphism of the
coend. -/
theorem exists_coendIso (h : IsDualCoend ι F i)
    (t : ∀ A B : C, ι.obj (A ⊗ (ᘁB : C)) ≅ ι.obj (A ⊗ (ᘁB : C)))
    (ht₁ : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      ι.map (f ▷ (ᘁB : C)) ≫ (t B B).hom = (t A B).hom ≫ ι.map (f ▷ (ᘁB : C)))
    (ht₂ : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      ι.map (A ◁ (ᘁf)) ≫ (t A A).hom = (t A B).hom ≫ ι.map (A ◁ (ᘁf))) :
    ∃ Ω : F ≅ F, ∀ L : C, i L ≫ Ω.hom = (t L L).hom ≫ i L := by
  obtain ⟨Ω, hΩ, -⟩ := h.existsUnique_endo (fun A B => (t A B).hom) ht₁ ht₂
  obtain ⟨Ω', hΩ', -⟩ := h.existsUnique_endo (fun A B => (t A B).inv)
    (fun A B f => by rw [Iso.comp_inv_eq, Category.assoc, ht₁, Iso.inv_hom_id_assoc])
    (fun A B f => by rw [Iso.comp_inv_eq, Category.assoc, ht₂, Iso.inv_hom_id_assoc])
  refine ⟨⟨Ω, Ω', h.hom_ext fun L => ?_, h.hom_ext fun L => ?_⟩, hΩ⟩
  · rw [reassoc_of% hΩ L, hΩ', Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [reassoc_of% hΩ' L, hΩ, Iso.inv_hom_id_assoc, Category.comp_id]

end Endo

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The double braiding of two objects as an automorphism. -/
private def doubleIso (X Y : C) : X ⊗ Y ≅ X ⊗ Y := β_ X Y ≪≫ β_ Y X

/-- **The right monodromy is invertible.** -/
theorem exists_rightMonodromyIso (hF : IsDualCoend (𝟭 C) F i) (X : C) :
    ∃ R : F ⊗ X ≅ F ⊗ X, IsRightMonodromy (𝟭 C) F i X R.hom := by
  let t : ∀ A B : C, (A ⊗ (ᘁB : C)) ⊗ X ≅ (A ⊗ (ᘁB : C)) ⊗ X := fun A B =>
    α_ A (ᘁB : C) X ≪≫ whiskerLeftIso A (doubleIso (ᘁB : C) X) ≪≫ (α_ A (ᘁB : C) X).symm
  have ht : ∀ A B : C, (t A B).hom = twistRight A (ᘁB : C) X := fun A B => by
    simp [t, doubleIso, twistRight]
  obtain ⟨R, hR⟩ := exists_coendIso (hF.whiskerRight X) t
    (fun A B f => by
      rw [ht, ht]
      exact twistRight_naturality_left f (ᘁB : C) X)
    (fun A B f => by
      rw [ht, ht]
      exact twistRight_naturality_mid A (ᘁf) X)
  refine ⟨R, hF, fun L => (hR L).trans ?_⟩
  rw [ht]
  simp [onTensor, twistRight]

/-- **The monodromy of the coend with itself is invertible.** -/
theorem exists_coendMonodromyIso (hF : IsDualCoend (𝟭 C) F i) :
    ∃ Ω : F ⊗ F ≅ F ⊗ F, IsCoendMonodromy (𝟭 C) F i Ω.hom := by
  have hR : IsDualCoend (tensorRight F) (F ⊗ F) fun L => i L ▷ F :=
    hF.comp_of_adjunction (tensorRightAdjunction F (Fᘁ : C))
  let t : ∀ A B M N : C, (A ⊗ B) ⊗ (M ⊗ N) ≅ (A ⊗ B) ⊗ (M ⊗ N) := fun A B M N =>
    α_ A B (M ⊗ N) ≪≫ whiskerLeftIso A ((α_ B M N).symm ≪≫ whiskerRightIso (doubleIso B M) N ≪≫
      α_ B M N) ≪≫ (α_ A B (M ⊗ N)).symm
  have ht : ∀ A B M N : C, (t A B M N).hom = twistMid A B M N := fun A B M N => by
    simp [t, doubleIso, twistMid, twistLeft]
  have h1 : ∀ A B : C, ∃ Ψ : (A ⊗ B) ⊗ F ≅ (A ⊗ B) ⊗ F, ∀ M : C,
      (A ⊗ B) ◁ i M ≫ Ψ.hom = twistMid A B M (ᘁM : C) ≫ (A ⊗ B) ◁ i M := fun A B => by
    obtain ⟨Ψ, hΨ⟩ := exists_coendIso (hF.whiskerLeft (A ⊗ B)) (fun M N => t A B M (ᘁN : C))
      (fun M N f => by
        rw [ht, ht]
        exact twistMid_naturality_third A B f (ᘁN : C))
      (fun M N f => by
        rw [ht, ht]
        exact twistMid_naturality_fourth A B M (ᘁf))
    exact ⟨Ψ, fun M => (hΨ M).trans (by rw [ht]; rfl)⟩
  choose Ψ hΨ using h1
  have hext : ∀ (A : C) {Z : C} {a b : A ⊗ F ⟶ Z}, (∀ M, A ◁ i M ≫ a = A ◁ i M ≫ b) → a = b :=
    fun A _ _ _ h => (hF.whiskerLeft A).hom_ext h
  obtain ⟨Ω, hΩ⟩ := exists_coendIso hR (fun A B => Ψ A (ᘁB : C))
    (fun A B f => hext _ fun M => by
      change (A ⊗ (ᘁB : C)) ◁ i M ≫ (f ▷ (ᘁB : C)) ▷ F ≫ (Ψ B (ᘁB : C)).hom =
        (A ⊗ (ᘁB : C)) ◁ i M ≫ (Ψ A (ᘁB : C)).hom ≫ (f ▷ (ᘁB : C)) ▷ F
      rw [whisker_exchange_assoc, hΨ, reassoc_of% hΨ A (ᘁB : C) M, whisker_exchange,
        reassoc_of% twistMid_naturality_first f (ᘁB : C) M (ᘁM : C)])
    (fun A B f => hext _ fun M => by
      change (A ⊗ (ᘁB : C)) ◁ i M ≫ (A ◁ (ᘁf)) ▷ F ≫ (Ψ A (ᘁA : C)).hom =
        (A ⊗ (ᘁB : C)) ◁ i M ≫ (Ψ A (ᘁB : C)).hom ≫ (A ◁ (ᘁf)) ▷ F
      rw [whisker_exchange_assoc, hΨ, reassoc_of% hΨ A (ᘁB : C) M, whisker_exchange,
        reassoc_of% twistMid_naturality_second A (ᘁf) M (ᘁM : C)])
  refine ⟨Ω, hF, fun Z a b hab => hR.hom_ext fun L => hext _ fun M => ?_, fun L M => ?_⟩
  · have := hab L M
    rwa [tensorHom_def', Category.assoc, Category.assoc] at this
  · have e : (i L ⊗ₘ i M) ≫ Ω.hom = twistMid L (ᘁL : C) M (ᘁM : C) ≫ (i L ⊗ₘ i M) := by
      rw [tensorHom_def', Category.assoc, hΩ, reassoc_of% hΨ L (ᘁL : C) M]
    refine e.trans ?_
    simp [onTensor, twistMid, twistLeft]

end StatementNotions
