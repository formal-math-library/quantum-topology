import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy

/-!
# Existence and uniqueness of the monodromies of the coend

Let `F = ∫ L ⊗ L∨` be the coend of a braided category `C` with duals in a monoidal category `Ĉ`.
Its monodromies with the objects of `C` exist, are unique and are invertible. So is its monodromy
with itself when `- ⊗ F` has a right adjoint, as it does in a closed category.

## Main results

* `TensorCat.IsDualCoend.exists_isLeftMonodromy_iff`
* `TensorCat.IsDualCoend.exists_isRightMonodromy_iff`
* `TensorCat.IsDualCoend.exists_isCoendMonodromy_iff`
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat.IsDualCoend

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal StatementNotions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  (h : IsDualCoend ι F i)

omit [LeftRigidCategory C] [BraidedCategory C] in
/-- An automorphism of `A ⊗ B` induces one of `ι A ⊗ ι B`. -/
theorem isIso_onTensor {A B : C} (t : A ⊗ B ⟶ A ⊗ B) [IsIso t] : IsIso (onTensor ι t) := by
  unfold onTensor
  infer_instance

omit [LeftRigidCategory C] in
/-- Double braidings of a strand are invertible. -/
theorem isIso_twistLeft (X A M : C) : IsIso (twistLeft X A M) := by
  unfold twistLeft
  infer_instance

omit [LeftRigidCategory C] in
/-- Double braidings of a strand are invertible. -/
theorem isIso_twistRight (A M X : C) : IsIso (twistRight A M X) := by
  unfold twistRight
  infer_instance

omit [LeftRigidCategory C] in
/-- Double braidings of a strand are invertible. -/
theorem isIso_twistMid (A M N P : C) : IsIso (twistMid A M N P) := by
  have := isIso_twistLeft M N P
  unfold twistMid
  infer_instance

attribute [local instance] isIso_onTensor isIso_twistLeft isIso_twistRight isIso_twistMid

include h

/-- **The left monodromy** of an object exists, is unique and is invertible. -/
theorem exists_isLeftMonodromy_iff (X : C) : ∃ Ω₀ : ι.obj X ⊗ F ≅ ι.obj X ⊗ F,
    ∀ Ω, IsLeftMonodromy ι F i X Ω ↔ Ω = Ω₀.hom := by
  obtain ⟨Ω₀, hΩ₀⟩ := exists_coendIso (h.whiskerLeft X)
    (fun A B => asIso (onTensor ι (twistLeft X A (ᘁB : C))))
    (fun A B f => whiskerLeft_comp_μ_map_δ ι (f ▷ (ᘁB : C))
      (twistLeft_naturality_mid X f (ᘁB : C)))
    (fun A B f => whiskerLeft_comp_μ_map_δ ι (A ◁ (ᘁf)) (twistLeft_naturality_right X A (ᘁf)))
  refine ⟨Ω₀, fun Ω => ⟨fun hΩ => ?_, ?_⟩⟩
  · exact (h.whiskerLeft X).hom_ext fun L => (hΩ.2 L).trans (hΩ₀ L).symm
  · rintro rfl
    exact ⟨h, hΩ₀⟩

/-- **The right monodromy** of an object exists, is unique and is invertible. -/
theorem exists_isRightMonodromy_iff (X : C) : ∃ Ω₀ : F ⊗ ι.obj X ≅ F ⊗ ι.obj X,
    ∀ Ω, IsRightMonodromy ι F i X Ω ↔ Ω = Ω₀.hom := by
  obtain ⟨Ω₀, hΩ₀⟩ := exists_coendIso (h.whiskerRight X)
    (fun A B => asIso (onTensor ι (twistRight A (ᘁB : C) X)))
    (fun A B f => whiskerRight_comp_μ_map_δ ι (f ▷ (ᘁB : C))
      (twistRight_naturality_left f (ᘁB : C) X))
    (fun A B f => whiskerRight_comp_μ_map_δ ι (A ◁ (ᘁf)) (twistRight_naturality_mid A (ᘁf) X))
  refine ⟨Ω₀, fun Ω => ⟨fun hΩ => ?_, ?_⟩⟩
  · exact (h.whiskerRight X).hom_ext fun L => (hΩ.2 L).trans (hΩ₀ L).symm
  · rintro rfl
    exact ⟨h, hΩ₀⟩

/-- **The monodromy of the coend with itself** exists, is unique and is invertible when `- ⊗ F` has
a right adjoint. -/
theorem exists_isCoendMonodromy_iff {G : D ⥤ D} (adj : tensorRight F ⊣ G) :
    ∃ Ω₀ : F ⊗ F ≅ F ⊗ F, ∀ Ω, IsCoendMonodromy ι F i Ω ↔ Ω = Ω₀.hom := by
  have hR := h.comp_of_adjunction adj
  have hext {Z : D} {a b : F ⊗ F ⟶ Z} (hab : ∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) :
      a = b := hR.hom_ext fun L => (h.whiskerLeft (L ⊗ (ᘁL : C))).hom_ext fun M => by
    simpa [tensorHom_def'] using hab L M
  have h1 (A B : C) : ∃ Ψ : ι.obj (A ⊗ B) ⊗ F ≅ ι.obj (A ⊗ B) ⊗ F, ∀ M : C,
      ι.obj (A ⊗ B) ◁ i M ≫ Ψ.hom =
        onTensor ι (twistMid A B M (ᘁM : C)) ≫ ι.obj (A ⊗ B) ◁ i M :=
    exists_coendIso (h.whiskerLeft (A ⊗ B))
      (fun M N => asIso (onTensor ι (twistMid A B M (ᘁN : C))))
      (fun M N f => whiskerLeft_comp_μ_map_δ ι (f ▷ (ᘁN : C))
        (twistMid_naturality_third A B f (ᘁN : C)))
      (fun M N f => whiskerLeft_comp_μ_map_δ ι (M ◁ (ᘁf)) (twistMid_naturality_fourth A B M (ᘁf)))
  choose Ψ hΨ using h1
  have hnat {A A' B B' : C} (f : A ⊗ B ⟶ A' ⊗ B') (hf : ∀ M : C,
      f ▷ (M ⊗ (ᘁM : C)) ≫ twistMid A' B' M (ᘁM : C) =
        twistMid A B M (ᘁM : C) ≫ f ▷ (M ⊗ (ᘁM : C))) :
      ι.map f ▷ F ≫ (Ψ A' B').hom = (Ψ A B).hom ≫ ι.map f ▷ F :=
    (h.whiskerLeft (A ⊗ B)).hom_ext fun M => by
      have e : ι.map f ▷ ι.obj (M ⊗ (ᘁM : C)) ≫ onTensor ι (twistMid A' B' M (ᘁM : C)) =
          onTensor ι (twistMid A B M (ᘁM : C)) ≫ ι.map f ▷ ι.obj (M ⊗ (ᘁM : C)) :=
        whiskerRight_comp_μ_map_δ ι f (hf M)
      change ι.obj (A ⊗ B) ◁ i M ≫ ι.map f ▷ F ≫ (Ψ A' B').hom =
        ι.obj (A ⊗ B) ◁ i M ≫ (Ψ A B).hom ≫ ι.map f ▷ F
      rw [whisker_exchange_assoc, hΨ, reassoc_of% hΨ A B M, whisker_exchange, reassoc_of% e]
  obtain ⟨Ω₀, hΩ₀⟩ := exists_coendIso hR (fun A B => Ψ A (ᘁB : C))
    (fun A B f => hnat _ fun M => twistMid_naturality_first f (ᘁB : C) M (ᘁM : C))
    (fun A B f => hnat _ fun M => twistMid_naturality_second A (ᘁf) M (ᘁM : C))
  have heq (L M : C) : (i L ⊗ₘ i M) ≫ Ω₀.hom =
      onTensor ι (twistMid L (ᘁL : C) M (ᘁM : C)) ≫ (i L ⊗ₘ i M) := by
    have e := hΩ₀ L
    change i L ▷ F ≫ Ω₀.hom = (Ψ L (ᘁL : C)).hom ≫ i L ▷ F at e
    rw [tensorHom_def', Category.assoc, e, reassoc_of% hΨ L (ᘁL : C) M]
  refine ⟨Ω₀, fun Ω => ⟨fun hΩ => hext fun L M => (hΩ.2.2 L M).trans (heq L M).symm, ?_⟩⟩
  rintro rfl
  exact ⟨h, fun _ _ _ => hext, heq⟩

end TensorCat.IsDualCoend
