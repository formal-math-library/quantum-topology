import Canon.Lemmas.StatementNotions.WebsterWilliamson.GysinSequence

/-!
# Splitting a triangle by a morphism of higher degree

A distinguished triangle `M ⟶ R ⟶ C` splits if a morphism `N ⟶ R` is invertible onto `C`. In the
applications `N` is `M⟦-d⟧` and the morphism is given by one of degree `d` from `M` to `R`, of which
all others are multiples.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Scalars

/-- An isomorphism replaces the image of the middle object of a composite. -/
theorem isIso_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z : C} {W : D}
    (f : X ⟶ Y) (a : Y ⟶ Z) (θ : F.obj Y ≅ W) {g : F.obj X ⟶ W} (h : F.map f ≫ θ.hom = g)
    (hg : IsIso (g ≫ θ.inv ≫ F.map a)) : IsIso (F.map (f ≫ a)) := by
  simpa [← h] using hg

/-- Morphisms that are multiples of one, between isomorphic objects. -/
theorem exists_eq_smul_of_iso {k C : Type*} [Ring k] [Category* C] [Preadditive C] [Linear k C]
    {A B A' B' : C} (α : A ≅ B) (β : A' ≅ B') {e : B ⟶ B'} (he : ∀ σ : B ⟶ B', ∃ r : k, σ = r • e)
    (σ : A ⟶ A') : ∃ r : k, σ = r • (α.hom ≫ e ≫ β.inv) := by
  obtain ⟨r, hr⟩ := he (α.inv ≫ σ ≫ β.hom)
  refine ⟨r, ?_⟩
  rw [← Linear.comp_smul, ← Linear.smul_comp, ← hr]
  simp

end Scalars

section Triangle

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- A map to the middle term of a distinguished triangle that is invertible onto the third term
splits the triangle. -/
theorem isIso_biprodDesc_of_isIso_comp {M R C N : T} {u : M ⟶ R} {a : R ⟶ C}
    {b : C ⟶ M⟦(1 : ℤ)⟧} (h : Triangle.mk u a b ∈ distTriang T) (e : N ⟶ R) [IsIso (e ≫ a)] :
    IsIso (biprod.desc u e) := by
  have h₁ : u ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ h
  have h₂ : a ≫ b = 0 := comp_distTriang_mor_zero₂₃ _ h
  have c₁ : biprod.inl ≫ biprod.desc u e = 𝟙 M ≫ u := by simp
  have c₂ : biprod.snd ≫ e ≫ a = biprod.desc u e ≫ a := by ext <;> simp [h₁]
  have c₃ : (0 : N ⟶ M⟦(1 : ℤ)⟧) ≫ (shiftFunctor T (1 : ℤ)).map (𝟙 M) = (e ≫ a) ≫ b := by simp [h₂]
  exact isIso₂_of_isIso₁₃ (Triangle.homMk (binaryBiproductTriangle M N) (Triangle.mk u a b) (𝟙 M)
    (biprod.desc u e) (e ≫ a) c₁ c₂ c₃) (binaryBiproductTriangle_distinguished M N) h
    (IsIso.id M) ‹_›

/-- If the first map of a distinguished triangle is a split monomorphism, the second one has a
section. -/
theorem exists_section_of_isSplitMono {M R C : T} {u : M ⟶ R} {a : R ⟶ C}
    {b : C ⟶ M⟦(1 : ℤ)⟧} (h : Triangle.mk u a b ∈ distTriang T) [IsSplitMono u] :
    ∃ s : C ⟶ R, s ≫ a = 𝟙 C := by
  have h₁ : b ≫ (shiftFunctor T (1 : ℤ)).map u = 0 := comp_distTriang_mor_zero₃₁ _ h
  have h₂ : b = 0 := by
    have := congrArg (· ≫ (shiftFunctor T (1 : ℤ)).map (retraction u)) h₁
    simpa [← Functor.map_comp] using this
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ h (𝟙 C) ((Category.id_comp b).trans h₂)
  exact ⟨s, hs.symm⟩

end Triangle

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {A B : C} {d : ℤ}

/-- A morphism of degree `d`, as a morphism from the shifted source. -/
def lower (h : ShiftedHom A B d) : A⟦-d⟧ ⟶ B :=
  h⟦-d⟧' ≫ (shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).hom.app B

theorem lower_surjective (σ : A⟦-d⟧ ⟶ B) : ∃ h : ShiftedHom A B d, lower h = σ := by
  obtain ⟨h, hh⟩ := (shiftFunctor C (-d)).map_surjective
    (σ ≫ (shiftFunctorCompIsoId C d (-d) (add_neg_cancel d)).inv.app B)
  exact ⟨h, by simp [lower, hh]⟩

/-- A functor that commutes with shifts preserves the passage to the shifted source. -/
theorem map_lower (F : C ⥤ D) [F.CommShift ℤ] (h : ShiftedHom A B d) :
    F.map (lower h) = (F.commShiftIso (-d)).hom.app A ≫ lower (h.map F) := by
  simp [lower, ShiftedHom.map, Functor.map_shiftFunctorCompIsoId_hom_app]

/-- The transpose of a morphism from a shifted source. -/
theorem homEquiv_lower {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ] [R.CommShift ℤ]
    [adj.CommShift ℤ] {B : D} (h : ShiftedHom (L.obj A) B d) :
    adj.homEquiv _ _ ((L.commShiftIso (-d)).hom.app A ≫ lower h) =
      lower (shiftedHomEquiv adj A B d h) := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, map_lower]
  simp [lower, shiftedHomEquiv, Adjunction.homEquiv_unit, ShiftedHom.map,
    Adjunction.shift_unit_app]

/-- The transport of an endomorphism of degree `d` along isomorphisms before and after a functor. -/
theorem comp_transport_comp (F : C ⥤ D) [F.CommShift ℤ] {Z : D} (p : A ≅ B) (e : F.obj B ≅ Z)
    (h : ShiftedHom B B d) :
    (F.mapIso p ≪≫ e).hom ≫ transport F e h ≫ (F.mapIso p ≪≫ e).inv⟦d⟧' =
      ShiftedHom.map (p.hom ≫ h ≫ (shiftFunctor C d).map p.inv) F := by
  have h₁ : e.hom⟦d⟧' ≫ e.inv⟦d⟧' = 𝟙 _ := by simp [← Functor.map_comp]
  simp [transport, ShiftedHom.map, reassoc_of% h₁]

/-- Morphisms from the shifted source that are multiples of one. -/
theorem exists_eq_smul_lower {k : Type*} [Ring k] [Preadditive C] [Linear k C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    {e : ShiftedHom A B d} (he : ∀ σ : ShiftedHom A B d, ∃ r : k, σ = r • e) (τ : A⟦-d⟧ ⟶ B) :
    ∃ r : k, τ = r • lower e := by
  obtain ⟨σ, rfl⟩ := lower_surjective τ
  obtain ⟨r, rfl⟩ := he σ
  exact ⟨r, by simp [lower]⟩

/-- Morphisms between images of a shifted object and an object that are multiples of one. -/
theorem exists_eq_smul_map {k E : Type*} [Ring k] [Category* E] [HasShift E ℤ] [Preadditive E]
    [Linear k E] [∀ n : ℤ, (shiftFunctor E n).Additive] [∀ n : ℤ, (shiftFunctor E n).Linear k]
    (L : C ⥤ D) (F : D ⥤ E) [L.CommShift ℤ] [F.CommShift ℤ] {B : D} {Z : E} (p : L.obj A ≅ B)
    (e : F.obj B ≅ Z) (h : ShiftedHom B B d)
    (hh : ∀ σ : ShiftedHom Z Z d, ∃ r : k, σ = r • transport F e h)
    (σ : F.obj (L.obj (A⟦-d⟧)) ⟶ F.obj (L.obj A)) :
    ∃ r : k, σ = r • F.map ((L.commShiftIso (-d)).hom.app A ≫
      lower (p.hom ≫ h ≫ (shiftFunctor D d).map p.inv)) := by
  let κ := F.mapIso p ≪≫ e
  have h₁ := exists_eq_smul_of_iso κ ((shiftFunctor _ d).mapIso κ) hh
  obtain ⟨r, hr⟩ := exists_eq_smul_of_iso
    (F.mapIso ((L.commShiftIso (-d)).app A) ≪≫ (F.commShiftIso (-d)).app _) (Iso.refl _)
    (exists_eq_smul_lower h₁) σ
  refine ⟨r, hr.trans ?_⟩
  rw [Functor.map_comp, map_lower, ← comp_transport_comp F p e h]
  simp [κ]

end Shift

end StatementNotions.WebsterWilliamson
