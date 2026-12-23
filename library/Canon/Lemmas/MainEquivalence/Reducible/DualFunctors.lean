import Canon.Lemmas.MainEquivalence.Reducible.DualValues

/-!
# Functors with dual values exist

Maps `A ⟶ B` and `B' ⟶ A'` are mates for pairings of `A`, `A'` and of `B`, `B'` if they are
adjoint. Mates compose and multiply, and a map has exactly one mate if the pairing of `A` and `A'`
is exact. So duals of the values of a monoidal functor are the values of a monoidal functor.

## Main definitions and results

* `SatakeTheory.MainEquivalence.AreMates`: adjoint maps.
* `SatakeTheory.MainEquivalence.exists_dualPairing`: functors with dual values exist.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Mates

variable {C : Type*} [Category* C] [MonoidalCategory C] {A A' B B' D D' : C} {p : A ⊗ A' ⟶ 𝟙_ C}
  {q : B ⊗ B' ⟶ 𝟙_ C} {r : D ⊗ D' ⟶ 𝟙_ C} {f : A ⟶ B} {f' : B' ⟶ A'} {g : B ⟶ D} {g' : D' ⟶ B'}

/-- **Mates**: maps `A ⟶ B` and `B' ⟶ A'` that are adjoint for pairings of `A`, `A'` and of `B`,
`B'`. -/
def AreMates (p : A ⊗ A' ⟶ 𝟙_ C) (q : B ⊗ B' ⟶ 𝟙_ C) (f : A ⟶ B) (f' : B' ⟶ A') : Prop :=
  f ▷ B' ≫ q = A ◁ f' ≫ p

theorem AreMates.id (p : A ⊗ A' ⟶ 𝟙_ C) : AreMates p p (𝟙 A) (𝟙 A') := by
  simp [AreMates]

/-- Mates compose. -/
theorem AreMates.comp (hf : AreMates p q f f') (hg : AreMates q r g g') :
    AreMates p r (f ≫ g) (g' ≫ f') := by
  rw [AreMates, comp_whiskerRight, Category.assoc, hg, ← whisker_exchange_assoc, hf,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Maps to a dual are maps to the unit. -/
theorem bijective_whiskerLeft_evaluation [ExactPairing A' A] (T : C) :
    Function.Bijective fun t : T ⟶ A' => A ◁ t ≫ ε_ A' A := by
  have h : (fun t : T ⟶ A' => A ◁ t ≫ ε_ A' A) = (tensorLeftHomEquiv T A' A (𝟙_ C)).symm ∘
      (Iso.homToEquiv (ρ_ A').symm) := by
    funext t
    simp [tensorLeftHomEquiv, ← unitors_inv_equal]
  exact h ▸ ((tensorLeftHomEquiv T A' A (𝟙_ C)).symm.bijective.comp (Equiv.bijective _))

/-- Each map has a mate if one pairing is exact. -/
theorem exists_areMates [ExactPairing A' A] (q : B ⊗ B' ⟶ 𝟙_ C) (f : A ⟶ B) :
    ∃ f', AreMates (ε_ A' A) q f f' :=
  ((bijective_whiskerLeft_evaluation B').2 (f ▷ B' ≫ q)).imp fun _ h => h.symm

/-- Equal maps have equal mates if one pairing is exact. -/
theorem AreMates.unique [ExactPairing A' A] {f₁ : A ⟶ B} {f₁' : B' ⟶ A'}
    (h : AreMates (ε_ A' A) q f f') (h₁ : AreMates (ε_ A' A) q f₁ f₁') (e : f = f₁) : f' = f₁' :=
  (bijective_whiskerLeft_evaluation B').1 (h.symm.trans ((congrArg (· ▷ B' ≫ q) e).trans h₁))

/-- Isomorphisms have mates that are isomorphisms. -/
theorem exists_iso_areMates [ExactPairing A' A] [ExactPairing B' B] (i : A ≅ B) :
    ∃ i' : B' ≅ A', AreMates (ε_ A' A) (ε_ B' B) i.hom i'.hom := by
  obtain ⟨s, hs⟩ := exists_areMates (A' := A') (ε_ B' B) i.hom
  obtain ⟨t, ht⟩ := exists_areMates (A' := B') (ε_ A' A) i.inv
  exact ⟨⟨s, t, (ht.comp hs).unique (.id _) i.inv_hom_id, (hs.comp ht).unique (.id _) i.hom_inv_id⟩,
    hs⟩

end Mates

section Braided

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A A' B B' D D' E E' : C} {p : A ⊗ A' ⟶ 𝟙_ C} {q : B ⊗ B' ⟶ 𝟙_ C} {r : D ⊗ D' ⟶ 𝟙_ C}
  {s : E ⊗ E' ⟶ 𝟙_ C} {f : A ⟶ B} {f' : B' ⟶ A'} {g : D ⟶ E} {g' : E' ⟶ D'}

/-- Mates multiply. -/
theorem AreMates.tensor (hf : AreMates p q f f') (hg : AreMates r s g g') :
    AreMates (mulPairing p r) (mulPairing q s) (f ⊗ₘ g) (f' ⊗ₘ g') := by
  have h₁ := tensorHom_mulPairing (f := f) (f' := 𝟙 B') (g := g) (g' := 𝟙 E')
    ((congrArg (· ≫ q) (tensorHom_id _ _)).trans hf)
    ((congrArg (· ≫ s) (tensorHom_id _ _)).trans hg)
  have h₂ := tensorHom_mulPairing (f := 𝟙 A) (f' := f') (g := 𝟙 D) (g' := g')
    (congrArg (· ≫ p) (id_tensorHom _ _)) (congrArg (· ≫ r) (id_tensorHom _ _))
  rw [AreMates]
  simpa using h₁.trans h₂.symm

theorem AreMates.whiskerRight (h : AreMates p q f f') (r : D ⊗ D' ⟶ 𝟙_ C) :
    AreMates (mulPairing p r) (mulPairing q r) (f ▷ D) (f' ▷ D') := by
  simpa using h.tensor (.id r)

theorem AreMates.whiskerLeft (h : AreMates p q f f') (r : D ⊗ D' ⟶ 𝟙_ C) :
    AreMates (mulPairing r p) (mulPairing r q) (D ◁ f) (D' ◁ f') := by
  simpa using (AreMates.id r).tensor h

theorem areMates_associator (p : A ⊗ A' ⟶ 𝟙_ C) (q : B ⊗ B' ⟶ 𝟙_ C) (r : D ⊗ D' ⟶ 𝟙_ C) :
    AreMates (mulPairing p (mulPairing q r)) (mulPairing (mulPairing p q) r) (α_ A B D).inv
      (α_ A' B' D').hom := by
  simp [AreMates, ← associator_mulPairing, tensorHom_def]

theorem areMates_leftUnitor (p : A ⊗ A' ⟶ 𝟙_ C) :
    AreMates p (mulPairing (λ_ (𝟙_ C)).hom p) (λ_ A).inv (λ_ A').hom := by
  have h : mulPairing (λ_ (𝟙_ C)).hom p = ((λ_ A).hom ⊗ₘ (λ_ A').hom) ≫ p := by
    rw [mulPairing, leftUnitor_monoidal, tensorHom_def, Category.assoc, leftUnitor_naturality,
      Category.assoc, Category.assoc]
  simp [AreMates, h, tensorHom_def]

theorem areMates_rightUnitor (p : A ⊗ A' ⟶ 𝟙_ C) :
    AreMates p (mulPairing p (λ_ (𝟙_ C)).hom) (ρ_ A).inv (ρ_ A').hom := by
  have h : mulPairing p (λ_ (𝟙_ C)).hom = ((ρ_ A).hom ⊗ₘ (ρ_ A').hom) ≫ p := by
    rw [mulPairing, rightUnitor_monoidal, tensorHom_def', Category.assoc, Category.assoc,
      Category.assoc, ← rightUnitor_naturality, ← unitors_equal]
  simp [AreMates, h, tensorHom_def]

end Braided

/-- A monoidal functor whose values have duals **has a functor with dual values**. -/
theorem exists_dualPairing {𝒱 𝒮 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒮]
    [MonoidalCategory 𝒮] [BraidedCategory 𝒮] (V : 𝒱 ⥤ 𝒮) [V.Monoidal]
    (h : ∀ U, ∃ D, Nonempty (ExactPairing D (V.obj U))) :
    ∃ (V' : 𝒱ᵒᵖ ⥤ 𝒮) (_ : V'.Monoidal), Nonempty (DualPairing V V') := by
  choose D hD using h
  let _ (U : 𝒱) : ExactPairing (D U) (V.obj U) := (hD U).some
  let p (U : 𝒱) : V.obj U ⊗ D U ⟶ 𝟙_ 𝒮 := ε_ (D U) (V.obj U)
  choose d hd using fun {U W : 𝒱} (f : U ⟶ W) => exists_areMates (A' := D U) (p W) (V.map f)
  have hm (U W : 𝒱) : ∃ m : D U ⊗ D W ≅ D (U ⊗ W),
      AreMates (p (U ⊗ W)) (mulPairing (p U) (p W)) (δ V U W) m.hom := by
    obtain ⟨_, e⟩ := exists_exactPairing_mul (V.obj U) (D U) (V.obj W) (D W)
    exact e ▸ exists_iso_areMates (Functor.Monoidal.μIso V U W).symm
  choose m hm using hm
  have he : ∃ e : 𝟙_ 𝒮 ≅ D (𝟙_ 𝒱), AreMates (p (𝟙_ 𝒱)) (λ_ (𝟙_ 𝒮)).hom (η V) e.hom := by
    let _ : ExactPairing (𝟙_ 𝒮) (𝟙_ 𝒮) := exactPairingUnit
    exact unitors_equal (C := 𝒮) ▸ exists_iso_areMates (Functor.Monoidal.εIso V).symm
  obtain ⟨e, he⟩ := he
  let V' : 𝒱ᵒᵖ ⥤ 𝒮 :=
    { obj U := D U.unop
      map f := d f.unop
      map_id U := (hd (𝟙 U.unop)).unique (.id _) (V.map_id _)
      map_comp f g := (hd (f ≫ g).unop).unique ((hd g.unop).comp (hd f.unop)) (V.map_comp _ _) }
  let M : V'.CoreMonoidal :=
    { εIso := e
      μIso U W := m U.unop W.unop
      μIso_hom_natural_left f Z := ((hm _ Z.unop).comp ((hd f.unop).whiskerRight _)).unique
        ((hd (f ▷ Z).unop).comp (hm _ _)) (by simp)
      μIso_hom_natural_right Z f := ((hm Z.unop _).comp ((hd f.unop).whiskerLeft _)).unique
        ((hd (Z ◁ f).unop).comp (hm _ _)) (by simp)
      associativity U W Z := (((hd (α_ U W Z).hom.unop).comp (hm _ _)).comp
        ((hm _ _).whiskerRight _)).unique (((hm _ _).comp ((hm _ _).whiskerLeft _)).comp
          (areMates_associator _ _ _)) (by simp)
      left_unitality U := (areMates_leftUnitor _).unique (((hd (λ_ U).hom.unop).comp
        (hm _ _)).comp (he.whiskerRight _)) (by simp)
      right_unitality U := (areMates_rightUnitor _).unique (((hd (ρ_ U).hom.unop).comp
        (hm _ _)).comp (he.whiskerLeft _)) (by simp) }
  let _ : V'.Monoidal := M.toMonoidal
  refine ⟨V', inferInstance, ⟨⟨fun U => inferInstance, fun f => hd f, fun U W => ?_⟩⟩⟩
  rw [tensorHom_def, Category.assoc]
  refine (congrArg (_ ≫ ·) (hm U W).symm).trans ?_
  rw [← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp]
  rfl

end SatakeTheory.MainEquivalence

end
