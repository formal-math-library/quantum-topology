import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Mathlib.CategoryTheory.Quotient

/-!
# Right fractions up to homotopy

Let a congruence on the morphisms of a category be respected by the localisation at a class `W`.
If squares completing a cospan with a leg in `W` exist up to the congruence, every morphism of
the localisation is a right fraction. If moreover maps equalised by a map of `W` are equalised
after precomposition with one, two maps are identified in the localisation exactly when they are
congruent after precomposition with a map of `W`.
-/

namespace Canon

open CategoryTheory

variable {C : Type*} [Category* C] (W : MorphismProperty C) (r : HomRel C)

/-- Every morphism of the localisation is a right fraction when cospans with a leg in `W` are
completed to squares that commute in the localisation. -/
theorem exists_rightFraction_of_squares [W.IsMultiplicative]
    (hQ : ∀ {X Y : C} {f g : X ⟶ Y}, r f g → W.Q.map f = W.Q.map g)
    (hsq : ∀ {X Y Z : C} (f : X ⟶ Z) (s : Y ⟶ Z), W s →
      ∃ (X' : C) (s' : X' ⟶ X) (f' : X' ⟶ Y), W s' ∧ r (s' ≫ f) (f' ≫ s))
    {X Y : C} (u : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ (X' : C) (s : X' ⟶ X) (f : X' ⟶ Y), W s ∧ W.Q.map s ≫ u = W.Q.map f := by
  have key : ∀ {A B D : C} (u : W.Q.obj A ⟶ W.Q.obj B) (v : W.Q.obj B ⟶ W.Q.obj D),
      (∃ (X' : C) (s : X' ⟶ A) (f : X' ⟶ B), W s ∧ W.Q.map s ≫ u = W.Q.map f) →
      (∃ (X' : C) (s : X' ⟶ B) (f : X' ⟶ D), W s ∧ W.Q.map s ≫ v = W.Q.map f) →
      ∃ (X' : C) (s : X' ⟶ A) (f : X' ⟶ D), W s ∧ W.Q.map s ≫ u ≫ v = W.Q.map f := by
    rintro A B D u v ⟨X₁, s, f, hs, hu⟩ ⟨X₂, t, g, ht, hv⟩
    obtain ⟨X₃, t', f', ht', h⟩ := hsq f t ht
    refine ⟨X₃, t' ≫ s, f' ≫ g, W.comp_mem _ _ ht' hs, ?_⟩
    calc W.Q.map (t' ≫ s) ≫ u ≫ v
        = W.Q.map t' ≫ (W.Q.map s ≫ u) ≫ v := by simp only [Functor.map_comp, Category.assoc]
      _ = W.Q.map (t' ≫ f) ≫ v := by rw [hu, Functor.map_comp, Category.assoc]
      _ = W.Q.map f' ≫ W.Q.map t ≫ v := by rw [hQ h, Functor.map_comp, Category.assoc]
      _ = W.Q.map (f' ≫ g) := by rw [hv, Functor.map_comp]
  let P : MorphismProperty W.Localization := fun A B u =>
    ∃ (X' : C) (s : X' ⟶ A.as.obj) (f : X' ⟶ B.as.obj),
      W s ∧ (W.Q.map s : W.Q.obj X' ⟶ A) ≫ u = W.Q.map f
  have : P.IsStableUnderComposition :=
    ⟨fun {A B D} u v => key (A := A.as.obj) (B := B.as.obj) (D := D.as.obj) u v⟩
  have hP := Localization.Construction.morphismProperty_eq_top P
    (fun A B f => ⟨A, 𝟙 A, f, W.id_mem A,
      (W.Q.map_comp (𝟙 A) f).symm.trans (congrArg W.Q.map (Category.id_comp f))⟩)
    (fun A B w hw => ⟨A, w, 𝟙 A, hw,
      (Localization.Construction.wIso w hw).hom_inv_id.trans (W.Q.map_id A).symm⟩)
  exact (iff_of_eq (congrFun (congrFun (congrFun hP _) _) u)).2 trivial

/-- Maps identified by the localisation are congruent after precomposition with a map of `W`. -/
theorem exists_rel_comp_of_Q_map_eq [Congruence r] [W.IsMultiplicative]
    (hW : ∀ {X Y : C} {f g : X ⟶ Y}, r f g → W f → W g)
    (hsq : ∀ {X Y Z : C} (f : X ⟶ Z) (s : Y ⟶ Z), W s →
      ∃ (X' : C) (s' : X' ⟶ X) (f' : X' ⟶ Y), W s' ∧ r (s' ≫ f) (f' ≫ s))
    (hext : ∀ {X Y Z : C} (f g : X ⟶ Y) (s : Y ⟶ Z), W s → r (f ≫ s) (g ≫ s) →
      ∃ (X' : C) (t : X' ⟶ X), W t ∧ r (t ≫ f) (t ≫ g))
    {X Y : C} {f g : X ⟶ Y} (h : W.Q.map f = W.Q.map g) :
    ∃ (X' : C) (t : X' ⟶ X), W t ∧ r (t ≫ f) (t ≫ g) := by
  let π := Quotient.functor r
  let V : MorphismProperty (Quotient r) := fun A B a =>
    ∃ a' : A.as ⟶ B.as, π.map a' = a ∧ W a'
  have hV : ∀ {A B : C} {a : A ⟶ B}, V (π.map a) → W a := fun ⟨a', e, ha'⟩ =>
    hW ((Quotient.functor_map_eq_iff r _ _).1 e) ha'
  have : V.IsMultiplicative :=
    { id_mem := fun A => ⟨𝟙 A.as, π.map_id A.as, W.id_mem _⟩
      comp_mem := fun _ _ ⟨a', ea, ha⟩ ⟨b', eb, hb⟩ =>
        ⟨a' ≫ b', by rw [Functor.map_comp, ea, eb], W.comp_mem _ _ ha hb⟩ }
  have : V.HasRightCalculusOfFractions :=
    { exists_rightFraction := by
        rintro ⟨A⟩ ⟨B⟩ φ
        obtain ⟨a, s, hs⟩ := φ
        obtain ⟨a', rfl⟩ := π.map_surjective a
        obtain ⟨s₀, rfl, hs₀⟩ := hs
        obtain ⟨D', t, c, ht, hr⟩ := hsq a' s₀ hs₀
        refine ⟨⟨π.map t, ⟨t, rfl, ht⟩, π.map c⟩, ?_⟩
        change π.map t ≫ π.map a' = π.map c ≫ π.map s₀
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact CategoryTheory.Quotient.sound r hr
      ext := by
        rintro ⟨A⟩ ⟨B⟩ ⟨D⟩ a b s hs e
        obtain ⟨a', rfl⟩ := π.map_surjective a
        obtain ⟨b', rfl⟩ := π.map_surjective b
        obtain ⟨s₀, rfl, hs₀⟩ := hs
        obtain ⟨D', t, ht, hr⟩ := hext a' b' s₀ hs₀ ((Quotient.functor_map_eq_iff r _ _).1
          (by rw [Functor.map_comp, Functor.map_comp]; exact e))
        refine ⟨⟨D'⟩, π.map t, ⟨t, rfl, ht⟩, ?_⟩
        change π.map t ≫ π.map a' = π.map t ≫ π.map b'
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact CategoryTheory.Quotient.sound r hr }
  have hinv : W.IsInvertedBy (π ⋙ V.Q) := fun A B a ha => V.Q_inverts _ ⟨a, rfl, ha⟩
  have h' : V.Q.map (π.map f) = V.Q.map (π.map g) := by
    have e := congrArg (Localization.Construction.lift (π ⋙ V.Q) hinv).map h
    exact e
  obtain ⟨⟨X'⟩, t, ht, e⟩ := (MorphismProperty.map_eq_iff_precomp V.Q V _ _).1 h'
  obtain ⟨t', rfl, ht'⟩ := ht
  refine ⟨X', t', ht', (Quotient.functor_map_eq_iff r _ _).1 ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact e

end Canon
