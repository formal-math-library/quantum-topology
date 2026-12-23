import Canon.Lemmas.StatementNotions.WebsterWilliamson.Isogenies

/-!
# Maps up to isogeny

Up to isogeny a map between two objects is a fraction: a power of `ℓ` times the map is integral. An
integral map is zero up to isogeny, if a power of `ℓ` kills it.

## Main results

* `CategoryTheory.exists_isogenies_of_iso`: objects that are isomorphic up to isogeny are isogenous.
* `CategoryTheory.eq_zero_of_isogenies`: maps up to isogeny that vanish.
-/

open CategoryTheory Limits MorphismProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {ℓ : ℕ} {X Y : C}

theorem isogenies_comp {f : X ⟶ Y} (hf : isogenies C ℓ f) {Z : C} {g : Y ⟶ Z}
    (hg : isogenies C ℓ g) : isogenies C ℓ (f ≫ g) := by
  obtain ⟨f', m, h₁, h₂⟩ := hf
  obtain ⟨g', n, h₃, h₄⟩ := hg
  refine ⟨g' ≫ f', n + m, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h₃, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, h₁, smul_smul, pow_add]
  · rw [Category.assoc, reassoc_of% h₂, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, h₄, smul_smul, add_comm, pow_add]

/-- An additive functor preserves isogenies. -/
theorem isogenies_map {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive] {f : X ⟶ Y}
    (hf : isogenies C ℓ f) : isogenies D ℓ (G.map f) := by
  obtain ⟨g, n, h₁, h₂⟩ := hf
  exact ⟨G.map g, n, by rw [← G.map_comp, h₁, G.map_nsmul, G.map_id],
    by rw [← G.map_comp, h₂, G.map_nsmul, G.map_id]⟩

variable [(isogenies C ℓ).HasLeftCalculusOfFractions]

/-- An integral map is zero up to isogeny if and only if a power of `ℓ` kills it. -/
theorem isogenies_Q_map_eq_zero_iff {f : X ⟶ Y} :
    (isogenies C ℓ).Q.map f = 0 ↔ ∃ n : ℕ, ℓ ^ n • f = 0 := by
  constructor
  · intro h
    obtain ⟨Z, s, ⟨g, n, hn, -⟩, hs⟩ :=
      (map_eq_iff_postcomp (isogenies C ℓ).Q (isogenies C ℓ) f 0).1 (by simpa using h)
    refine ⟨n, ?_⟩
    rw [← Category.comp_id f, ← Preadditive.comp_nsmul, ← hn, reassoc_of% hs, zero_comp]
  · rintro ⟨n, hn⟩
    have := Localization.inverts (isogenies C ℓ).Q (isogenies C ℓ) (ℓ ^ n • 𝟙 Y)
      ⟨𝟙 Y, n, Category.comp_id _, Category.id_comp _⟩
    rw [← cancel_mono ((isogenies C ℓ).Q.map (ℓ ^ n • 𝟙 Y)), ← Functor.map_comp,
      Preadditive.comp_nsmul, Category.comp_id, hn, Functor.map_zero, zero_comp]

/-- Up to isogeny, a power of `ℓ` times a map is integral. -/
theorem exists_isogenies_Q_map_eq (φ : (isogenies C ℓ).Q.obj X ⟶ (isogenies C ℓ).Q.obj Y) :
    ∃ (n : ℕ) (f : X ⟶ Y), (isogenies C ℓ).Q.map f = ℓ ^ n • φ := by
  obtain ⟨ψ, rfl⟩ := Localization.exists_leftFraction (isogenies C ℓ).Q (isogenies C ℓ) φ
  obtain ⟨g, n, h, -⟩ := ψ.hs
  refine ⟨n, ψ.f ≫ g, ?_⟩
  rw [Functor.map_comp, ← ψ.map_comp_map_s (isogenies C ℓ).Q (Localization.inverts _ _),
    Category.assoc, ← Functor.map_comp, h, Functor.map_nsmul, Functor.map_id,
    Preadditive.comp_nsmul, Category.comp_id]

/-- Objects that are isomorphic up to isogeny are isogenous. -/
theorem exists_isogenies_of_iso (e : (isogenies C ℓ).Q.obj X ≅ (isogenies C ℓ).Q.obj Y) :
    ∃ f : X ⟶ Y, isogenies C ℓ f := by
  obtain ⟨m, f, hf⟩ := exists_isogenies_Q_map_eq e.hom
  obtain ⟨n, g, hg⟩ := exists_isogenies_Q_map_eq e.inv
  have h₁ : (isogenies C ℓ).Q.map (f ≫ g - ℓ ^ (m + n) • 𝟙 X) = 0 := by
    simp [hf, hg, smul_smul, pow_add, mul_comm]
  have h₂ : (isogenies C ℓ).Q.map (g ≫ f - ℓ ^ (m + n) • 𝟙 Y) = 0 := by
    simp [hf, hg, smul_smul, pow_add]
  obtain ⟨a, ha⟩ := isogenies_Q_map_eq_zero_iff.1 h₁
  obtain ⟨b, hb⟩ := isogenies_Q_map_eq_zero_iff.1 h₂
  rw [smul_sub, sub_eq_zero] at ha hb
  refine ⟨f, ℓ ^ (b + a) • g, b + a + (m + n), ?_, ?_⟩
  · rw [Preadditive.comp_nsmul, pow_add ℓ b, mul_smul, ha, smul_smul, smul_smul, ← pow_add,
      ← pow_add]
  · rw [Preadditive.nsmul_comp, add_comm b, pow_add ℓ a, mul_smul, hb, smul_smul, smul_smul,
      ← pow_add, ← pow_add]

/-- Up to isogeny there are no maps between two objects, if a power of `ℓ` kills every integral map.
-/
theorem eq_zero_of_isogenies (h : ∀ f : X ⟶ Y, ∃ n : ℕ, ℓ ^ n • f = 0)
    (φ : (isogenies C ℓ).Q.obj X ⟶ (isogenies C ℓ).Q.obj Y) : φ = 0 := by
  obtain ⟨n, f, hf⟩ := exists_isogenies_Q_map_eq φ
  have := Localization.inverts (isogenies C ℓ).Q (isogenies C ℓ) (ℓ ^ n • 𝟙 Y)
    ⟨𝟙 Y, n, Category.comp_id _, Category.id_comp _⟩
  rw [← cancel_mono ((isogenies C ℓ).Q.map (ℓ ^ n • 𝟙 Y)), zero_comp, Functor.map_nsmul,
    Functor.map_id, Preadditive.comp_nsmul, Category.comp_id, ← hf]
  exact isogenies_Q_map_eq_zero_iff.2 (h f)

end CategoryTheory
