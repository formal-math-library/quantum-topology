import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects

/-!
# Actions on couniversal objects

A group acts on an object `R` over functors `Q σ`.  Let `p` be a functor that commutes with functors
`P σ` and the `Q σ`, with a couniversal arrow `p M ⟶ R` whose images under the `Q σ` are couniversal
too.  Then the group acts on `M` over the functors `P σ`, and the arrow respects the actions.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.40.

## Main results

* `SatakeTheory.MainEquivalence.ActedObject.exists_couniversal`: the object with its action.
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {C B : Type*} [Category* C] [Category* B] {H : Type*} [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {Q : H → B ⥤ B} {hQ : ∀ σ τ, Q τ ⋙ Q σ = Q (σ * τ)}
  {p : C ⥤ B}

variable (hP) in
/-- **A couniversal object has an action** if the target of its arrow has one. -/
theorem ActedObject.exists_couniversal (R : ActedObject Q hQ) (e : ∀ σ, p ⋙ Q σ = P σ ⋙ p) {M : C}
    {a : p.obj M ⟶ R.obj} (ha : ∀ N, Function.Bijective fun φ : N ⟶ M => p.map φ ≫ a)
    (ha' : ∀ σ N, Function.Bijective fun φ : N ⟶ (P σ).obj M =>
      p.map φ ≫ eqToHom (Functor.congr_obj (e σ) M).symm ≫ (Q σ).map a) :
    ∃ (c : ActedObject P hP) (b : p.obj c.obj ⟶ R.obj),
      (∀ N, Function.Bijective fun φ : N ⟶ c.obj => p.map φ ≫ b) ∧
      ∀ σ, p.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj (e σ) c.obj).symm ≫ (Q σ).map b =
        b ≫ (R.move σ).hom := by
  choose m hm using fun σ => (ha' σ M).2 (a ≫ (R.move σ).hom)
  choose n hn using fun σ => (ha ((P σ).obj M)).2
    ((eqToHom (Functor.congr_obj (e σ) M).symm ≫ (Q σ).map a) ≫ (R.move σ).inv)
  simp only at hm hn
  have h₁ (σ) : m σ ≫ n σ = 𝟙 M := (ha M).1 (by
    simp only [Functor.map_comp, Category.assoc] at hn ⊢
    rw [hn, reassoc_of% hm]
    simp)
  have h₂ (σ) : n σ ≫ m σ = 𝟙 _ := (ha' σ _).1 (by
    simp only [Functor.map_comp, Category.assoc] at hm ⊢
    rw [hm, reassoc_of% hn]
    simp)
  refine ⟨⟨M, fun σ => ⟨m σ, n σ, h₁ σ, h₂ σ⟩, fun σ τ => (ha' (σ * τ) M).1 ?_⟩, a, ha, hm⟩
  have h₃ := Functor.congr_hom (e σ) (m τ)
  have h₄ := congrArg (Q σ).map (hm τ)
  have h₅ := Functor.congr_hom (hQ σ τ) a
  simp only [Functor.comp_map, Functor.map_comp] at h₃ h₄ h₅
  simp only [restrictArrow, Functor.map_comp, Category.assoc]
  rw [hm, R.move_mul, restrictArrow, ← reassoc_of% hm σ, ← reassoc_of% h₄]
  simp [h₃, h₅, eqToHom_map]

end SatakeTheory.MainEquivalence
