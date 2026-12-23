import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Pure objects along a class of objects

Let objects supported on a closed subset be given, and let `G` be the part of an object `N` with
support there.  When `N` is smooth transversally to the subset, as a local system is, the maps from
`N` to objects supported there are those from a shift of `G`.

## Main definitions and results

* `SatakeTheory.IsPure 𝒵 R N`: the maps to and from `N` for a class `𝒵` of objects.
* `SatakeTheory.isPure_map_iff`: pure objects and functors.
-/

universe v v' u u'

open CategoryTheory

namespace SatakeTheory

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

/-- The object `N` is *pure* along the class `𝒵`: the maps from objects of the class to `N` come
from one object `G` of the class, and the maps from `N` to objects of the class factor through one
map, to an object to which `R` relates `G`. -/
def IsPure (𝒵 : ObjectProperty A) (R : A → A → Prop) (N : A) : Prop :=
  ∃ (G G' : A) (γ : G ⟶ N) (τ : N ⟶ G'), 𝒵 G ∧ 𝒵 G' ∧ R G G' ∧
    (∀ M, 𝒵 M → Function.Bijective fun g : M ⟶ G => g ≫ γ) ∧
    ∀ M, 𝒵 M → Function.Surjective fun g : G' ⟶ M => τ ≫ g

variable {Φ : A ⥤ B} {𝒵 : ObjectProperty A} {𝒵' : ObjectProperty B} {R : A → A → Prop}
  {R' : B → B → Prop} {N : A}

/-- Objects isomorphic to pure ones are pure. -/
theorem IsPure.of_iso {N' : A} (e : N ≅ N') (h : IsPure 𝒵 R N) : IsPure 𝒵 R N' := by
  obtain ⟨G, G', γ, τ, hG, hG', hR, hin, hout⟩ := h
  refine ⟨G, G', γ ≫ e.hom, e.inv ≫ τ, hG, hG', hR, fun M hM => ?_, fun M hM f => ?_⟩
  · have h : (fun g : M ⟶ G => g ≫ γ ≫ e.hom) = (fun g => g ≫ e.hom) ∘ fun g => g ≫ γ := by
      funext g
      simp
    rw [h]
    exact e.homToEquiv.bijective.comp (hin M hM)
  · obtain ⟨g, hg⟩ := hout M hM (e.hom ≫ f)
    exact ⟨g, by simpa using congrArg (e.inv ≫ ·) hg⟩

/-- **Pure objects correspond** under a functor that is bijective on the maps involved and reaches
the class. -/
theorem isPure_map_iff (h𝒵 : ∀ M, 𝒵 M → 𝒵' (Φ.obj M))
    (hex : ∀ M', 𝒵' M' → ∃ M, 𝒵 M ∧ Nonempty (Φ.obj M ≅ M'))
    (hR : ∀ {G G' : A} {H H' : B}, 𝒵 G → 𝒵 G' → (Φ.obj G ≅ H) → (Φ.obj G' ≅ H') →
      (R' H H' ↔ R G G'))
    (hin : ∀ {M X : A}, 𝒵 M → (𝒵 X ∨ X = N) → Function.Bijective (Φ.map : (M ⟶ X) → _))
    (hout : ∀ {M : A}, 𝒵 M → Function.Bijective (Φ.map : (N ⟶ M) → _)) :
    IsPure 𝒵' R' (Φ.obj N) ↔ IsPure 𝒵 R N := by
  constructor
  · rintro ⟨H, H', γ, τ, hH, hH', hRH, hb, hs⟩
    obtain ⟨G, hG, ⟨e⟩⟩ := hex H hH
    obtain ⟨G', hG', ⟨e'⟩⟩ := hex H' hH'
    obtain ⟨γ', hγ'⟩ := (hin hG (.inr rfl)).2 (e.hom ≫ γ)
    obtain ⟨τ', hτ'⟩ := (hout hG').2 (τ ≫ e'.inv)
    refine ⟨G, G', γ', τ', hG, hG', (hR hG hG' e e').1 hRH, fun M hM => ?_, fun M hM f => ?_⟩
    · refine (Function.Bijective.of_comp_iff' (hin hM (.inr rfl)) _).1 ?_
      have h : (Φ.map ∘ fun g : M ⟶ G => g ≫ γ') =
          (fun g => g ≫ γ) ∘ (fun g => g ≫ e.hom) ∘ Φ.map := by
        funext g
        simp [hγ']
      rw [h]
      exact (hb _ (h𝒵 M hM)).comp (e.homToEquiv.bijective.comp (hin hM (.inl hG)))
    · obtain ⟨g, hg⟩ := hs _ (h𝒵 M hM) (Φ.map f)
      obtain ⟨g', hg'⟩ := (hin hG' (.inl hM)).2 (e'.hom ≫ g)
      exact ⟨g', (hout hM).1 (by simpa [hτ', hg'] using hg)⟩
  · rintro ⟨G, G', γ, τ, hG, hG', hRG, hb, hs⟩
    refine ⟨Φ.obj G, Φ.obj G', Φ.map γ, Φ.map τ, h𝒵 G hG, h𝒵 G' hG',
      (hR hG hG' (Iso.refl _) (Iso.refl _)).2 hRG, fun M' hM' => ?_, fun M' hM' f => ?_⟩
    · obtain ⟨M, hM, ⟨e⟩⟩ := hex M' hM'
      refine (Function.Bijective.of_comp_iff' e.homFromEquiv.symm.bijective _).1 ?_
      have h₁ : (e.homFromEquiv.symm ∘ fun g : M' ⟶ Φ.obj G => g ≫ Φ.map γ) =
          (fun g => g ≫ Φ.map γ) ∘ e.homFromEquiv.symm := by
        funext g
        simp [Iso.homFromEquiv]
      have h₂ : (fun g : Φ.obj M ⟶ Φ.obj G => g ≫ Φ.map γ) ∘ Φ.map =
          Φ.map ∘ fun g : M ⟶ G => g ≫ γ := by
        funext g
        simp
      rw [h₁]
      refine Function.Bijective.comp ?_ e.homFromEquiv.symm.bijective
      refine (Function.Bijective.of_comp_iff _ (hin hM (.inl hG))).1 ?_
      rw [h₂]
      exact (hin hM (.inr rfl)).comp (hb M hM)
    · obtain ⟨M, hM, ⟨e⟩⟩ := hex M' hM'
      obtain ⟨f', hf'⟩ := (hout hM).2 (f ≫ e.inv)
      obtain ⟨g, rfl⟩ := hs M hM f'
      exact ⟨Φ.map g ≫ e.hom, by simp [← Φ.map_comp_assoc, hf']⟩

end SatakeTheory
