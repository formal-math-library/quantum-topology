/-
Cutting the ends of one word off a web.
-/
import Canon.Lemmas.WebCategory.FullFaithful

/-!
# Bending the ends of a web

The ends of a web that read a word can be bent down, where they read the dual colours in reverse
order.  So every web is cut in two by a path that separates the ends of one word from the others.

* `Skein.PlanarWebCategory.nonempty_exactPairing`: a word is paired with the reversed dual word.
* `Skein.PlanarWebCategory.exists_eq_comp_whisker`: the cut.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (rel : S.Relations K)

/-- A word is paired with the word of the dual colours in reverse order, on either side. -/
theorem nonempty_exactPairing (t : List S.Colour) :
    Nonempty (ExactPairing (⟨(t.map S.dual).reverse⟩ : PlanarWebCategory S rel) ⟨t⟩) ∧
      Nonempty (ExactPairing (⟨t⟩ : PlanarWebCategory S rel) ⟨(t.map S.dual).reverse⟩) := by
  induction t with
  | nil => exact ⟨⟨exactPairingUnit⟩, ⟨exactPairingUnit⟩⟩
  | cons c t ih =>
    obtain ⟨⟨p⟩, ⟨p'⟩⟩ := ih
    rw [List.map_cons, List.reverse_cons]
    let := strandPairing rel c
    have e := strandPairing rel (S.dual c)
    rw [S.dual_dual] at e
    exact ⟨⟨inferInstanceAs (ExactPairing ((⟨(t.map S.dual).reverse⟩ : PlanarWebCategory S rel) ⊗
      ofColour rel (S.dual c)) (ofColour rel c ⊗ ⟨t⟩))⟩, ⟨inferInstanceAs (ExactPairing
        (ofColour rel c ⊗ (⟨t⟩ : PlanarWebCategory S rel)) (⟨(t.map S.dual).reverse⟩ ⊗
          ofColour rel (S.dual c)))⟩⟩

variable {rel}

/-- A path cuts the ends of the word `s` off a web, and crosses the other ends. -/
theorem exists_eq_comp_whisker {a s b : List S.Colour}
    (x : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨a⟩ ⊗ ⟨s⟩ ⊗ ⟨b⟩) :
    ∃ (y : 𝟙_ (PlanarWebCategory S rel) ⟶
        ⟨a⟩ ⊗ ⟨(a.map S.dual).reverse ++ (b.map S.dual).reverse⟩ ⊗ ⟨b⟩)
      (z : (⟨(a.map S.dual).reverse ++ (b.map S.dual).reverse⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩),
      x = y ≫ (⟨a⟩ : PlanarWebCategory S rel) ◁ (z ▷ (⟨b⟩ : PlanarWebCategory S rel)) := by
  obtain ⟨-, ⟨p⟩⟩ := nonempty_exactPairing rel a
  obtain ⟨⟨p'⟩, -⟩ := nonempty_exactPairing rel b
  let A : PlanarWebCategory S rel := ⟨a⟩
  let A' : PlanarWebCategory S rel := ⟨(a.map S.dual).reverse⟩
  let B : PlanarWebCategory S rel := ⟨b⟩
  let B' : PlanarWebCategory S rel := ⟨(b.map S.dual).reverse⟩
  let e := tensorLeftHomEquiv (𝟙_ _) A A' (⟨s⟩ ⊗ B)
  let e' := tensorRightHomEquiv (A' ⊗ 𝟙_ _) B' B ⟨s⟩
  refine ⟨(λ_ _).inv ≫ η_ A A' ▷ 𝟙_ _ ≫ (α_ _ _ _).hom ≫ A ◁ ((ρ_ _).inv ≫
    (A' ⊗ 𝟙_ _) ◁ η_ B' B ≫ (α_ _ _ _).inv ≫ ((ρ_ A').hom ▷ B') ▷ B),
    (ρ_ A').inv ▷ B' ≫ e'.symm (e.symm x), ?_⟩
  have h (g : (A' ⊗ 𝟙_ _) ⊗ B' ⟶ ⟨s⟩) :
      ((ρ_ A').hom ▷ B') ▷ B ≫ ((ρ_ A').inv ▷ B' ≫ g) ▷ B = g ▷ B := by
    rw [← comp_whiskerRight, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  rw [Category.assoc, Category.assoc, Category.assoc, ← whiskerLeft_comp, Category.assoc,
    Category.assoc, Category.assoc, h]
  exact ((e.apply_symm_apply x).symm.trans
    (congrArg e (e'.apply_symm_apply (e.symm x)).symm))

end Skein.PlanarWebCategory
