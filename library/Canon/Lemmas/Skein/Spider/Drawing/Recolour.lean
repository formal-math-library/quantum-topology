/-
New colours and labels for a layered web.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Layers

/-!
# New colours for a layered web

The layers of a web are replaced by others with the same numbers of strands, perhaps from another
signature. When the new layers fit together, they are a web with the same drawing.

## Main results

* `Skein.PlanarWebSignature.exists_recolour`
-/

open PresentedBicategory

attribute [ext] Skein.WebDrawing.Numbers

namespace Skein.PlanarWebSignature

variable {S S₀ : PlanarWebSignature} {t₀ : List S₀.Colour}

/-- Words that fit the layers of a list make it a web. -/
theorem isWeb_of_levels {d : List S.Layer} {w : ℕ → List S.Colour}
    (h : ∀ j x, d[j]? = some x →
      w j = x.1 ++ x.2.1.dom ++ x.2.2 ∧ w (j + 1) = x.1 ++ x.2.1.cod ++ x.2.2) :
    S.IsWeb (w 0) (w d.length) d := by
  induction d generalizing w with
  | nil => rfl
  | cons x d ih =>
    obtain ⟨h₁, h₂⟩ := h 0 x rfl
    exact isDiag_cons_iff.2 ⟨rfl, rfl, h₁, h₂ ▸ ih (w := fun j => w (j + 1))
      fun j y hy => h (j + 1) y (by simpa using hy)⟩

/-- **New layers for a web.** There are layers with the words `w` between them, with as many strands
as those of a given web. So they are a web with the same numbers of strands. -/
theorem exists_recolour (d₀ : S₀.Web [] t₀) {w : ℕ → List S.Colour} {P : ℕ → S.Layer → Prop}
    (h₀ : w 0 = []) (h : ∀ j x, d₀.1[j]? = some x → ∃ y : S.Layer, (y.1.length = x.1.length ∧
      y.2.1.dom.length = x.2.1.dom.length ∧ y.2.1.cod.length = x.2.1.cod.length ∧
        y.2.2.length = x.2.2.length) ∧
      (w j = y.1 ++ y.2.1.dom ++ y.2.2 ∧ w (j + 1) = y.1 ++ y.2.1.cod ++ y.2.2) ∧ P j y) :
    ∃ d : S.Web [] (w d₀.1.length), numbers d = numbers d₀ ∧
      (∀ L ≤ d₀.1.length, levelWord [] d.1 L = w L) ∧ ∀ j y, d.1[j]? = some y → P j y := by
  choose y hy hw hP using fun j : Fin d₀.1.length => h j d₀.1[j] (List.getElem?_eq_getElem j.2)
  have hlen : (List.ofFn y).length = d₀.1.length := List.length_ofFn
  have hget {j : ℕ} {x : S.Layer} (hx : (List.ofFn y)[j]? = some x) :
      ∃ hj : j < d₀.1.length, y ⟨j, hj⟩ = x := by
    obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hx
    exact ⟨hlen ▸ hj, by simpa using e⟩
  have hd : S.IsWeb [] (w d₀.1.length) (List.ofFn y) := by
    have := isWeb_of_levels (d := List.ofFn y) (w := w) fun j x hx => by
      obtain ⟨hj, rfl⟩ := hget hx
      exact hw ⟨j, hj⟩
    rwa [h₀, hlen] at this
  have hL : ∀ L ≤ d₀.1.length, levelWord [] (List.ofFn y) L = w L := by
    rintro (- | L) hL
    · exact h₀.symm
    · rw [levelWord, List.getElem?_eq_getElem (hlen.symm ▸ hL), Option.elim_some, List.getElem_ofFn,
        (hw ⟨L, hL⟩).2]
  refine ⟨⟨List.ofFn y, hd⟩, WebDrawing.Numbers.ext hlen (funext fun L => ?_) (funext fun j => ?_)
    (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_), hL, fun j x hx => ?_⟩
  · obtain - | L := L
    · rfl
    simp only [numbers, levelWord]
    rcases lt_or_ge L d₀.1.length with hL | hL
    · obtain ⟨h₁, -, h₂, h₃⟩ := hy ⟨L, hL⟩
      rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem (hlen.symm ▸ hL)]
      simp only [Option.elim_some, List.getElem_ofFn, List.length_append, h₁, h₂, h₃]
      rfl
    · rw [List.getElem?_eq_none hL, List.getElem?_eq_none (hlen.symm ▸ hL)]
      rfl
  all_goals first
    | (obtain ⟨hj, rfl⟩ := hget hx
       exact hP ⟨j, hj⟩)
    | (simp only [numbers]
       rcases lt_or_ge j d₀.1.length with hL | hL
       · obtain ⟨h₁, h₂, h₃, h₄⟩ := hy ⟨j, hL⟩
         rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem (hlen.symm ▸ hL)]
         simpa only [Option.elim_some, List.getElem_ofFn]
       · rw [List.getElem?_eq_none hL, List.getElem?_eq_none (hlen.symm ▸ hL)]
         rfl)

end Skein.PlanarWebSignature
