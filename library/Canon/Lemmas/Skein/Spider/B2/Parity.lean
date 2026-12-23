/-
The parity of the single strands of a B2 web.
-/
import Canon.Skein.Spider.B2Spider

/-!
# The parity of B2 webs

Every piece of a B2 web has an even number of single ends, so a web has as many single ends below
as above, up to an even number (`Skein.B2.hom_eq_zero_of_odd`).
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.B2

open PlanarWebSignature Strand

/-- The single ends of a web are even in number. -/
theorem even_of_isWeb {s t : List signature.Colour} {d : List signature.Layer}
    (h : signature.IsWeb s t d) : Even (s.count single + t.count single) := by
  induction d generalizing s with
  | nil =>
    obtain rfl := h
    exact ⟨_, rfl⟩
  | cons l d ih =>
    obtain ⟨-, -, rfl, h⟩ := h
    have h' := ih h
    have hp : Even (l.2.1.dom.count single + l.2.1.cod.count single) := by
      rcases l.2.1 with c | c | i
      · cases c <;> decide
      · cases c <;> decide
      · fin_cases i <;> decide
    simp only [List.count_append] at h' ⊢
    grind

/-- There are no webs with an odd number of single ends. -/
theorem hom_eq_zero_of_odd {K : Type u} [CommRing K] {v : Kˣ} {s t : List signature.Colour}
    (h : Odd (s.count single + t.count single)) (f : (⟨s⟩ : Spider v) ⟶ ⟨t⟩) : f = 0 := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  have h0 : webSpan K (S := signature) s t = ⊥ := Submodule.span_eq_bot.2 fun _ ⟨_, hd, _⟩ =>
    absurd (even_of_isWeb hd) (Nat.not_even_iff_odd.2 h)
  have : m = 0 := by simpa [h0] using hm
  exact Hom₂.mk_congr this

end Skein.B2
