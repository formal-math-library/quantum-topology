import Canon.TemperleyLieb.Fusion
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# The objects of the Jones–Wenzl idempotent

The idempotent of `jwKaroubi` is independent of the witness that was chosen: it comes from every
Jones–Wenzl idempotent there is, and from the element of Wenzl's recursion when the denominators
of that recursion are invertible. So does its image in the Karoubi envelope of the quotient by
the negligible morphisms.
-/

namespace TemperleyLiebB

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- When the Temperley–Lieb algebra on `a` strands has a Jones–Wenzl idempotent `f`, the object
`jwKaroubi k δ a` is the object `a` with `f`, whichever witness of existence was chosen. -/
theorem jwKaroubi_of_isJonesWenzlIdempotent {a : ℕ} {f : TL k δ a}
    (hf : IsJonesWenzlIdempotent f) :
    jwKaroubi k δ a = ⟨TLCat.obj k δ a, f, hf.1⟩ := by
  have hex : ∃ g : TL k δ a, IsJonesWenzlIdempotent g := ⟨f, hf⟩
  have huniq : hex.choose = f :=
    ((isInternalClasp_iff_isJonesWenzlIdempotent _).2 hf).eq
      ((isInternalClasp_iff_isJonesWenzlIdempotent _).2 hex.choose_spec)
  have key : ∀ (x : TL k δ a) (hx : x * x = x), x = f →
      (⟨TLCat.obj k δ a, x, hx⟩ : Idempotents.Karoubi (TLCat k δ)) =
        ⟨TLCat.obj k δ a, f, hf.1⟩ := by
    rintro x hx rfl
    rfl
  exact (dif_pos hex).trans (key _ hex.choose_spec.1 huniq)

/-- When the Chebyshev values `Δ 0, …, Δ (a - 1)` are units, the object `jwKaroubi k δ a` is
the object `a` with the element of Wenzl's recursion. -/
theorem jwKaroubi_of_isUnit {a : ℕ}
    (hΔ : ∀ j : ℕ, j < a → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    jwKaroubi k δ a = ⟨TLCat.obj k δ a, jonesWenzl k δ a, jonesWenzl_mul_self hΔ⟩ :=
  jwKaroubi_of_isJonesWenzlIdempotent (isJonesWenzlIdempotent_jonesWenzl hΔ)

/-- When the Chebyshev values `Δ 0, …, Δ (j - 1)` are units, the functor that the quotient by
the negligible morphisms induces between the Karoubi envelopes sends `jwKaroubi k δ j` to the
object `j` of the quotient with the class of the element of Wenzl's recursion. -/
theorem functorExtension₂_obj_jwKaroubi_of_isUnit {j : ℕ}
    (hΔ : ∀ l : ℕ, l < j → IsUnit ((Polynomial.Chebyshev.S k l).eval δ)) :
    ((Idempotents.functorExtension₂ _ _).obj (Quotient.functor (negligibleRel k δ))).obj
        (jwKaroubi k δ j) =
      ⟨⟨TLCat.obj k δ j⟩, (Quotient.functor (negligibleRel k δ)).map
        (jonesWenzl k δ j : TLCat.obj k δ j ⟶ TLCat.obj k δ j),
        (Functor.map_comp _ _ _).symm.trans
          (congrArg (fun e : TLCat.obj k δ j ⟶ TLCat.obj k δ j =>
            (Quotient.functor (negligibleRel k δ)).map e) (jonesWenzl_mul_self hΔ))⟩ := by
  rw [jwKaroubi_of_isUnit hΔ]
  rfl

end TemperleyLiebB
