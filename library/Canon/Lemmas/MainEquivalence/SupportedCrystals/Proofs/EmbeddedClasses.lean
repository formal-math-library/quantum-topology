import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedParts

/-!
# Classes of crystals that vanish off an embedded part

A class of crystals that vanishes at the points over fields off an embedded part is determined by
its pullback to this part.

## Main results

* `MainEquivalence.VanishesAt.mul`: products vanish where the first factor does.
* `MainEquivalence.IsEmbeddedPart.eq_of_pullbackClass_eq`: equality can be checked on the part.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral SatakeTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open SatakeTheory.Tori (toSkeleton_colourPullback)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {a b : SheafClasses P.deRham}

/-- Products vanish where the first factor does. -/
theorem VanishesAt.mul {x : P.obj} (h : VanishesAt a x) (b : SheafClasses P.deRham) :
    VanishesAt (a * b) x := by
  have := VanishesAt.prod (s := ![a, b]) (i := 0) h
  rwa [Fin.prod_univ_two] at this

/-- **Classes that vanish off an embedded part** are determined by their pullback to it. -/
theorem IsEmbeddedPart.eq_of_pullbackClass_eq (hΦ : IsEmbeddedPart Φ) (hP : IsSeenAtFields P)
    (ha : ∀ x ∈ pointsOff Φ, IsField (P.p.obj x) → VanishesAt a x)
    (hb : ∀ x ∈ pointsOff Φ, IsField (P.p.obj x) → VanishesAt b x)
    (h : pullbackClass (deRhamMap Φ) a = pullbackClass (deRhamMap Φ) b) : a = b := by
  obtain ⟨M, rfl⟩ : ∃ M : sheafColours P.deRham, toSkeleton M = a := Quotient.exists_rep a
  obtain ⟨N, rfl⟩ : ∃ N : sheafColours P.deRham, toSkeleton N = b := Quotient.exists_rep b
  rw [← toSkeleton_colourPullback, ← toSkeleton_colourPullback] at h
  obtain ⟨i⟩ := Prestack.toSkeleton_eq_toSkeleton_iff.1 h
  exact Prestack.toSkeleton_eq_toSkeleton_iff.2
    (LanglandsTheory.Kashiwara.nonempty_iso_of_bijective_map _
      (hΦ.bijective_colourPullback_map hP ha) (hΦ.bijective_colourPullback_map hP hb) i)

end MainEquivalence

end
