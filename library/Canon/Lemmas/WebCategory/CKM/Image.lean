/-
The essential image of a functor of CKM type.
-/
import Canon.Skein.Spider.CKMGamma

/-!
# The essential image of a functor of CKM type

* `Skein.CKM.GammaFunctor.essImage_eq`: it consists of the objects isomorphic to tensor products
  of exterior powers and their duals.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.CKM

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

namespace GammaFunctor

variable (Γ : GammaFunctor n q)

/-- The value on one strand is its representation. -/
noncomputable def colourIso (c : (signature n).Colour) :
    Γ.functor.obj (PlanarWebCategory.ofColour (relations n q) c) ≅ strandRep n q c :=
  if h : c.2 = 1 then
    eqToIso (by obtain ⟨k, e⟩ := c; subst h; rfl) ≪≫ Γ.upIso c.1 ≪≫ eqToIso (if_pos h).symm
  else
    eqToIso (by
      obtain ⟨k, e⟩ := c
      rcases Int.units_eq_one_or e with rfl | rfl
      · exact absurd rfl h
      · rfl) ≪≫ Γ.downIso c.1 ≪≫ eqToIso (if_neg h).symm

/-- The essential image is `Rep(SL_n)`. -/
theorem essImage_eq : Γ.functor.essImage = repSLn n q := by
  ext Y
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨X.word, ⟨e.symm ≪≫ PlanarWebCategory.wordIso Γ.functor Γ.colourIso X.word⟩⟩
  · rintro ⟨s, ⟨e⟩⟩
    exact ⟨⟨s⟩, ⟨PlanarWebCategory.wordIso Γ.functor Γ.colourIso s ≪≫ e.symm⟩⟩

end GammaFunctor

end Skein.CKM
