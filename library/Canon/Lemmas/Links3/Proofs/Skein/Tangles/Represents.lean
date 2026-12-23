import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Thickenings

/-!
# Classes of thickenings

A stated tangle of framed curves *represents* the class of a stated tangle of bands when its
thickenings are in that class.

## Main definitions and results

* `Published3.Links.Tangles.Represents α T`: the thickenings of `α` are in the class of `T`.
* `Published3.Links.Tangles.Represents.of_isIsotopic`: isotopic tangles represent the same classes.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.Tangles

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The isotopy class of a stated tangle of bands. -/
abbrev bandClass (T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) :
    Skein.StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ :=
  Quot.mk _ T

/-- The stated tangle `α` of framed curves represents the class of the stated tangle `T` of
bands: a thickening of `α` is in the class of `T`. -/
def Represents (α : Canon.Skein.StatedTangle F)
    (T : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) : Prop :=
  ∃ T', IsThickening α T' ∧ bandClass T' = bandClass T

variable {α β : Canon.Skein.StatedTangle F}
  {T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}

/-- A tangle represents the classes of its thickenings. -/
theorem IsThickening.represents (h : IsThickening α T) : Represents α T := ⟨T, h, rfl⟩

/-- A tangle represents the whole class of a tangle of bands. -/
theorem Represents.congr (h : Represents α T) (e : bandClass T = bandClass T') :
    Represents α T' :=
  let ⟨T₀, h₀, e₀⟩ := h
  ⟨T₀, h₀, e₀.trans e⟩

variable [T2Space F]

/-- All thickenings of isotopic tangles are in one class. -/
theorem bandClass_eq_of_isIsotopic (h : α.IsIsotopic β) (hT : IsThickening α T)
    (hT' : IsThickening β T') : bandClass T = bandClass T' := by
  induction h generalizing T T' with
  | rel _ _ h => exact Quot.sound (hT.isotopicB_of_isotopyStep hT' h)
  | refl => exact Quot.sound (hT.isotopicB hT')
  | symm _ _ _ ih => exact (ih hT' hT).symm
  | trans _ γ _ _ _ ih ih' =>
    obtain ⟨T₀, h₀⟩ := exists_isThickening γ
    exact (ih hT h₀).trans (ih' h₀ hT')

/-- **Isotopic tangles represent the same classes.** -/
theorem Represents.of_isIsotopic (h : α.IsIsotopic β) (hβ : Represents β T) : Represents α T := by
  obtain ⟨T', hT', e⟩ := hβ
  obtain ⟨T₀, h₀⟩ := exists_isThickening α
  exact ⟨T₀, h₀, (bandClass_eq_of_isIsotopic h h₀ hT').trans e⟩

/-- A tangle represents one class. -/
theorem Represents.bandClass_eq (h : Represents α T) (h' : Represents α T') :
    bandClass T = bandClass T' := by
  obtain ⟨T₀, h₀, e₀⟩ := h
  obtain ⟨T₁, h₁, e₁⟩ := h'
  exact e₀.symm.trans ((Quot.sound (h₀.isotopicB h₁)).trans e₁)

end Published3.Links.Tangles
