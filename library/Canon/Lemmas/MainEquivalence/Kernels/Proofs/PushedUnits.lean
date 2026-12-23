import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses

/-!
# Homology of classes and invertible classes

The homology of a class of sheaves along a morphism is unique. An invertible class on the target may
be taken out of it.

## Main results

* `SatakeTheory.MainEquivalence.IsPushedClass.unique`
* `SatakeTheory.MainEquivalence.IsPushedClass.mul_isUnit`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P S : Prestack k} {p : P ⟶ S} {f : SheafClasses P}
  {e e' : SheafClasses S}

/-- **The homology of a class is unique.** -/
theorem IsPushedClass.unique (h : IsPushedClass p f e) (h' : IsPushedClass p f e') : e = e' := by
  obtain ⟨F, E, η, hη, rfl, rfl⟩ := h
  obtain ⟨E', rfl⟩ : ∃ E' : sheafColours S, toSkeleton E' = e' := Quotient.exists_rep e'
  obtain ⟨ζ, hζ⟩ := h'.exists_isUniversalArrowTo
  obtain ⟨d, hd⟩ := (hη E').2 ζ
  have hd' : η ≫ (colourPullback p).map d = ζ := hd
  have := hη.isIso_of_comp (hd'.symm ▸ hζ)
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨asIso d⟩

/-- **Homology of products with invertible classes.** -/
theorem IsPushedClass.mul_isUnit (h : IsPushedClass p f e) {c : SheafClasses S} (hc : IsUnit c) :
    IsPushedClass p (pullbackClass p c * f) (c * e) := by
  obtain ⟨F, E, η, hη, rfl, rfl⟩ := h
  obtain ⟨c', h₁⟩ := hc.exists_right_inv
  have h₂ := (mul_comm c' c).trans h₁
  obtain ⟨B, rfl⟩ : ∃ B : sheafColours S, toSkeleton B = c := Quotient.exists_rep c
  obtain ⟨B', rfl⟩ : ∃ B' : sheafColours S, toSkeleton B' = c' := Quotient.exists_rep c'
  obtain ⟨i⟩ : Nonempty (B ⊗ B' ≅ 𝟙_ _) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((Skeleton.toSkeleton_tensorObj B B').trans h₁)
  obtain ⟨j⟩ : Nonempty (B' ⊗ B ≅ 𝟙_ _) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
    ((Skeleton.toSkeleton_tensorObj B' B).trans h₂)
  refine ⟨_, _, _, hη.whiskerLeft_of_invertible j i, ?_, ?_⟩
  · rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback]
  · rw [Skeleton.toSkeleton_tensorObj]

end SatakeTheory.MainEquivalence

end
