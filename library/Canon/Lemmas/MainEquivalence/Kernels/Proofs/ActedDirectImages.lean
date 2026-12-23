import Canon.Lemmas.MainEquivalence.DegreeParts.ActedImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedTorusStep

/-!
# Direct images of sheaves with actions

A group acts on a prestack `W` and on a sheaf on `A × W`, where `A` is a perfect Artin stack.  Then
it acts on the direct image of the sheaf on `W`.

## Main results

* `ActedSheaf.exists_directImage`: the direct image with its action.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A W : Prestack k} {H : Type*} [Group H]
  {s : H → (W ⟶ W)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))

/-- **Direct images of sheaves with actions** have actions. -/
theorem ActedSheaf.exists_directImage (hA : IsPerfectArtinStack A)
    (R : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ)) :
    ∃ (M : ActedSheaf hs) (a : (colourPullback (prod.snd A W)).obj M.obj ⟶ R.obj),
      IsDirectImage _ a ∧ ∀ σ, (colourPullback (prod.snd A W)).map (M.move σ).hom ≫
        pullImage (prod.map_snd (𝟙 A) (s σ)) a = a ≫ (R.move σ).hom := by
  obtain ⟨M, a, ha⟩ := exists_isDirectImage hA W R.obj
  exact ActedObject.exists_couniversal (fun σ τ => colourPullback_of_comp (hs σ τ)) R
    (fun σ => (colourPullback_of_comp (prod.map_snd (𝟙 A) (s σ))).trans (colourPullback_comp rfl))
    ha fun σ => ha.pullImage hA (s σ)

end SatakeTheory.MainEquivalence

end
