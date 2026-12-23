import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.FrameTower
import Mathlib.CategoryTheory.Limits.FunctorToTypes

/-!
# Pullback of crystals to pairs of frames

Pullback of crystals to the pairs of frames of two vector bundles has universal arrows from its
values to those of iterated fibres.

## Main results

* `LanglandsStatement.StackBundle.exists_hasIteratedFibres_prod`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (preservesSmallColimits_underlyingPullback_field)

noncomputable section

namespace LanglandsStatement.StackBundle

/-- The frames of a bundle over the frames of another one, as pairs of frames. -/
def framePairs {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r r' : ℕ} (V : StackBundle X r)
    (V' : StackBundle X r') :
    ((X.elementsPrestack V.frames).elementsPrestack (V'.onElements V.frames).frames).toBasedCategory
      ⥤ᵇ (X.elementsPrestack (FunctorToTypes.prod V.frames V'.frames)).toBasedCategory where
  obj P := ⟨P.1.1, (P.1.2, P.2)⟩
  map φ := ⟨φ.1.1, Prod.ext φ.1.2 φ.2⟩
  w := rfl

/-- **Pullback of crystals to pairs of frames** of two vector bundles has universal arrows from its
values to those of iterated fibres of positive degrees. -/
theorem exists_hasIteratedFibres_prod {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    (hX : X.HasSmoothCharts) {r r' : ℕ} (V : StackBundle X r) (V' : StackBundle X r') :
    ∃ l : List ℤ, (∀ m ∈ l, 0 < m) ∧ HasIteratedFibres
      (pullbackCrystals (elementsProj X (FunctorToTypes.prod V.frames V'.frames))) l := by
  obtain ⟨l, hl, hV⟩ := exists_hasIteratedFibres_frames hX V
  obtain ⟨l', hl', hV'⟩ := exists_hasIteratedFibres_frames
    (hX.elementsPrestack V.hasSmoothElements_frames) (V'.onElements V.frames)
  obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals (elementsProj X V.frames)).CommShift ℤ,
      (pullbackCrystals (elementsProj X V.frames)).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  have := isEquivalence_pullback_of_surjective (Φ := framePairs V V')
    (fun a b => ⟨fun φ ψ h => CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
      (congrArg (·.val) h)), fun φ => ⟨⟨⟨φ.1, congrArg Prod.fst φ.2⟩, congrArg Prod.snd φ.2⟩, rfl⟩⟩)
    fun a => ⟨⟨⟨a.1, a.2.1⟩, a.2.2⟩, rfl⟩
  have e : pullbackCrystals (elementsProj X V.frames) ⋙
      pullbackCrystals (elementsProj _ (V'.onElements V.frames).frames) =
        pullbackCrystals ((framePairs V V').comp (elementsProj X _)) :=
    pullbackCrystals_comp rfl
  have h := hV.comp _ hV'
  rw [e, ← pullbackCrystals_comp rfl] at h
  exact ⟨_, by simpa [or_imp, forall_and] using ⟨hl', hl⟩, h.of_comp⟩

end LanglandsStatement.StackBundle

end
