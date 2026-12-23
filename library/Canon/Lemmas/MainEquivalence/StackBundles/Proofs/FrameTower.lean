import Canon.Lemmas.MainEquivalence.StackBundles.Frames
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.DualPairCone

/-!
# Pullback of crystals to frames of vector bundles

Pullback of crystals to the frames of a vector bundle has universal arrows from its values to those
of iterated fibres, as frames are dual pairs with frames of the kernels.

## Main results

* `LanglandsStatement.StackBundle.exists_hasIteratedFibres_frames`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (preservesSmallColimits_underlyingPullback_field)

namespace LanglandsStatement.StackBundle

/-- **Pullback of crystals to the frames of a vector bundle** has universal arrows from its values
to those of iterated fibres of positive degrees. -/
theorem exists_hasIteratedFibres_frames {k : Type u} [Field k] [CharZero k]
    {X : ClassicalPrestack k} (hX : X.HasSmoothCharts) {r : ℕ} (V : StackBundle X r) :
    ∃ l : List ℤ, (∀ m ∈ l, 0 < m) ∧
      HasIteratedFibres (pullbackCrystals (elementsProj X V.frames)) l := by
  induction r generalizing X with
  | zero =>
    have := isEquivalence_pullback_of_surjective (Φ := elementsProj X V.frames)
      (fun a b => ⟨fun _ _ h => CategoryOfElements.ext _ _ _ h, fun φ =>
        ⟨⟨φ, Subtype.ext (funext fun i => i.elim0)⟩, rfl⟩⟩) fun a => by
          have : Subsingleton (V.module a) := Module.rankAtStalk_eq_zero_iff_subsingleton.1
            (funext (V.rankAtStalk_eq a))
          exact ⟨⟨a, ⟨fun i => i.elim0, Subsingleton.elim _ _⟩⟩, rfl⟩
    exact ⟨[], by simp, .of_fullyFaithful _⟩
  | succ r ih =>
    obtain ⟨l, hl, hV⟩ := ih (hX.elementsPrestack V.hasSmoothElements_dualPairs) V.kernel
    obtain ⟨_, _⟩ : ∃ _ : (pullbackCrystals (elementsProj X V.dualPairs)).CommShift ℤ,
        (pullbackCrystals (elementsProj X V.dualPairs)).IsTriangulated :=
      FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
        (preservesSmallColimits_underlyingPullback_field _)
    have := isEquivalence_pullback_of_surjective V.bijective_consFrame_map V.exists_hom_consFrame
    have e : pullbackCrystals (elementsProj X V.dualPairs) ⋙
        pullbackCrystals (elementsProj _ V.kernel.frames) =
          pullbackCrystals (V.consFrame.comp (elementsProj X V.frames)) :=
      pullbackCrystals_comp rfl
    have h := (V.hasIteratedFibres_dualPairs hX).comp _ hV
    rw [e, ← pullbackCrystals_comp rfl] at h
    refine ⟨_, ?_, h.of_comp⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro m (hm | rfl)
    exacts [hl m hm, by positivity]

end LanglandsStatement.StackBundle
