import Canon.Lemmas.WFoam.SKTG.AlphaRelators
import Canon.WFoam.Compatible.Map

/-!
# The square of compatible expansions

The sum of the two directions of each chord is a linear map `α : 𝒜ᵘ → 𝒜ˢʷ` on the spaces of chord
and arrow diagrams, and families `Zᵘ` and `Zʷ` are compatible exactly when `Zʷ ∘ a = α ∘ Zᵘ`.

## Main results

* `WFoamB.exists_forall_isSquareCompatible_iff`
-/

namespace WFoamB

open IsFoamOf SKTG

/-- **The square of compatible families**: there is a linear map `α` from chord diagrams to arrow
diagrams that sends each diagram to the sum over all ways to direct its chords, and `Zᵘ` and `Zʷ`
are compatible exactly when the square `Zʷ ∘ a = α ∘ Zᵘ` commutes. -/
theorem exists_forall_isSquareCompatible_iff (K : Type*) [Field K] :
    ∃ α : ChordSpace.Raw K →ₗ[K] ArrowSpace.Raw K true,
      (∀ d : ChordRel.Diag, α (ChordSpace.mk K (Finsupp.single d 1)) =
        ∑ T ∈ (Finset.range d.1.chords.length).powerset,
          ArrowSpace.of K true ((toFoam d.1).mapMarks (flipMark T))) ∧
      ∀ (Zu : ∀ β : sKTGSig.Kind, sKTG.Obj β → ∀ m, ChordSpace K β m)
        (Zw : ∀ β : oSkeletonSig.Kind, wTFo.Obj β → ∀ m, ArrowSpace K true β m),
        IsSquareCompatible K Zu Zw ↔ ∀ (x : Σ β : sKTGSig.Kind, sKTG.Obj β) (m : ℕ),
          (Zw (foamMap x).1 (foamMap x).2 m).1 = α (Zu x.1 x.2 m).1 := by
  have hα (c : ChordRel.Diag →₀ K) (hc : c ∈ ChordRel K) :
      ((ArrowSpace.mk K true).comp (IsCompatible.alphaLin K)) c = 0 := by
    refine (IsCompatible.mk_alphaLin_eq (c' := 0) ?_).trans (by simp)
    exact ((Submodule.Quotient.mk_eq_zero _).2 hc).trans (map_zero _).symm
  refine ⟨(ChordRel K).liftQ _ hα, fun d => ?_, fun Zu Zw => forall₂_congr fun x m => ?_⟩
  · refine ((ChordRel K).liftQ_apply _ _).trans ?_
    simp [IsCompatible.alphaLin, ArrowSpace.of]
  · constructor
    · rintro ⟨c, hc, h⟩
      rw [← hc, ← h]
      rfl
    · intro h
      obtain ⟨c, hc⟩ := Submodule.mkQ_surjective (ChordRel K) (Zu x.1 x.2 m).1
      exact ⟨c, hc, by rw [h, ← hc]; rfl⟩

end WFoamB
