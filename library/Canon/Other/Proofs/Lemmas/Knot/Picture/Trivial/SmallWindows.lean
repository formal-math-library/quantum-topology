import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.FlatWindow
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.IsotopyWindow
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseWindow
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.VerticalWindow

/-!
# Nice surfaces have small windows

Every place and time has arbitrarily small windows of a nice surface: of isotopy where no
critical point is over it, flat at a degenerate critical point, Morse at a non-degenerate one.

## Main results

* `LinkCobordism.IsNice.hasSmallWindows`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A nice surface has arbitrarily small windows everywhere. -/
theorem IsNice.hasSmallWindows (hT : T.IsNice) : T.HasSmallWindows := by
  intro x t ht δ hδ
  by_cases hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ¬ T.IsCriticalPoint p
  · obtain ⟨r, a, b, hr, ha, hb, ha', hb', hab, hwin⟩ := T.exists_isIsotopyWindow ht hreg
      (fun p _ _ _ => hT.cusp p) hT.contact hδ
    exact ⟨r, a, b, hr, ha, hb, ha', hb', hab, .inl hwin⟩
  push Not at hreg
  obtain ⟨p, -, rfl, rfl, hp⟩ := hreg
  have hI : p.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨ht.1.lt_of_ne fun h => (hT.generic_zero.1 p ⟨hp.1, h.symm, mem_univ _⟩).1 hp,
      ht.2.lt_of_ne fun h => (hT.generic_one.1 p ⟨hp.1, h, mem_univ _⟩).1 hp⟩
  by_cases hnd : T.IsNondegenerateCriticalPoint p
  · obtain ⟨r, a, b, hr, ha, ha', hb', hb, hwin⟩ : ∃ r a b : ℝ, r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧
        p.2 < b ∧ b < p.2 + δ ∧ T.IsLayeredWindow (shadowPoint p) r a b := by
      by_cases hv : T.HasNoVerticalTangent p
      exacts [exists_isLayeredWindow hT hnd hv hδ, exists_isLayeredWindow_of_vertical hT hnd hv hδ]
    exact ⟨r, a, b, hr, ha, hb, .inl ha', .inl hb', ⟨ha'.le, hb'.le⟩, .inr (.inl hwin)⟩
  · obtain ⟨r, a, b, hr, ha, ha', hb', hb, hwin⟩ := exists_isFlatWindow hT hp hI hnd hδ
    exact ⟨r, a, b, hr, ha, hb, .inl ha', .inl hb', ⟨ha'.le, hb'.le⟩, .inr (.inr hwin)⟩

end Canon.LinkCobordism
