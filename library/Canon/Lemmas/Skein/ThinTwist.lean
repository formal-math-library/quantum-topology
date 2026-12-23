/-
Every component of a framed oriented link has a twist of its framing.
-/
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Skein.StripSurgeryChart

/-!
# Twists of thin bands

In an oriented three-manifold the bands of a framed oriented link may be made so thin that every
component has a twist of its framing.

## Main results

* `Skein.IsFramingTwistAt.congr`: only the strips of width two matter.
* `Skein.IsBandFamily.exists_isFramingTwistAt`: the twist of a component.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} {k : Fin n}
  {a : ℝ × ℝ → M}

/-- Whether an annulus is the twist of a component depends on the annuli of the link only, not on
the values of their parametrisations outside the strip. -/
theorem IsFramingTwistAt.congr (h : IsFramingTwistAt o b k a) (hb' : IsBandFamily I b')
    (e : ∀ i s t, |t| ≤ 1 → b' i (s, t) = b i (s, t)) : IsFramingTwistAt o b' k a := by
  obtain ⟨-, hba, ⟨ρ, hρ, hc⟩, L, L', hL, hL', ht⟩ := h
  have e' : ∀ i s t, |t| ≤ 1 → Function.update b' k a i (s, t) = Function.update b k a i (s, t) :=
    fun i s t ht => by
      by_cases hi : i = k
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, e i s t ht]
  refine ⟨hb', hba.of_eqOn_strip (fun i => ?_) (fun i s t => ?_) e',
    ⟨ρ, hρ, fun s => (hc s).trans (e k _ 0 (by simp)).symm⟩, L, L',
    hL.trans (bandSet_congr_of_eqOn_strip e).symm,
    hL'.trans (bandSet_congr_of_eqOn_strip e').symm, ht⟩
  · by_cases hi : i = k
    · have := hba.1 k
      rwa [hi, Function.update_self, ← Function.update_self k a b]
    · rw [Function.update_of_ne hi]
      exact hb'.1 i
  · by_cases hi : i = k
    · have := hba.2.1 k s t
      rwa [hi, Function.update_self, ← Function.update_self k a b]
    · rw [Function.update_of_ne hi]
      exact hb'.2.1 i s t

/-- **Every component of a framed oriented link has a twist of its framing**, once the annuli are
thin enough: in an oriented three-manifold there is a width below which the link with thinner
annuli, which is isotopic to the given one, has a twist of the component `k`. -/
theorem IsBandFamily.exists_isFramingTwistAt [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (k : Fin n) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∃ hw : IsBandFamily I (Skein.thinBand w b),
      OrientedLinkClass.mk (Skein.thinBand w b) hw = OrientedLinkClass.mk b hb ∧
        ∃ a : ℝ × ℝ → M, IsFramingTwistAt o (Skein.thinBand w b) k a := by
  obtain ⟨c, -, w₀, hw₀, hW⟩ := exists_isWide_thinBand_at o hE hb.isBandGerm k 0
  refine ⟨min w₀ 1, lt_min hw₀ one_pos, fun w hw hw' => ?_⟩
  obtain ⟨φ, h⟩ := hW w hw (hw'.trans (min_le_left _ _))
  refine ⟨h.isBandFamily, Quotient.sound (OrientedFramedLink.isotopic_thinBand hb hw
    (hw'.trans (min_le_right _ _))).symm, _,
    (isFramingTwistAt_surgery_turnAngle h 0).2.congr h.isBandFamily fun i s t ht => ?_⟩
  refine Eq.symm (surgery_castAdd (ℓ := Fin.elim0) i ▸ ?_ :
    surgery (Skein.thinBand w b) φ k 0 c 1 _ Fin.elim0 (Fin.castAdd 0 i) (s, t) = _)
  rcases strip_cases h (isStripOn_turnAngle 0 Fin.elim0).flat i s ht with
    ⟨rfl, hs, heq⟩ | ⟨heq, -, -⟩
  · rw [heq, h.apply_eq hs ht]
    simp [angleStrip, turnAngle]
  · exact heq

end Skein
