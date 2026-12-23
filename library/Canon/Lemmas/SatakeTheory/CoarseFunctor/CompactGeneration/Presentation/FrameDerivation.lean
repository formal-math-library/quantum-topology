import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Basic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualSections

/-!
# Derivations of framed families

* `SatakeTheory.CoarseFunctor.Presentation.base_eq_zero_of_isPoint`: a derivation that kills a frame
  kills the functions that the frame gives on the scheme of frames.
-/

noncomputable section

universe u

open TrivSqZeroExt
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FrameScheme)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} {R : Type u} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C R} {w : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- **Derivations that kill a frame** kill its point of the scheme of frames. -/
theorem base_eq_zero_of_isPoint (hc : FDComod.IsComatrix (k := k) c) {Q : FrameScheme C c m a}
    (hT : Function.Surjective (T.cech c (m - 1))) (hw : T.IsFrame c m w) {x : Q.A →ₐ[k] R}
    (hx : Q.IsPoint x T w) {y : Atiyah T} (hy : ∀ i, y.mapPair (w i) = 0) (f : Q.A) :
    y.base (x f) = 0 := by
  obtain ⟨E, s, -⟩ := exists_dualFamily T
  obtain ⟨g, F, hF⟩ := FamilyDerivation.exists_isExpansion s y
  have hFs : F.mapPair ∘ w = s.mapPair ∘ w := funext fun i ↦ (hF.mapPair_eq _).trans <| by
    have h : s.mapPair (0 : T.P₀.rows c × T.P₁.rows c) = 0 := by simp
    have h' : E.baseSMul c (inr 1) 0 = 0 := by simp [TwoChartTorsor.baseSMul]
    rw [hy, h, h', add_zero]
    rfl
  have h := (Q.existsUnique_point (s.surjective_cech hc hT) (s.isFrame hc
    (TwoChartTorsor.surjective_cech_mono hT (by omega)) hw)).unique (hFs ▸ Q.map F hx) (Q.map s hx)
  have h₁ := (hF.apply_eq (x f)).symm.trans (DFunLike.congr_fun h f)
  simpa using congrArg snd h₁

end SatakeTheory.CoarseFunctor.Presentation

end
