/-
Gauge transformations of the second copy which are one in the cores of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeGauge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedExchange

/-!
# Gauge transformations of the second copy of the plug

Two copies of the plug are exchanged by a complex structure. If they change places, then the
opposite structure turns the fields of the second copy off the cores. So it is the official complex
structure where a gauge transformation of this copy is not one, if it is one in the cores.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.actsAs_snd`: **both complex structures
  agree.**
-/

open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff Matrix
open private exchangeAngle_mem from Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeGauge
open private exists_sides from Canon.Lemmas.SeibergWitten.HeegaardPlug.SwappedExchange

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} [CompactSpace M]
  [T2Space M] [ConnectedSpace M] {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Z : StripSize g} {G G' : ExactField o}
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Q : DataPath M V} {Q' : DataPath M V'} {z : V}
  {z' : V'} {β : (Q.datum z).ZeroTerm} {β' : (Q'.datum z').ZeroTerm} {J C}

/-- **Off the cores the exchange is the official complex structure** of the second copy, after both
copies have changed places. -/
theorem AlignedField.IsExchange.actsAs_snd (h : N.IsExchange s Z G G' m β β' J C)
    {u : (Q'.datum z').turns} (hu : ∀ y, Real.cos (N.exchangeAngle s y) ≠ 0 → u.1 y = 1) :
    ActsAs (-(swapCopies _ _).arrowCongr (swapCopies _ _) J) (Q'.datum z').isComplexField.term
      (turnValues u) := by
  obtain ⟨h, rfl, -⟩ := h
  refine (exists_sides h).elim fun h' h1 => ?_
  rw [neg_eq_iff_eq_neg.2 h1]
  refine h'.actsAs fun y hy => hu y fun h0 => hy ?_
  have h2 := exchangeAngle_mem (N := N) (s := s) y
  have h3 : N.exchangeAngle s y = Real.pi / 2 := by
    by_contra h3
    have h4 := Real.cos_pos_of_mem_Ioo (x := N.exchangeAngle s y)
      ⟨by linarith [h2.1, Real.pi_pos], h2.2.lt_of_ne h3⟩
    exact h4.ne' h0
  change -1 * Real.sin (N.exchangeAngle s y) = -1
  rw [h3, Real.sin_pi_div_two, mul_one]

end SeibergWitten.HeegaardPlug
