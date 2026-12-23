/-
Gauge transformations which are one in the cores of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedGauge

/-!
# The exchange of two copies of the plug and gauge transformations

Off the cores, the complex structure which exchanges two copies of the plug turns the fields of the
first copy.  So it is the official complex structure where a gauge transformation is not one, if it
is one in the cores.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.actsAs`: **both complex structures agree.**
-/

open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexSurface UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}

/-- Values between zero and one. -/
private theorem exchangeBox_mem (p : EuclideanSpace ℝ (Fin 3)) :
    s.exchangeBox p ∈ Icc (0 : ℝ) 1 := by
  have h1 (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  exact unitInterval.mul_mem (unitInterval.mul_mem (h1 _) (h1 _)) (h1 _)

/-- The angle is zero or a right angle, or it is between them. -/
private theorem exchangeAngle_mem (y : M) : N.exchangeAngle s y ∈ Icc 0 (Real.pi / 2) := by
  have h1 : N.coreFunction (fun _ => s.exchangeBox) y ∈ Icc (0 : ℝ) 1 := by
    by_cases hy : ∃ j, y ∈ (N.handle j).target
    · obtain ⟨j, hy⟩ := hy
      rw [← (N.handle j).right_inv hy,
        N.coreFunction_handle ((N.isScaled j).source_eq ▸ (N.handle j).map_target hy)]
      exact exchangeBox_mem _
    · push Not at hy
      rw [N.coreFunction_eq_zero hy]
      exact unitInterval.zero_mem
  have h2 := Real.pi_pos
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.2 h1.2),
    mul_le_of_le_one_right (by positivity) (sub_le_self 1 h1.1)⟩

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] {V V' : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Z : StripSize g}
  {G G' : ExactField o} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Q : DataPath M V}
  {Q' : DataPath M V'} {z : V} {z' : V'} {β : (Q.datum z).ZeroTerm} {β' : (Q'.datum z').ZeroTerm}
  {J C}

/-- **Off the cores the exchange is the official complex structure.** -/
theorem AlignedField.IsExchange.actsAs (h : N.IsExchange s Z G G' m β β' J C)
    {u : (Q.datum z).turns}
    (hu : ∀ y, (N.exchangeSide s m (-1) G 0 0).cosine y ≠ 0 → u.1 y = 1) :
    ActsAs (H₁ := IntervalFunctions g Z.α Z.β)
      (H' := WithLp 2 (IntervalFunctions g Z.α Z.β ×
        Completion (SmoothSection (Q'.datum z').pairs)))
      J (Q.datum z).isComplexField.term (turnValues u) := by
  obtain ⟨h, rfl, -⟩ := h
  refine h.actsAs fun y hy => hu y fun h0 => hy ?_
  have h1 : Real.cos (N.exchangeAngle s y) = 0 := by simpa [AlignedField.exchangeSide] using h0
  have h2 := exchangeAngle_mem (N := N) (s := s) y
  have h3 : N.exchangeAngle s y = Real.pi / 2 := by
    by_contra h3
    have h4 := Real.cos_pos_of_mem_Ioo (x := N.exchangeAngle s y)
      ⟨by linarith [h2.1, Real.pi_pos], h2.2.lt_of_ne h3⟩
    exact h4.ne' h1
  change -1 * Real.sin (N.exchangeAngle s y) = -1
  rw [h3, Real.sin_pi_div_two, mul_one]

end SeibergWitten.HeegaardPlug
