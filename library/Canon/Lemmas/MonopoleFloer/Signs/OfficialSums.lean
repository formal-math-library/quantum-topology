/-
The official signs of monopole equations beside operators over a line.
-/
import Canon.Lemmas.MonopoleFloer.Signs.OppositeLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeTurns

/-!
# Official signs of ends

Operators over a line stand beside the adjoints of the linearised monopole equations, which are read
backwards.  The limits are pairs of a limit of the first operators and one of the equations.  The
signs of the first operators and the official signs of the equations determine the signs of these
direct sums, if the index is even.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns`: **the official signs of ends.**

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathLine.oppositeSigns_eq`: the signs on paths are
  unique.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.exists_areEndSigns`: official signs exist.
* `FurtherProofs.MonopoleKnot.SliceDatum.AreEndSigns.eq_mul`: **the sign of an operator** beside
  the equations with further equations.
-/

open Filter MeasureTheory Topology UniformSpace
open ContinuousLinearMap (adjoint)
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction
open private corner_carried_mem from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

/-- The sign of an operator beside an adjoint one, if the second operator has further equations. -/
private theorem InstantonKnot.AreAdjointSums.eq_mul_clockPath {H₁ H₂ 𝓛 𝓜 : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓜 → H₂ →L[ℝ] H₂}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
    {σ₂ : 𝓜 → 𝓜 → BorderFunction (SquarePaths H₂) (SquarePaths H₂)}
    {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
      (SquarePaths (WithLp 2 (H₁ × H₂)))}
    (h : AreAdjointSums (one_mul (1 : ℝ)) R₁ R₂ (fun l : 𝓛 × 𝓜 => β₁ l.1) (fun l => β₂ l.2)
      (fun l m => σ₁ l.1 m.1) (fun l m => σ₂ l.2 m.2) τ) {l m : 𝓛} {s t : 𝓜} {k n : ℕ}
    (hkn : Even (k + n)) {b : ℝ →ᵇ H₂ →L[ℝ] H₂} (h₀ : Tendsto b atBot (𝓝 (β₂ s)))
    (h₁ : Tendsto b atTop (𝓝 (β₂ t))) {w : Fin n → SquarePaths H₂}
    {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin k → ℝ)}
    (m₁ : corner S₁ ∈ greenHull 1 R₁ (β₁ l) (β₁ m)) (i₁ : S₁.IsInvertible)
    (i₂ : (clockPath R₂ w b).IsInvertible) {c : ℤ}
    (hc : corner (clockPath R₂ w b) ∈ greenHull 1 R₂ (β₂ s) (β₂ t) →
      σ₂ s t (clockPath R₂ w b) = c) : τ (l, s) (m, t) (greenTogether S₁
        (withColumns (greenOperator (adjoint R₂) (adjointTerm b)) w)) = σ₁ l m S₁ * c := by
  have h2 := areAdjoint_clockPath R₂ w b
  rw [← hc (subset_hull _ ⟨b, by simpa using h₀, by simpa using h₁, h2.corner_fst⟩)]
  exact h.eq_mul (s := (l, s)) (t := (m, t)) hkn (by simpa using h₀) (by simpa using h₁) h2 m₁ i₁ i₂

namespace MonopoleKnot.SliceDatum

variable {D : SliceDatum} {β : D.ZeroTerm} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {σ σ' : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))}

section Unique

private theorem carried_apply_mk {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {A : E ≃L[ℝ] E'} {B : F ≃L[ℝ] F'} {p q : ℕ}
    (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) (J : E) (c : Fin p → ℝ) :
    carried A B S (A J, c) = (B (S (J, c)).1, (S (J, c)).2) :=
  congrArg (fun x => (B (S (x, c)).1, (S (x, c)).2)) (A.symm_apply_apply J)

variable (hβ : (D.line (.const ℝ β)).IsInvertible) (h : IsPathLine β ρ σ) (h' : IsPathLine β ρ σ')
  {s t : D.Limit} {p q : ℕ}
  {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
    SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
include hβ h h'

/-- **The signs on paths are unique.** -/
theorem IsPathLine.eq (hS : corner S ∈ greenHull (-1) (D.green β) (s.term - β) (t.term - β))
    (hi : S.IsInvertible) : σ s t S = σ' s t S := by
  obtain ⟨p', q', S₀, hS₀, i₀⟩ := (isGlueing_limits (D := D) 0 s s t).second.exists_isInvertible
  have h1 (J : D.spinc.pairs.jets) (c : Fin p' → ℝ) := carried_apply_mk (A := jetPaths hβ)
    (B := D.valuePaths) S₀ J c
  simp only [jetPaths_apply] at h1
  have h2 := h.apply_eq hS₀ i₀ h1
  have h3 : corner (carried (jetPaths hβ) D.valuePaths S₀) ∈
      greenHull (-1) (D.green β) (s.term - β) (t.term - β) := by
    refine subset_hull _ ?_
    rw [← carriedClass_lines hβ (by norm_num), corner_carried]
    exact comp_comp_mem_carriedClass hS₀
  rw [(h.isGreenLine.isSignedLine.orients s t).eq_mul_sign h3 hS h2.1 hi,
    (h'.isGreenLine.isSignedLine.orients s t).eq_mul_sign h3 hS h2.1 hi, h2.2,
    (h'.apply_eq hS₀ i₀ h1).2]

/-- **Opposite signs are unique.** -/
theorem IsPathLine.oppositeSigns_eq
    (hS : corner S ∈ greenHull 1 (oppositeOperator (D.green β)) (β - s.term) (β - t.term))
    (hi : S.IsInvertible) : oppositeSigns σ s t S = oppositeSigns σ' s t S := by
  rw [← neg_sub s.term, ← neg_sub t.term] at hS
  exact h.eq hβ h' (corner_carried_mem (by norm_num) hS) (isInvertible_carried hi)

end Unique

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  {𝓛 : Type*} {R₁ : PathOperator H₁} {β₁ : 𝓛 → H₁ →L[ℝ] H₁}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {τ₀ : 𝓛 × D.Limit → 𝓛 × D.Limit →
    BorderFunction (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))
      (SquarePaths (WithLp 2 (H₁ × Completion (SmoothSection D.pairs))))}

variable (D R₁ β₁ σ₁ ρ β τ₀) in
/-- **The official signs of ends.** The signs `τ₀` of operators over a line beside the adjoints of
the linearised monopole equations, read backwards, belong to the signs `σ₁` of the first operators
and to the official signs `ρ`. -/
def AreEndSigns : Prop :=
  (D.line (.const ℝ β)).IsInvertible ∧ ∃ σ, IsPathLine β ρ σ ∧
    AreAdjointSums (one_mul (1 : ℝ)) R₁ (oppositeOperator (D.green β))
      (fun l : 𝓛 × D.Limit => β₁ l.1) (fun l => β - l.2.term) (fun l m => σ₁ l.1 m.1)
        (fun l m => oppositeSigns σ l.2 m.2) τ₀

/-- **There are official signs** of ends. -/
theorem IsLimitLine.exists_areEndSigns [Nonempty 𝓛] (hρ : D.IsLimitLine ρ)
    (hβ : (D.line (.const ℝ β)).IsInvertible) (h₁ : IsGreenLine (one_mul (1 : ℝ)) R₁ β₁ σ₁) :
    ∃ τ₀, D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀ := by
  obtain ⟨σ, hσ⟩ := hρ.exists_isPathLine hβ
  obtain ⟨τ₀, h, -⟩ := (h₁.comp Prod.fst).exists_areAdjointSums
    (hσ.opposite.comp (Prod.snd : 𝓛 × D.Limit → D.Limit))
    (Classical.arbitrary 𝓛, .inr (Classical.arbitrary D.ComplexTerm))
  exact ⟨τ₀, hβ, σ, hσ, h⟩

variable (h : D.AreEndSigns β ρ R₁ β₁ σ₁ τ₀)
include h

omit [CompleteSpace H₁] in
/-- The official signs of ends are coherent. -/
theorem AreEndSigns.isGreenLine :
    IsGreenLine (one_mul (1 : ℝ)) (greenSum R₁ (adjoint (oppositeOperator (D.green β))))
      (fun l : 𝓛 × D.Limit => termSum (β₁ l.1) (adjoint (β - l.2.term))) τ₀ :=
  let ⟨_, _, _, h⟩ := h
  h.isGreenLine

/-- **The official sign of an operator** beside the equations with the further equations `w`. -/
theorem AreEndSigns.eq_mul (hσ : IsPathLine β ρ σ) {l m : 𝓛} {s t : D.Limit} {k n : ℕ}
    (hkn : Even (k + n)) {b : ℝ →ᵇ D.ZeroTerm} (h₀ : Tendsto b atBot (𝓝 (β - s.term)))
    (h₁ : Tendsto b atTop (𝓝 (β - t.term)))
    {w : Fin n → SquarePaths (Completion (SmoothSection D.pairs))}
    {S₁ : SquarePaths H₁ × (Fin 0 → ℝ) →L[ℝ] SquarePaths H₁ × (Fin k → ℝ)}
    (m₁ : corner S₁ ∈ greenHull 1 R₁ (β₁ l) (β₁ m)) (i₁ : S₁.IsInvertible)
    (i₂ : (clockPath (oppositeOperator (D.green β)) w b).IsInvertible) :
    τ₀ (l, s) (m, t) (greenTogether S₁
      (withColumns (greenOperator (adjoint (oppositeOperator (D.green β))) (adjointTerm b)) w)) =
        σ₁ l m S₁ * oppositeSigns σ s t (clockPath (oppositeOperator (D.green β)) w b) := by
  obtain ⟨hβ, σ', hσ', h⟩ := h
  refine h.eq_mul_clockPath (H₂ := Completion (SmoothSection D.pairs)) (β₂ := fun s => β - s.term)
    (σ₂ := oppositeSigns σ') hkn h₀ h₁ m₁ i₁ i₂ fun h2 => ?_
  generalize clockPath (oppositeOperator (D.green β)) w b = S at h2 i₂ ⊢
  exact hσ'.oppositeSigns_eq hβ hσ h2 i₂

end MonopoleKnot.SliceDatum

end FurtherProofs
