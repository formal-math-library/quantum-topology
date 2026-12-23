/-
Static limits over other Green operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedSums
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies

/-!
# Static limits over other Green operators

The linearised equations along a pair are written with the inverse of one static operator. With the
inverse of another one they have another term of order zero. So a static end of a curve becomes a
static end over the other inverse operator, and its path of limits is moved by a constant term.

## Main definition

* `FurtherProofs.InstantonKnot.MovedEnd.shift`: the static end with the other terms.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.of_isOtherGreen`: **the equations along a pair.**
* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd.of_isOtherGreen`: static ends.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open Set
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace FurtherProofs.InstantonKnot.MovedEnd

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The static limits with the term `b` more. -/
def shift (s : MovedEnd H₁ H₂) (b : H₂ →L[ℝ] H₂) : MovedEnd H₁ H₂ where
  __ := s
  β₂ := s.β₂ + b
  start := s.start + b
  terms := s.terms.map (continuous_add_const b)

omit [CompleteSpace H₁] in
private theorem termSum_add (a : H₁ →L[ℝ] H₁) (b c : H₂ →L[ℝ] H₂) :
    termSum a (adjoint (b + c)) = termSum a (adjoint b) + termSum 0 (adjoint c) := by
  rw [map_add]
  exact ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm rfl)

/-- The path of limits is moved by a constant term. -/
theorem path_shift (s : MovedEnd H₁ H₂) (b : H₂ →L[ℝ] H₂) (κ : ℝ) (z : unitInterval) :
    s.path κ z = (s.shift b).path κ z - termSum 0 (adjoint b) := by
  refine eq_sub_of_add_eq ?_
  rw [path, path, Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact (termSum_add _ _ _).symm
  · refine (add_right_comm _ _ _).trans (congrArg (· + _) (termSum_add _ _ _).symm)

end FurtherProofs.InstantonKnot.MovedEnd

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

private theorem greenOperator_of_isOtherGreen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R R₁ : PathOperator H} {b : H →L[ℝ] H} (h : IsOtherGreen b R R₁)
    (β : H →L[ℝ] H) (f : SquarePaths H) : ∃ g, R₁ f = R g ∧
      greenOperator R₁ (.const ℝ (β - b)) f = greenOperator R (.const ℝ β) g := by
  obtain ⟨G, hG, rfl⟩ := h.exists_equiv
  obtain ⟨g, rfl⟩ := G.surjective f
  have h1 (R : PathOperator H) (β : H →L[ℝ] H) (f : SquarePaths H) :
      greenOperator R (.const ℝ β) f = f + fibreMul volume 2 (.const ℝ β) (R f) := rfl
  have h2 : (R ∘L G.symm.toContinuousLinearMap) (G g) = R g :=
    congrArg R (G.symm_apply_apply g)
  have h3 : G g = g + fibreMul volume 2 (.const ℝ b) (R g) :=
    (DFunLike.congr_fun hG g).trans (h1 _ _ _)
  have h4 : fibreMul volume 2 (.const ℝ (β - b)) (R g) = fibreMul volume 2 (.const ℝ β) (R g) -
      fibreMul volume 2 (.const ℝ b) (R g) :=
    DFunLike.congr_fun (map_sub (fibreMul volume 2) (.const ℝ β) (.const ℝ b)) (R g)
  refine ⟨g, h2, ?_⟩
  rw [h1, h1, h2, h3, h4]
  exact add_add_sub_cancel _ _ _

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem dense_of_comp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R R₁ : PathOperator H} {b : H →L[ℝ] H}
    (h : IsOtherGreen b R R₁) (hd : Dense {f | ∃ V, IsTestField univ V ∧ R f = ι V}) :
    Dense {f | ∃ V, IsTestField univ V ∧ R₁ f = ι V} := by
  obtain ⟨G, hG, rfl⟩ := h.exists_equiv
  refine (G.surjective.denseRange.dense_image G.continuous hd).mono ?_
  rintro - ⟨f, ⟨V, hV, hf⟩, rfl⟩
  exact ⟨V, hV, by simpa using hf⟩

/-- **The linearised equations along a pair** over another Green operator. -/
theorem IsPairOperator.of_isOtherGreen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R R₁ : PathOperator H}
    {β b : H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]} (h : IsPairOperator he u ι R (.const ℝ β) A φ)
    (hR : IsOtherGreen b R R₁) : IsPairOperator he u ι R₁ (.const ℝ (β - b)) A φ where
  dense := dense_of_comp_eq hR h.dense
  apply_eq {f V} hV hf := by
    obtain ⟨g, h1, h2⟩ := greenOperator_of_isOtherGreen hR β f
    exact h2.trans (h.apply_eq hV (h1.symm.trans hf))
  dense_adjoint := dense_of_comp_eq hR.adjoint h.dense_adjoint
  adjoint_apply_eq {f V} hV hf := by
    obtain ⟨g, h1, h2⟩ := greenOperator_of_isOtherGreen hR.adjoint (adjoint β) f
    have h3 := h.adjoint_apply_eq hV (h1.symm.trans hf)
    rw [adjointTerm_const] at h3 ⊢
    rw [map_sub]
    exact h2.trans h3

/-- **Static ends** over another Green operator. -/
theorem WideCurve.IsStaticEnd.of_isOtherGreen [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
    {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {ρ : ℝ} {A φ : Y → ℍ[ℝ]} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R R₁ : PathOperator H} {b : H →L[ℝ] H}
    {s : MovedEnd (IntervalFunctions g Z.α Z.β) H} {X : WideCurve Y g}
    (h : X.IsStaticEnd he u Z f η ρ A φ ι R s.toCoupledEnd) (hR : IsOtherGreen (-b) R R₁) :
    X.IsStaticEnd he u Z f η ρ A φ ι R₁ (s.shift b).toCoupledEnd where
  isStatic := h.isStatic
  stripTerm_eq := h.stripTerm_eq
  isPairOperator := by
    have h1 := h.isPairOperator.of_isOtherGreen hR
    rwa [sub_neg_eq_add] at h1
  isNearCoupling := h.isNearCoupling

end SeibergWitten.VortexSurface
