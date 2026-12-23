/-
The quantum invariants of a pair with a link where a circle has the value zero and there are no
colours.
-/
import Canon.WRT.TQFT
import Canon.Lemmas.WRT.PairDiagramExamples
import Canon.Lemmas.WRT.TracePresentation

/-!
# Vanishing on non-empty links at a degenerate parameter

Where the Kirby colour has no colours (`p = 2`, say) and `A ^ 4 = -1`, so that a circle has the
value `0`, every value of the invariant of a pair `(M, Λ)` with a non-empty link `Λ` is zero,
while the pair of the 3-sphere and the empty link has the value `η ≠ 0`.  So in that degenerate
theory the vector of a 3-manifold with boundary and a non-empty link is zero.

## Main results

* `WRT.pairDiagramValue_eq_zero_of_isEmpty_levelColours`: the formula on a diagram with a
  component is zero.
* `WRT.IsPairValue.eq_zero_of_nonempty`, `WRT.IsExtendedValue.eq_zero_of_nonempty`: the values
  on a pair with a non-empty link are zero.
* `WRT.StateSpace.mk_eq_zero_of_nonempty`: the vector of a 3-manifold with a non-empty link is
  zero.
-/

open scoped Manifold ContDiff
open Polynomial BordismB

namespace WRT

/-- Where there are no colours and a circle has the value zero, the formula of the invariant on
a diagram with a component is zero. -/
theorem pairDiagramValue_eq_zero_of_isEmpty_levelColours {p : ℕ} {A : ℂˣ}
    (hp : levelColours p = ∅) (hA : (A : ℂ) ^ 4 = -1) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) [Nonempty D.Component] :
    pairDiagramValue p A D o f c = 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty D.Component)
  have hcirc : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 0 := by
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
    linear_combination (-(((A⁻¹ : ℂˣ) : ℂ) ^ 2)) * hA +
      ((A : ℂ) ^ 2 * ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1)) * h1
  refine mul_eq_zero_of_right _ ?_
  cases hca : c a with
  | true =>
    refine LinkPoly.multiBracketAt_eq_zero_of_eq_zero A D _ a ?_
    rw [if_pos hca, twistedColor, hp, Finset.sum_empty]
  | false =>
    rw [LinkPoly.multiBracketAt_eq_prod_eval_zero_of_circle_eq_zero A hcirc]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [hca]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Where there are no colours and a circle has the value zero, every value of a pair with a
non-empty link is zero. -/
theorem IsPairValue.eq_zero_of_nonempty [T2Space M] [IsManifold I ∞ M] {p : ℕ} {A : ℂˣ}
    {oM : Manifold.Orientation I M} {Λ : Skein.FramedLink I M} {z : ℂ}
    (h : IsPairValue p A M oM Λ z) (hp : levelColours p = ∅) (hA : (A : ℂ) ^ 4 = -1)
    (hΛ : (Λ : Set M).Nonempty) : z = 0 := by
  obtain ⟨D, o, f, c, hD, rfl⟩ := h
  cases isEmpty_or_nonempty D.Component with
  | inl hE =>
    rw [hD.eq_empty_of_isEmpty, Skein.FramedLink.coe_empty] at hΛ
    exact absurd hΛ Set.not_nonempty_empty
  | inr hN => exact pairDiagramValue_eq_zero_of_isEmpty_levelColours hp hA D o f c

/-- Where there are no colours and a circle has the value zero, every value of a closed extended
3-manifold with a non-empty link is zero. -/
theorem IsExtendedValue.eq_zero_of_nonempty {p : ℕ} {A : ℂˣ} {S S' : ExtendedSurface}
    {X : ExtendedBordismB S S'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z) (hp : levelColours p = ∅) (hA : (A : ℂ) ^ 4 = -1)
    (hL : (L : Set X.toBordismB.carrier).Nonempty) : z = 0 := by
  obtain ⟨-, -, n, U, v, -, -, hcover, hval, rfl⟩ := h
  obtain ⟨x, hx⟩ := hL
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover ▸ Set.mem_univ x :
    x ∈ ⋃ i, (U i : Set X.toBordismB.carrier))
  obtain ⟨oU, Λ, -, hΛ, hv⟩ := hval i
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (hv.eq_zero_of_nonempty hp hA ⟨⟨x, hi⟩, ?_⟩),
    mul_zero]
  rw [hΛ]
  exact hx

/-- Where there are no colours and a circle has the value zero, the vector of a 3-manifold with
boundary the surface and a non-empty link is zero: all the values on its gluings vanish. -/
theorem StateSpace.mk_eq_zero_of_nonempty {p : ℕ} {A : ℂˣ} {S S' : ExtendedSurface}
    [IsEmpty S'.surface.carrier] (M : ExtendedBordismB S' S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (hp : levelColours p = ∅) (hA : (A : ℂ) ^ 4 = -1)
    (hL : (L : Set M.toBordismB.carrier).Nonempty) : StateSpace.mk p A M L = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  intro E' N K z
  refine (Finsupp.linearCombination_single ℂ 1 _).trans ((one_smul _ _).trans ?_)
  rcases z.2 ⟨⟨S', inferInstance⟩, M, L⟩ with ⟨X, LX, j₁, j₂, -, hLX, hv⟩ | ⟨-, h0⟩
  · refine hv.eq_zero_of_nonempty hp hA ?_
    rw [hLX]
    exact (hL.image j₁).inl
  · exact h0

end WRT
