/-
Vertical arcs over curves in diagram position, and the velocities of curves in coordinates.
-/
import Canon.Skein.TangleDiagram
import Canon.Skein.VerticalBand
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# Vertical arcs in diagram position

A system of vertical bands over arcs of a surface stands in diagram position as soon as it is a
boundary tangle and the arcs are immersed curves in general position.  The file also contains
the criterion used to check that two curves of a surface cross transversally: their velocities
are linearly independent when the determinant of their derivatives in two coordinate functions
does not vanish.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The derivative of a differentiable real function `π` on a manifold along the velocity of a
curve `γ` within `D` at `t` is the derivative of `π ∘ γ` within `D` at `t`. -/
theorem mfderiv_apply_mfderivWithin_one {γ : ℝ → S} {π : S → ℝ} {D : Set ℝ} {t c : ℝ}
    (hπ : MDifferentiableAt I 𝓘(ℝ, ℝ) π (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ D t) (hu : UniqueDiffWithinAt ℝ D t)
    (h : HasDerivWithinAt (π ∘ γ) c D t) :
    mfderiv I 𝓘(ℝ, ℝ) π (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ D t (1 : ℝ)) = c := by
  have h1 := mfderiv_comp_mfderivWithin (x := t) hπ hγ hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderivWithin ℝ (π ∘ γ) D t (1 : ℝ) = c := by
    rw [h.hasFDerivWithinAt.fderivWithin hu]
    simp
  rw [h1] at h2
  exact h2

/-- **Transversality in coordinates.**  Let two curves `γ` and `γ'` of a manifold pass through
the same point, `γ t = γ' t'`, and let `π₀` and `π₁` be two real functions on the manifold,
differentiable at this point.  If the derivatives of the four functions `πₖ ∘ γ` and `πₖ ∘ γ'`
at `t` and `t'` have a nonzero determinant, the velocities of the two curves at the point are
linearly independent. -/
theorem linearIndependent_velocities {γ γ' : ℝ → S} {π₀ π₁ : S → ℝ} {D D' : Set ℝ}
    {t t' c₀ c₁ c₀' c₁' : ℝ} (heq : γ t = γ' t')
    (hπ₀ : MDifferentiableAt I 𝓘(ℝ, ℝ) π₀ (γ t)) (hπ₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) π₁ (γ t))
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ D t)
    (hγ' : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ' D' t')
    (hu : UniqueDiffWithinAt ℝ D t) (hu' : UniqueDiffWithinAt ℝ D' t')
    (h₀ : HasDerivWithinAt (π₀ ∘ γ) c₀ D t) (h₁ : HasDerivWithinAt (π₁ ∘ γ) c₁ D t)
    (h₀' : HasDerivWithinAt (π₀ ∘ γ') c₀' D' t') (h₁' : HasDerivWithinAt (π₁ ∘ γ') c₁' D' t')
    (hdet : c₀ * c₁' - c₁ * c₀' ≠ 0) :
    LinearIndependent ℝ (![mfderivWithin 𝓘(ℝ, ℝ) I γ D t (1 : ℝ),
      mfderivWithin 𝓘(ℝ, ℝ) I γ' D' t' (1 : ℝ)] : Fin 2 → E) := by
  let ℓ₀ : S → E →L[ℝ] ℝ := fun z => mfderiv I 𝓘(ℝ, ℝ) π₀ z
  let ℓ₁ : S → E →L[ℝ] ℝ := fun z => mfderiv I 𝓘(ℝ, ℝ) π₁ z
  set v : E := mfderivWithin 𝓘(ℝ, ℝ) I γ D t (1 : ℝ) with hv
  set v' : E := mfderivWithin 𝓘(ℝ, ℝ) I γ' D' t' (1 : ℝ) with hv'
  have e₀ : ℓ₀ (γ t) v = c₀ := mfderiv_apply_mfderivWithin_one hπ₀ hγ hu h₀
  have e₁ : ℓ₁ (γ t) v = c₁ := mfderiv_apply_mfderivWithin_one hπ₁ hγ hu h₁
  have e₀' : ℓ₀ (γ t) v' = c₀' := by
    rw [heq]
    exact mfderiv_apply_mfderivWithin_one (heq ▸ hπ₀) hγ' hu' h₀'
  have e₁' : ℓ₁ (γ t) v' = c₁' := by
    rw [heq]
    exact mfderiv_apply_mfderivWithin_one (heq ▸ hπ₁) hγ' hu' h₁'
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have k₀ : x * c₀ + y * c₀' = 0 := by
    have := congrArg (ℓ₀ (γ t)) hxy
    simpa [e₀, e₀'] using this
  have k₁ : x * c₁ + y * c₁' = 0 := by
    have := congrArg (ℓ₁ (γ t)) hxy
    simpa [e₁, e₁'] using this
  have hx : x * (c₀ * c₁' - c₁ * c₀') = 0 := by linear_combination c₁' * k₀ - c₀' * k₁
  have hy : y * (c₀ * c₁' - c₁ * c₀') = 0 := by linear_combination c₀ * k₁ - c₁ * k₀
  exact ⟨(mul_eq_zero.1 hx).resolve_right hdet, (mul_eq_zero.1 hy).resolve_right hdet⟩

end Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {m : ℕ}

/-- **Vertical arcs in diagram position.**  Let the vertical bands over the curves `γ j` of the
surface, with heights `η j` and half-widths `r j`, parametrise a boundary tangle without closed
components.  If the curves have nonzero velocity on `[0, 1]`, only finitely many points of the
surface lie on two of them or twice on one of them, and at each such point exactly two branches
meet, away from the boundary and with linearly independent velocities, then the bands stand in
diagram position. -/
theorem isDiagramPosition_verticalArcs {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ} {r : Fin m → ℝ}
    (c : Fin 0 → ℝ × ℝ → S × ℝ)
    (hparam : IsTangleParam I X c fun j => verticalBand (γ j) (η j) (r j))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hfin : {z : S | ∃ j j', ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      (j, t) ≠ (j', t') ∧ γ j t = z ∧ γ j' t' = z}.Finite)
    (hgen : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (j, t) ≠ (j', t') →
      γ j t = γ j' t' → γ j t ∉ I.boundary S ∧
        LinearIndependent ℝ (![mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t (1 : ℝ),
          mfderivWithin 𝓘(ℝ, ℝ) I (γ j') (Icc 0 1) t' (1 : ℝ)] : Fin 2 → E) ∧
        ∀ j'', ∀ t'' ∈ Icc (0 : ℝ) 1, γ j'' t'' = γ j t →
          (j'', t'') = (j, t) ∨ (j'', t'') = (j', t')) :
    IsDiagramPosition I X c fun j => verticalBand (γ j) (η j) (r j) := by
  refine ⟨hparam, fun i => i.elim0, fun j p _ => rfl, ?_, ?_, ?_⟩
  · rintro (i | j) t ht
    · exact i.elim0
    · intro h0
      exact hγ' j t ht (ContinuousLinearMap.ext_ring h0)
  · refine hfin.subset ?_
    rintro z ⟨κ, κ', t, ht, t', ht', hne, hz, hz'⟩
    rcases κ with i | j
    · exact i.elim0
    rcases κ' with i' | j'
    · exact i'.elim0
    exact ⟨j, j', t, ht, t', ht', fun e => hne
      (congrArg (fun q : Fin m × ℝ => ((Sum.inr q.1 : Fin 0 ⊕ Fin m), q.2)) e), hz, hz'⟩
  · rintro (i | j) (i' | j') t ht t' ht' hne heq
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · obtain ⟨h1, h2, h3⟩ := hgen j j' t ht t' ht' (fun e => hne
        (congrArg (fun q : Fin m × ℝ => ((Sum.inr q.1 : Fin 0 ⊕ Fin m), q.2)) e)) heq
      refine ⟨h1, h2, ?_⟩
      rintro (i'' | j'') t'' ht'' h''
      · exact i''.elim0
      · rcases h3 j'' t'' ht'' h'' with e | e
        · exact Or.inl (congrArg (fun q : Fin m × ℝ => ((Sum.inr q.1 : Fin 0 ⊕ Fin m), q.2)) e)
        · exact Or.inr (congrArg (fun q : Fin m × ℝ => ((Sum.inr q.1 : Fin 0 ⊕ Fin m), q.2)) e)

end Skein
