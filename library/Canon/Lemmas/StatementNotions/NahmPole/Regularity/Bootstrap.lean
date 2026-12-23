/-
The bootstrap of expansions for a non-linear system at the boundary.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Residue
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ExpansionProduct

/-!
# A non-linear bootstrap

Let `U` be conormal, `y ∂_y (P U) + A (P U) = g` with `A` constant and annihilated by a polynomial
with simple real roots, and let each expansion of `U` to order `M` give ones of `g` and of
`U - P U` to order `M + δ` for a fixed positive `δ`.  Then `U` has expansions to every order.

## Main results

* `KapustinWitten.hasFullExpansion_of_step`: the bootstrap.
-/

open Set Filter Topology Polynomial
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {W : Set Coord}

/-- One step: where the right side of `y ∂_y U + A U = g` has an expansion to order `b`, so has
`U`, to every order below `b`. -/
theorem hasVectorExpansionTo_of_equation (hW : IsOpen W) {S : Finset ℝ} (hS : S.Nonempty)
    {A : H →L[ℝ] H} (hA : aeval A (Lagrange.nodal S id) = 0) {σ b η : ℝ} (hη : 0 < η)
    {U g : Coord → H} (hU : IsConormalNear W σ U) (hUs : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ U z)
    (heq : EqOn (fun z => conormalDeriv [3] U z + A (U z)) g (W ∩ upperPart))
    (hg : HasVectorExpansionTo W b g) : HasVectorExpansionTo W (b - η) U := by
  intro L
  set p : ℝ → H →L[ℝ] ℂ := fun r => Complex.ofRealCLM.comp (L.comp (eigenProjection S r A))
  have hcomp : ∀ r ∈ S, HasExpansionTo W (b - η) fun z => p r (U z) := fun r hr => by
    have he : EqOn (fun z => conormalDeriv [3] (fun w => p r (U w)) z + (r : ℂ) * p r (U z))
        (fun z => p r (g z)) (W ∩ upperPart) := fun z hz => by
      have h := congrArg (p r) (heq hz)
      have hd := ((p r).hasFDerivAt.comp z
        ((hUs z hz).differentiableAt (by simp)).hasFDerivAt).fderiv
      simp only [Function.comp_def] at hd
      simp only [map_add] at h
      simp only [← h]
      congr 1
      · simp [conormalDeriv, hd]
      · simp [p, eigenProjection_apply_self hA hr]
    have hgr : HasExpansionTo W b fun z => p r (g z) := hg (L.comp (eigenProjection S r A))
    by_cases hb : b - η / 2 + r = 0
    · exact (hasExpansionTo_of_equation hW (hU.clm (p r)) he (hgr.mono (sub_le_self b hη.le))
        (by intro h; linarith)).mono le_rfl
    · exact (hasExpansionTo_of_equation hW (hU.clm (p r)) he
        (hgr.mono (sub_le_self b (half_pos hη).le)) hb).mono (by linarith)
  refine (HasExpansionTo.sum S hcomp).congr fun z _ => ?_
  simp only [p, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← Complex.ofReal_sum,
    ← map_sum, sum_eigenProjection hS]

/-- **The non-linear bootstrap.**  A part of `U` may be given algebraically. -/
theorem hasFullExpansion_of_step (hW : IsOpen W) {S : Finset ℝ} (hS : S.Nonempty)
    {A : H →L[ℝ] H} (hA : aeval A (Lagrange.nodal S id) = 0) {σ δ : ℝ} (hδ : 0 < δ)
    {P : H →L[ℝ] H} {U g : Coord → H} (hU : IsConormalNear W σ U)
    (hUs : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ U z)
    (heq : EqOn (fun z => conormalDeriv [3] (fun w => P (U w)) z + A (P (U z))) g
      (W ∩ upperPart))
    (hstep : ∀ M, σ ≤ M → HasVectorExpansionTo W M U →
      HasVectorExpansionTo W (M + δ) g ∧ HasVectorExpansionTo W (M + δ) fun z => U z - P (U z)) :
    HasFullExpansion W U := by
  have h : ∀ k : ℕ, HasVectorExpansionTo W (σ + k * (δ / 2)) U := fun k => by
    induction k with
    | zero => exact HasVectorExpansionTo.of_isConormalNear (by simpa using hU)
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * (δ / 2) := by positivity
      obtain ⟨hg, hr⟩ := hstep _ (by linarith) ih
      have h1 := hasVectorExpansionTo_of_equation hW hS hA (half_pos hδ) (hU.clm P)
        (fun z hz => P.contDiff.contDiffAt.comp z (hUs z hz)) heq hg
      refine (((h1.mono (M' := σ + ((k + 1 : ℕ) : ℝ) * (δ / 2)) ?_).add (hr.mono ?_)).congr
        fun z _ => add_sub_cancel _ _)
      all_goals
        push_cast
        linarith
  refine hasFullExpansion_iff.2 fun M => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - σ) / (δ / 2))
  exact (h k).mono (by rw [div_lt_iff₀ (half_pos hδ)] at hk; linarith)

end KapustinWitten
