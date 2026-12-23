/-
The Chern form is the curvature of the Chern connection.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.StatementNotions.ChernForm.Connection

/-!
# Chern forms are the curvatures of Chern connections

The Chern connection of a Hermitian metric on a holomorphic line bundle is the unitary connection
for which the covariant derivatives of the holomorphic sections are of type `(1, 0)`.  The Chern
form of the metric is `i/2π` times the curvature of this connection.

## Main results

* `StatementNotions.hasChernForm_iff_exists_connection`: the Chern forms of a line bundle are the
  curvatures, times `i/2π`, of the Chern connections of its Hermitian metrics.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}
  {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {N : X.left.Modules}

/-- The square of the complex structure is `-1`. -/
theorem IsComplexStructure.apply_apply (hJ : IsComplexStructure I j J) (x : M)
    (v : TangentSpace I x) : J x (J x v) = -v :=
  eq_neg_of_add_eq_zero_left (hJ.2.2 x _ fun f hx => by
    rw [map_add, (hJ.2.1 f).2 x hx, (hJ.2.1 f).2 x hx, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      neg_add_cancel])

/-- **Chern forms are the curvatures of Chern connections.**  The Chern forms of `N` over `M` are
the forms that are `i/2π` times the curvature of the Chern connection of a Hermitian metric `h` on
`N`.  This connection is given in the unit frames `s / |s|` of the generators `s` of `N`, where
`|s|² = h s`, and those of `s` and `f s` differ by `f / |f|`.  The covariant derivative of
`s = |s| (s / |s|)`, which is `(1/2) d log |s|² + i θ` times `s`, is of type `(1, 0)`: it is
complex-linear for the complex structure `J`. -/
theorem hasChernForm_iff_exists_connection [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {w : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    HasChernForm I j N w ↔ N.IsInvertible ∧ ∃ J, IsComplexStructure I j J ∧
      ∃ h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ, IsHermitianMetric I j N h ∧
        ∃ (B : Manifold.HermitianLineConnection I M)
          (σ : ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → B.Index), B.HasCurvature w ∧
          ∀ {W : X.left.Opens} (s : Γ(N, W)) (hs : IsGenerator N s), ∀ x ∈ pointsOver j W,
            x ∈ B.domain (σ s hs) ∧
            (∀ (f : Γ(X.left, W)) (hf : IsGenerator N (f • s)),
              inner ℂ (B.frame (σ s hs) x) (B.frame (σ (f • s) hf) x) =
                evalOrZero f (j x) / (‖evalOrZero f (j x)‖ : ℂ)) ∧
            ∀ v : TangentSpace I x,
              (mvfderiv I (fun y => Real.log (h s y)) x (J x v) / 2 : ℝ) +
                  Complex.I * (B.form (σ s hs) x ![J x v] : ℝ) =
                Complex.I * ((mvfderiv I (fun y => Real.log (h s y)) x v / 2 : ℝ) +
                  Complex.I * (B.form (σ s hs) x ![v] : ℝ)) := by
  constructor
  · rintro ⟨hN, J, hJ, h, hh, hw⟩
    refine ⟨hN, J, hJ, h, hh, chernConnection hJ hN hh,
      fun s hs => (⟨⟨_, s⟩, hs⟩ : LocalGenerator N), hasCurvature_chernConnection hJ hN hh hw,
      fun s hs x hx => ⟨hx, fun f hf => inner_unitFrame_smul hN hh hs f hx, fun v => ?_⟩⟩
    have e (u : TangentSpace I x) : (chernConnection hJ hN hh).form ⟨⟨_, s⟩, hs⟩ x ![u] =
        -(1 / 2) * mvfderiv I (fun y => Real.log (h s y)) x (J x u) := rfl
    rw [e, e, hJ.apply_apply, map_neg]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  · rintro ⟨hN, J, hJ, h, hh, B, σ, hB, hσ⟩
    refine ⟨hN, J, hJ, h, hh, fun {W} s hs x hx => ?_⟩
    have e : ∀ y ∈ pointsOver j W, B.form (σ s hs) y = chernConnectionForm J h s y := by
      refine fun y hy => ContinuousAlternatingMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
      have h₁ : mvfderiv I (fun y => Real.log (h s y)) y (J y u) / 2 = -B.form (σ s hs) y ![u] := by
        simpa using congrArg Complex.re ((hσ s hs y hy).2.2 u)
      have h₂ : chernConnectionForm J h s y ![u] =
        -(1 / 2) * mvfderiv I (fun y => Real.log (h s y)) y (J y u) := rfl
      linear_combination h₁ - h₂
    have hd := hB _ x (hσ s hs x hx).1
    rw [Manifold.extDeriv_congr_of_eqOn (hJ.isOpen_pointsOver W) e hx] at hd
    have h₁ (η ζ : E [⋀^Fin 2]→L[ℝ] ℝ) (h : (-(1 / 2) : ℝ) • η = -((2 * Real.pi) • ζ)) :
        ζ = (4 * Real.pi)⁻¹ • η := by
      refine ContinuousAlternatingMap.ext fun u => ?_
      have h₂ : -(1 / 2) * η u = -(2 * Real.pi * ζ u) := DFunLike.congr_fun h u
      show ζ u = (4 * Real.pi)⁻¹ * η u
      field_simp
      linear_combination 2 * h₂
    exact h₁ _ _ ((congrFun (Manifold.extDeriv_smul _ _) x).symm.trans hd)

end StatementNotions
