/-
Small perturbations that vanish at the reducible pairs create no irreducible zeros.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.SmallPerturbation

/-!
# Small perturbations at a reducible zero

Let the flat connections be the only zeros of the gradient, let them differ by exact forms, and let
them have no harmonic spinors.  Then small tame perturbations that vanish at the reducible pairs
have no other zeros.

## Main result

* `MonopoleFloer.exists_forall_spinor_eq_zero`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The perturbation by the zero form. -/
theorem exactPerturbation_zero : exactPerturbation he (0 : Y → Fin 3 → ℝ) = 0 := by
  refine funext fun x => Prod.ext (funext fun y => funext fun k => ?_) rfl
  simp [exactPerturbation, exactForm, frameCurl, frameDeriv_fun_const]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The one-form of the gradient at a pair without spinor is the curvature. -/
theorem gradient_reducible_fst (a : Y → Fin 3 → ℝ) :
    (gradient he u 0 (a, 0)).1 = starCurvature he u a := by
  funext y k
  simp [gradient, SeibergWitten.quadratic, SeibergWitten.spinorInner, spinorSMul]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- At flat connections the linearised equations have no kernel if these differ by exact forms and
one of them has no harmonic spinors. -/
theorem isInjectiveAt_reducible {a b : Y → Fin 3 → ℝ}
    (hab : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → starCurvature he u b = 0 →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => a y k - 2 * frameDeriv e k f y)
    (hD : ∀ φ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → reducibleDirac he u 0 a φ = 0 → φ = 0)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hb0 : starCurvature he u b = 0) :
    IsInjectiveAt he u 0 ((b, 0) : Field Y) := by
  intro k hk h0 hdiv hi
  have hn := contMDiff_direction he u hu hu0
  have hq : IsTame he u 0 := exactPerturbation_zero (he := he) ▸ isTame_exactPerturbation
    (ξ := 0) contMDiff_const
  have h1 := (fieldDerivative_reducible hu hu0 hq hb hk.1 hk.2).symm.trans h0
  obtain ⟨f, hf, hbf⟩ := hab b hb hb0
  refine Prod.ext ?_ (funext fun y => ?_)
  · -- the connection with the one-form added is flat
    have hcurl : ∀ y i, frameCurl he (fun j z => k.1 z j) i y = 0 := fun y i => by
      have h2 : HasDerivAt (fun s : ℝ => (gradient he u 0 ((b, 0) + s • ((k.1, 0) : Field Y))).1 y)
          (fun i => frameCurl he (fun j z => k.1 z j) i y) 0 := hasDerivAt_pi.2 fun i => by
        have h3 (s : ℝ) : (gradient he u 0 ((b, 0) + s • ((k.1, 0) : Field Y))).1 y i =
            starCurvature he u b y i + s * frameCurl he (fun j z => k.1 z j) i y := by
          rw [← starCurvature_add_smul hb hk.1, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
            gradient_reducible_fst]
        simp only [h3]
        exact (hasDerivAt_mul_const _).const_add _
      exact congrFun (h2.deriv.symm.trans (congrFun (congrArg Prod.fst h1) y)) i
    obtain ⟨f', hf', hkf⟩ := hab (b + (1 : ℝ) • k.1) (by simpa using hb.add hk.1)
      (funext fun y => funext fun i => by rw [starCurvature_add_smul hb hk.1, hb0, hcurl]; simp)
    refine eq_zero_of_exact_of_coclosed hk.1 (hf'.sub hf) (fun y i => ?_) hdiv
    have h2 := congrFun (congrFun hkf y) i
    have h3 := frameDeriv_fun_add e i ((hf'.sub hf).mdifferentiableAt (x := y) (by simp))
      (hf.mdifferentiableAt (x := y) (by simp))
    simp only [sub_add_cancel] at h3
    simp only [one_smul, Pi.add_apply, hbf, h3] at h2
    linarith
  · -- a gauge transform of the spinor is harmonic for the given connection
    have hg := exp_mem_gaugeGroup hf (-1)
    have h2 := reducibleDirac_gaugeField hu hu0 hq hb hk.2 hg
    rw [gaugeField_exp hf, show reducibleDirac he u 0 b k.2 = 0 from congrArg Prod.snd h1] at h2
    have h3 := congrFun (hD _ (contMDiff_spinorSMul hn hg.1 hk.2) (by
      rw [← show (orbitPath he u (b, 0) f (-1)).1 = a from funext fun y => funext fun i => by
        simp [orbitPath, hbf], h2]
      simp [spinorSMul, Pi.zero_def])) y
    refine norm_eq_zero.1 ((SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _).symm.trans ?_)
    exact (congrArg norm h3).trans norm_zero

/-- **Small perturbations that vanish at the reducible pairs have no irreducible zeros.** -/
theorem exists_forall_spinor_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : TameFamily he u E)
    (hQ : ∀ ε b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → Q.map ε (b, 0) = 0)
    (h0 : ∀ x, IsSmoothField x → gradient he u 0 x = 0 → x.2 = 0) {a : Y → Fin 3 → ℝ}
    (hab : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → starCurvature he u b = 0 →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => a y k - 2 * frameDeriv e k f y)
    (hD : ∀ φ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → reducibleDirac he u 0 a φ = 0 → φ = 0) :
    ∃ r > 0, ∀ ε, ‖ε‖ < r → ∀ x, IsSmoothField x → gradient he u (Q.map ε) x = 0 → x.2 = 0 := by
  by_contra! H
  have hn := contMDiff_direction he u hu hu0
  have hξ := exactPerturbation_zero (he := he)
  choose ε hε x hx hg hm using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  have hε0 : Tendsto (fun n => ‖ε n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hε n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hg' : ∀ n, gradient he u (exactPerturbation he 0 + Q.map (ε n)) (x n) = 0 := fun n => by
    rw [hξ, zero_add, hg]
  -- gauge transforms that tend to a flat connection in its slice
  obtain ⟨φ, g, ⟨b, ψ⟩, hb, hy, hφ, hgg, hg0, hco, hyl⟩ := exists_subseq_gaugeField_tendsto (ξ := 0)
    ⟨hu, hu0⟩ contMDiff_const hx (Q.tendsto_fieldNorm_gradient hu hu0 contMDiff_const hε0 hx hg')
  obtain rfl : ψ = 0 := h0 _ hb (by rwa [hξ] at hg0)
  have hN := isInjectiveAt_reducible hu hu0 hab hD hb.1
    ((gradient_reducible_fst b).symm.trans (by rw [hξ] at hg0; exact congrArg Prod.fst hg0))
  obtain ⟨n, h⟩ := Q.exists_eq_of_tendsto hu hu0 (ξ := 0) contMDiff_const
    (hε0.comp hφ.tendsto_atTop) hy (fun n => gradient_gaugeField_eq_zero (by
      rw [hξ, zero_add]
      exact Q.isTame _) hu0 hn (hgg n) (hx _) (hg' _)) hb hg0 (hξ.symm ▸ hN)
    (fun ε => hQ ε b hb.1) hco (fun n => by simp [spinorSMul]) hyl
  refine hm (φ n) (funext fun y => norm_eq_zero.1 ((SeibergWitten.norm_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) ((hgg n).2 y) _).symm.trans ?_))
  exact (congrArg norm (congrFun (congrArg Prod.snd h) y)).trans norm_zero

end MonopoleFloer
