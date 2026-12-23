/-
A propagator changed by the differential of a one-form away from the faces.
-/
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive
import Canon.Lemmas.Manifold.Propagator.DirectionFormExists
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.TorusIntegral

/-!
# Propagators up to differentials

The exchange of two points pulls forms back by exchanging the components of the vectors.  A
propagator stays one when the differential of an antisymmetric one-form is subtracted which is
smooth everywhere and whose differential vanishes on the diagonal and where the first point is the
point at infinity, and the boundary values stay the same.

## Main results

* `Manifold.IsPropagator.sub_extDeriv`: the changed propagator.
* `Manifold.IsPropagator.isSmoothFormOn`: a propagator is smooth at the pairs of its domain.
* `Manifold.IsPropagator.torusIntegral_swap`: its integrals over tori of pairs of loops do not
  change when the loops are exchanged.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pull-back by the exchange of the points. -/
theorem pullback_swap_apply {k : ℕ} (θ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin
    k]→L[ℝ] ℝ)
    (p : M × M) (v : Fin k → (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) :
    pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap θ p v = θ (p.2, p.1) fun i => ((v
        i).2, (v i).1) := by
  show θ (p.2, p.1) (fun i => mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.swap : M × M → M
      × M) p (v i)) = _
  exact congrArg (θ (p.2, p.1)) (funext fun i => mfderiv_pairSwap_apply p (v i))

variable {o : Orientation (𝓡 3) M} {e : (EuclideanSpace ℝ (Fin 3)) → M} {r : ℝ}
  {τ : (p : M) → (EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- A propagator is smooth at the pairs of distinct points other than the point at infinity. -/
theorem IsPropagator.isSmoothFormOn [T2Space M] (hη : IsPropagator o e r τ η) :
    IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) (finitePairs e) η := fun p hp =>
  contDiffWithinAt_formInChartB_of_contDiffOn (isOpen_finitePairs e) hp (hη.2.1 p)

/-- A boundary value stays when a form is subtracted which is smooth and vanishes at the points
of the boundary. -/
theorem HasBoundaryValue.sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {η C : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {Q : P → M × M}
    {dom dom' : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → (EuclideanSpace ℝ (Fin 3))}
    (h : HasBoundaryValue η Q dom depth G) (hC : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ C) (hdom :
        IsOpen dom')
    (hsub : dom ⊆ dom') (hQ : ∀ q ∈ dom', ContMDiffAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) ∞ Q q)
    (h0 : ∀ i, ∀ q ∈ dom, depth i q = 0 → C (Q q) = 0) :
    HasBoundaryValue (η - C) Q dom depth G := by
  obtain ⟨F, hF, hint, hface⟩ := h
  let D : P → P [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    show P [⋀^Fin 2]→L[ℝ] ℝ from pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q C q
  have hD : ContDiffOn ℝ ∞ D dom := fun q hq =>
    (isSmoothFormOn_self_iff.1 (hC.pullback hdom hQ (mapsTo_univ _ _)) q
      (hsub hq)).contDiffWithinAt
  refine ⟨fun q => F q - D q, hF.sub hD, fun q hq hpos => ?_, fun i q hq hd a b ha hb => ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    show F q v - D q v = _
    rw [hint q hq hpos]
    rfl
  · have hz : D q ![a, b] = 0 := by
      show pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q C q ![a, b] = 0
      rw [pullback_apply, h0 i q hq hd]
      rfl
    show F q ![a, b] - D q ![a, b] = _
    rw [hz, sub_zero, hface i q hq hd a b ha hb]

/-- **A change by a differential**: subtracting the differential of an antisymmetric smooth
one-form which vanishes at the pairs on the diagonal and with the first point at infinity
gives a propagator again. -/
theorem IsPropagator.sub_extDeriv [T2Space M] (hη : IsPropagator o e r τ η)
    {G : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ} (hG : IsSmoothFormOn ((𝓡
        3).prod (𝓡 3)) univ G)
    (hanti : pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap G = -G)
    (hdiag : ∀ x, extDeriv ((𝓡 3).prod (𝓡 3)) G (x, x) = 0) (hinf : ∀ y, extDeriv ((𝓡 3).prod (𝓡
        3)) G (e 0, y) = 0) :
    IsPropagator o e r τ (η - extDeriv ((𝓡 3).prod (𝓡 3)) G) := by
  have hC : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ (extDeriv ((𝓡 3).prod (𝓡 3)) G) := hG.extDeriv
      isOpen_univ
  have hη' := hη.isSmoothFormOn
  obtain ⟨hstd, -, hd, hswap, hx, hinf2, hfast⟩ := hη
  obtain ⟨⟨hloc, -, -⟩, -, hr1, -⟩ := id hstd
  have he : ∀ w : (EuclideanSpace ℝ (Fin 3)), ‖w‖ < 1 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ e w := fun w hw =>
    (hloc ⟨w, mem_ball_zero_iff.2 hw⟩).contMDiffAt
  have hchart : ∀ (x₀ : M) (z : (EuclideanSpace ℝ (Fin 3))), z ∈ (extChartAt (𝓡 3) x₀).target →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm z := fun x₀ z hz =>
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  refine ⟨hstd, fun p₀ => ?_, fun p h1 h2 h3 => ?_, fun x y h1 h2 h3 a b a' b' => ?_,
    fun x₀ => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact contDiffOn_formInChartB_of_forall
      (s := finitePairs e) (hη'.sub (hC.mono (subset_univ _))) p₀
  · rw [hη'.extDeriv_sub (hC.mono (subset_univ _)) (show p ∈ finitePairs e from ⟨h1, h2, h3⟩),
      hd p h1 h2 h3, extDeriv_extDeriv_apply isOpen_univ hG (mem_univ p), sub_zero]
  · have hCs : extDeriv ((𝓡 3).prod (𝓡 3)) G (y, x) ![(b, a), (b', a')] =
        -extDeriv ((𝓡 3).prod (𝓡 3)) G (x, y) ![(a, b), (a', b')] := by
      have h4 := hG.extDeriv_pullback isOpen_univ (fun p _ => contMDiff_swap p)
        (mapsTo_univ _ _) (mem_univ (x, y))
      rw [hanti, show -G = (-1 : ℝ) • G by simp, extDeriv_smul] at h4
      have h5 := congrArg (fun θ : TangentSpace ((𝓡 3).prod (𝓡 3)) (x, y) [⋀^Fin 2]→L[ℝ] ℝ =>
        θ ![(a, b), (a', b')]) h4
      refine ((pullback_swap_apply (extDeriv ((𝓡 3).prod (𝓡 3)) G) (x, y) ![(a, b), (a',
          b')]).symm.trans h5.symm).trans
        (neg_one_mul _) |> Eq.trans ?_
      exact congrArg (extDeriv ((𝓡 3).prod (𝓡 3)) G (y, x)) (funext fun i => by fin_cases i <;> rfl)
    show η (y, x) _ - extDeriv ((𝓡 3).prod (𝓡 3)) G (y, x) _ = -(η (x, y) _ - extDeriv ((𝓡 3).prod
        (𝓡 3)) G (x, y) _)
    rw [hswap x y h1 h2 h3, hCs]
    ring
  · refine (hx x₀).1.sub hC (dom' := {q | q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧
      q.1 + q.2.1 • q.2.2 ∈ (extChartAt (𝓡 3) x₀).target}) ?_ (fun q hq => ⟨hq.1.1, hq.1.2.1⟩)
      (fun q hq => ?_) fun i q hq h0 => ?_
    · exact ((isOpen_extChartAt_target x₀).preimage continuous_fst).inter
        ((isOpen_extChartAt_target x₀).preimage
          (by fun_prop : Continuous fun q : (EuclideanSpace ℝ (Fin 3)) × ℝ × (EuclideanSpace ℝ (Fin
              3)) => q.1 + q.2.1 • q.2.2))
    · exact ((hchart x₀ _ hq.1).comp q contDiffAt_fst.contMDiffAt).prodMk
        ((hchart x₀ _ hq.2).comp q
          (show ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)) × ℝ × (EuclideanSpace ℝ (Fin 3))) (𝓡 3)
              ∞ (fun q => q.1 + q.2.1 • q.2.2) q from
            (by fun_prop : ContDiff ℝ ∞ fun q : (EuclideanSpace ℝ (Fin 3)) × ℝ × (EuclideanSpace ℝ
                (Fin 3)) =>
              q.1 + q.2.1 • q.2.2).contDiffAt.contMDiffAt))
    · have h0' : q.2.1 = 0 := h0
      show extDeriv ((𝓡 3).prod (𝓡 3)) G ((extChartAt (𝓡 3) x₀).symm q.1,
        (extChartAt (𝓡 3) x₀).symm (q.1 + q.2.1 • q.2.2)) = 0
      rw [h0', zero_smul, add_zero, hdiag]
  · refine (hx x₀).2.sub hC (dom' := {q | ‖q.1 • q.2.1‖ < 1 ∧
      q.2.2 ∈ (extChartAt (𝓡 3) x₀).target}) ?_
      (fun q hq => ⟨hq.2.2.1.trans_le hr1, hq.2.2.2.1⟩) (fun q hq => ?_) fun i q hq h0 => ?_
    · exact (isOpen_lt (by fun_prop : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) ×
          (EuclideanSpace ℝ (Fin 3)) => ‖q.1 • q.2.1‖)
        continuous_const).inter ((isOpen_extChartAt_target x₀).preimage
          (by fun_prop : Continuous fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin
              3)) => q.2.2))
    · exact ((he _ hq.1).comp q
        (show ContMDiffAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (𝓡 3) ∞
            (fun q => q.1 • q.2.1) q from
          (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ
              (Fin 3)) =>
            q.1 • q.2.1).contDiffAt.contMDiffAt)).prodMk
        ((hchart x₀ _ hq.2).comp q (contDiffAt_snd.comp q contDiffAt_snd).contMDiffAt)
    · have h0' : q.1 = 0 := h0
      show extDeriv ((𝓡 3).prod (𝓡 3)) G (e (q.1 • q.2.1), _) = 0
      rw [h0', zero_smul, hinf]
  · refine hinf2.sub hC (dom' := {q | ‖q.1 • q.2.2.1‖ < 1 ∧
      ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖ < 1}) ?_
      (fun q hq => ⟨hq.2.2.2.2.2.1.trans_le hr1, hq.2.2.2.2.2.2.trans_le hr1⟩)
      (fun q hq => ?_) fun i q hq h0 => ?_
    · exact (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) ×
          (EuclideanSpace ℝ (Fin 3)) => ‖q.1 • q.2.2.1‖)
        continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ ×
            (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
          ‖q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)‖) continuous_const)
    · exact ((he _ hq.1).comp q
        (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (𝓡
            3) ∞ (fun q => q.1 • q.2.2.1) q from
          (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace
              ℝ (Fin 3)) =>
            q.1 • q.2.2.1).contDiffAt.contMDiffAt)).prodMk
        ((he _ hq.2).comp q
        (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (𝓡
            3) ∞
            (fun q => q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)) q from
          (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace
              ℝ (Fin 3)) =>
            q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)).contDiffAt.contMDiffAt))
    · show extDeriv ((𝓡 3).prod (𝓡 3)) G (e (q.1 • q.2.2.1), e (q.1 • (q.2.2.1 + q.2.1 • q.2.2.2)))
          = 0
      fin_cases i
      · rw [show q.1 = 0 from h0, zero_smul, zero_smul, hdiag]
      · rw [show q.2.1 = 0 from h0, zero_smul, add_zero, hdiag]
  · refine hfast.sub hC (dom' := {q | ‖(q.1 * q.2.1) • q.2.2.1‖ < 1 ∧ ‖q.1 • q.2.2.2‖ < 1}) ?_
      (fun q hq => ⟨hq.2.2.2.2.2.1.trans_le hr1, hq.2.2.2.2.2.2.trans_le hr1⟩)
      (fun q hq => ?_) fun i q hq h0 => ?_
    · exact (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) ×
          (EuclideanSpace ℝ (Fin 3)) =>
        ‖(q.1 * q.2.1) • q.2.2.1‖) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) ×
            (EuclideanSpace ℝ (Fin 3)) => ‖q.1 • q.2.2.2‖)
          continuous_const)
    · exact ((he _ hq.1).comp q
        (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (𝓡
            3) ∞ (fun q => (q.1 * q.2.1) • q.2.2.1) q from
          (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace
              ℝ (Fin 3)) =>
            (q.1 * q.2.1) • q.2.2.1).contDiffAt.contMDiffAt)).prodMk
        ((he _ hq.2).comp q
        (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) (𝓡
            3) ∞ (fun q => q.1 • q.2.2.2) q from
          (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace
              ℝ (Fin 3)) =>
            q.1 • q.2.2.2).contDiffAt.contMDiffAt))
    · show extDeriv ((𝓡 3).prod (𝓡 3)) G (e ((q.1 * q.2.1) • q.2.2.1), _) = 0
      fin_cases i
      · rw [show q.1 = 0 from h0, zero_mul, zero_smul, hinf]
      · rw [show q.2.1 = 0 from h0, mul_zero, zero_smul, hinf]

/-- The integrals of a propagator over the torus of two disjoint loops do not change when the
loops are exchanged. -/
theorem IsPropagator.torusIntegral_swap [T2Space M] (hη : IsPropagator o e r τ η) {α β : ℝ → M}
    (hα : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ α) (hβ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ β)
    (h : ∀ u v, (α u, β v) ∈ finitePairs e) :
    torusIntegral ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (β q.1, α q.2)) η =
      torusIntegral ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (α q.1, β q.2)) η := by
  have hd : ∀ {f g : ℝ → M}, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ f → ContMDiff 𝓘(ℝ) (𝓡 3) ∞ g →
      ∀ u v : ℝ, pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (f q.1, g q.2)) η (u, v)
        ![(1, 0), (0, 1)] =
      η (f u, g v) ![(mfderiv 𝓘(ℝ) (𝓡 3) f u (1 : ℝ), mfderiv 𝓘(ℝ) (𝓡 3) g v (0 : ℝ)),
        (mfderiv 𝓘(ℝ) (𝓡 3) f u (0 : ℝ), mfderiv 𝓘(ℝ) (𝓡 3) g v (1 : ℝ))] := by
    intro f g hf hg u v
    have hD := (((hf u).mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, v)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((u, v) : ℝ × ℝ))).hasMFDerivAt).prodMk
      (((hg v).mdifferentiableAt (by simp)).hasMFDerivAt.comp (u, v)
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((u, v) : ℝ × ℝ))).hasMFDerivAt)
    rw [pullback_apply]
    erw [hD.mfderiv]
    exact congrArg (η (f u, g v)) (funext fun i => by fin_cases i <;> rfl)
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) ∞ fun q : ℝ × ℝ => (α q.1, β q.2) :=
    (hα.comp contDiff_fst.contMDiff).prodMk (hβ.comp contDiff_snd.contMDiff)
  let a : ℝ → ℝ → ℝ := fun u v =>
    pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (α q.1, β q.2)) η (u, v) ![(1, 0),
        (0, 1)]
  have hpt : ∀ u v : ℝ, pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (β q.1, α q.2)) η
      (u, v)
      ![(1, 0), (0, 1)] = a v u := by
    intro u v
    show _ = pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (α q.1, β q.2)) η (v, u)
        ![(1, 0), (0, 1)]
    rw [hd hβ hα, hd hα hβ]
    obtain ⟨A, hA⟩ : ∃ A : (EuclideanSpace ℝ (Fin 3)), A = mfderiv 𝓘(ℝ) (𝓡 3) α v (1 : ℝ) := ⟨_,
        rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : (EuclideanSpace ℝ (Fin 3)), B = mfderiv 𝓘(ℝ) (𝓡 3) β u (1 : ℝ) := ⟨_,
        rfl⟩
    have eA : (mfderiv 𝓘(ℝ) (𝓡 3) α v (0 : ℝ) : (EuclideanSpace ℝ (Fin 3))) = 0 := map_zero _
    have eB : (mfderiv 𝓘(ℝ) (𝓡 3) β u (0 : ℝ) : (EuclideanSpace ℝ (Fin 3))) = 0 := map_zero _
    have h1 := hη.2.2.2.1 (α v) (β u) (h v u).1 (h v u).2.1 (h v u).2.2 0 B A 0
    let w : Fin 2 → (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) := ![(A, (0 :
        (EuclideanSpace ℝ (Fin 3)))), ((0 : (EuclideanSpace ℝ (Fin 3))), B)]
    let g := (show ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) [⋀^Fin 2]→L[ℝ] ℝ from
        η (α v, β u))
    have h2 : g ![((0 : (EuclideanSpace ℝ (Fin 3))), B), (A, (0 : (EuclideanSpace ℝ (Fin 3))))] =
        -g w :=
      (congrArg g (funext fun i => by fin_cases i <;> rfl :
        (![((0 : (EuclideanSpace ℝ (Fin 3))), B), (A, (0 : (EuclideanSpace ℝ (Fin 3))))] : Fin 2 →
            (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) = w ∘ Equiv.swap 0 1)).trans
        (AlternatingMap.map_swap g.toAlternatingMap w (by decide : (0 : Fin 2) ≠ 1))
    refine Eq.trans (congrArg (η (β u, α v)) (funext fun i => ?_)) (h1.trans
      ((neg_eq_iff_eq_neg.2 h2).trans (congrArg (η (α v, β u)) (funext fun i => ?_))))
    · fin_cases i
      · exact Prod.ext hB.symm eA
      · exact Prod.ext eB hA.symm
    · fin_cases i
      · exact Prod.ext hA eB.symm
      · exact Prod.ext eA.symm hB
  have hc : Continuous fun q : ℝ × ℝ => a q.1 q.2 :=
    ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).continuous.comp
      (hη.isSmoothFormOn.contDiff_pullback hf fun q => h q.1 q.2).continuous :)
  show (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, _) = _
  refine (intervalIntegral.integral_congr fun u _ =>
    intervalIntegral.integral_congr fun v _ => hpt u v).trans ?_
  exact (MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := a) (hc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))).symm

end Manifold

end
