/-
Smoothness in space and time of solutions of quasilinear systems on the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.JetExpression
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Bootstrap in time

* `Parabolic.hasFDerivWithinAt_slab`: a function on a slab whose time derivative exists at a point
  and whose space derivatives are continuous there is differentiable there.
* `Parabolic.QuasilinearSystem.isSolutionOn_of_hasDerivWithinAt`: a family, smooth in space with all space
  derivatives jointly continuous, whose space derivatives satisfy the differentiated equations,
  is smooth on the closed slab and is a solution.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- The linear map with time component `c` and space components `g`. -/
def slabDeriv (c : ℝ) (g : Fin d → ℝ) : ℝ × (Fin d → ℝ) →L[ℝ] ℝ :=
  c • ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ) +
    ∑ p, g p • ((ContinuousLinearMap.proj p : (Fin d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)))

/-- The value of the linear map of a pair of components. -/
theorem slabDeriv_apply (c : ℝ) (g : Fin d → ℝ) (v : ℝ × (Fin d → ℝ)) :
    slabDeriv c g v = c * v.1 + ∑ p, g p * v.2 p := by
  simp [slabDeriv]

/-- A function on a slab with a time derivative at a point and space derivatives continuous there
is differentiable there. -/
theorem hasFDerivWithinAt_slab {f : ℝ → (Fin d → ℝ) → ℝ} {a b t c : ℝ} (x : Fin d → ℝ)
    (htime : HasDerivWithinAt (fun s => f s x) c (Icc a b) t)
    (hdiff : ∀ s ∈ Icc a b, Differentiable ℝ (f s))
    (hcont : ∀ p, ContinuousWithinAt (fun q : ℝ × (Fin d → ℝ) => pd p (f q.1) q.2)
      (Icc a b ×ˢ univ) (t, x)) :
    HasFDerivWithinAt (fun q : ℝ × (Fin d → ℝ) => f q.1 q.2)
      (slabDeriv c fun p => pd p (f t) x) (Icc a b ×ˢ univ) (t, x) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set ε' := ε / ((d : ℝ) + 2) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hasDerivWithinAt_iff_isLittleO.1 htime).bound hε'0))
  have h2 : ∀ᶠ q in 𝓝[Icc a b ×ˢ univ] (t, x), ∀ p, dist (pd p (f q.1) q.2) (pd p (f t) x) < ε' :=
    eventually_all.2 fun p => Metric.tendsto_nhds.1 (hcont p) ε' hε'0
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨s, y⟩ hq ⟨hs, -⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have hs1 : |f s x - f t x - (s - t) * c| ≤ ε' * |s - t| := by
    simpa [Real.norm_eq_abs] using h₁ (hq.1.trans_le (min_le_left _ _)) hs
  -- along the segment from `x` to `y` the differential stays close to the one at `(t, x)`
  have hbound : ∀ z ∈ segment ℝ x y, ∀ v, |fderiv ℝ (f s) z v - ∑ p, pd p (f t) x * v p| ≤
      (d : ℝ) * ε' * ‖v‖ := by
    intro z hz v
    have hzx : dist z x < δ₂ := by
      obtain ⟨u₁, u₂, hu₁, hu₂, hu, rfl⟩ := hz
      have : u₁ • x + u₂ • y - x = u₂ • (y - x) := by
        rw [show u₁ = 1 - u₂ by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu₂, ← dist_eq_norm]
      calc u₂ * dist y x ≤ 1 * dist y x :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < δ₂ := by rw [one_mul]; exact hq.2.trans_le (min_le_right _ _)
    have hmem : dist ((s, z) : ℝ × (Fin d → ℝ)) (t, x) < δ₂ := by
      rw [Prod.dist_eq]; exact max_lt (hq.1.trans_le (min_le_right _ _)) hzx
    have hc := h₂ hmem ⟨hs, mem_univ z⟩
    have e : fderiv ℝ (f s) z v = ∑ p, v p * pd p (f s) z := by
      simpa [alongField] using congrFun (alongField_eq_sum (fun _ => v) (f s)) z
    rw [e, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ε' * ‖v‖) fun p _ => ?_).trans
      (le_of_eq (by simp; ring))
    rw [mul_comm (pd p (f t) x), ← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul (hc p).le (norm_le_pi_norm v p) (abs_nonneg _) hε'0.le
  set ψ : (Fin d → ℝ) →L[ℝ] ℝ := ∑ p, pd p (f t) x • ContinuousLinearMap.proj p with hψ
  have hψa : ∀ v, ψ v = ∑ p, pd p (f t) x * v p := fun v => by simp [hψ]
  have hmv : |f s y - f s x - ψ (y - x)| ≤ (d : ℝ) * ε' * ‖y - x‖ := by
    refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ => ((hdiff s hs) z).hasFDerivAt.hasFDerivWithinAt) (fun z hz => ?_)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs, _root_.sub_apply, hψa]
    exact hbound z hz v
  have hn1 : |s - t| ≤ ‖((s, y) : ℝ × (Fin d → ℝ)) - (t, x)‖ := le_max_left _ _
  have hn2 : ‖y - x‖ ≤ ‖((s, y) : ℝ × (Fin d → ℝ)) - (t, x)‖ := le_max_right _ _
  rw [Real.norm_eq_abs, slabDeriv_apply]
  simp only [Prod.mk_sub_mk, ← hψa]
  calc |f s y - f t x - (c * (s - t) + ψ (y - x))|
      = |(f s y - f s x - ψ (y - x)) + (f s x - f t x - (s - t) * c)| := by ring_nf
    _ ≤ (d : ℝ) * ε' * ‖y - x‖ + ε' * |s - t| := (abs_add_le _ _).trans (add_le_add hmv hs1)
    _ ≤ (d : ℝ) * ε' * ‖((s, y) : ℝ × (Fin d → ℝ)) - (t, x)‖ +
          ε' * ‖((s, y) : ℝ × (Fin d → ℝ)) - (t, x)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hn2 (by positivity))
          (mul_le_mul_of_nonneg_left hn1 hε'0.le)
    _ ≤ ε * ‖((s, y) : ℝ × (Fin d → ℝ)) - (t, x)‖ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hε', mul_div_assoc', ← add_div, div_le_iff₀ (by positivity)]
        nlinarith

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- A family, smooth in space with jointly continuous space derivatives, which satisfies all the
space derivatives of the equation, is a smooth solution. -/
theorem isSolutionOn_of_hasDerivWithinAt (hS : S.IsAdmissible) {a b : ℝ} (hab : a < b)
    {U : ℝ → Fin m → (Fin d → ℝ) → ℝ} (hper : ∀ t ∈ Icc a b, ∀ i, IsPeriodic (U t i))
    (hsm : ∀ t ∈ Icc a b, ∀ i, ContDiff ℝ ∞ (U t i))
    (hcont : ∀ i (l : List (Fin d)),
      ContinuousOn (fun q : ℝ × (Fin d → ℝ) => pdl l (U q.1 i) q.2) (Icc a b ×ˢ univ))
    (heq : ∀ i (l : List (Fin d)), ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s => pdl l (U s i) x) (pdl l (S.rhs t (U t) i) x) (Icc a b) t) :
    S.IsSolutionOn a b U := by
  have key : ∀ (n : ℕ) (i : Fin m) (l : List (Fin d)),
      ContDiffOn ℝ n (fun q : ℝ × (Fin d → ℝ) => pdl l (U q.1 i) q.2) (Icc a b ×ˢ univ) := by
    intro n
    induction n with
    | zero => exact fun i l => contDiffOn_zero.2 (hcont i l)
    | succ n ih =>
      intro i l
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)]
      refine ⟨by simp, fun q => slabDeriv (pdl l (S.rhs q.1 (U q.1) i) q.2)
        (fun p => pd p (pdl l (U q.1 i)) q.2), ?_, fun q hq => ?_⟩
      · obtain ⟨κ, _, σ, G, -, hG, e⟩ := exists_pdl_rhs_eq hS i l
        have h1 : ContDiffOn ℝ n (fun q : ℝ × (Fin d → ℝ) => pdl l (S.rhs q.1 (U q.1) i) q.2)
            (Icc a b ×ˢ univ) := by
          refine ((hG.of_le (mod_cast le_top)).comp_contDiffOn (contDiffOn_fst.prodMk
            (contDiffOn_snd.prodMk (contDiffOn_pi.2 fun c => ih (σ c).1 (σ c).2)))).congr
            fun q hq => ?_
          exact e q.1 (U q.1) (hsm q.1 hq.1) q.2
        simp only [slabDeriv]
        exact (h1.smul contDiffOn_const).add (ContDiffOn.sum fun p _ =>
          (ih i (p :: l)).smul contDiffOn_const)
      · exact hasFDerivWithinAt_slab q.2 (heq i l q.1 hq.1 q.2)
          (fun s hs => (contDiff_pdl (hsm s hs i) l).differentiable (by simp))
          fun p => hcont i (p :: l) q hq
  exact ⟨fun i => contDiffOn_infty.2 fun n => key n i [], hper,
    fun t ht i x => heq i [] t ht x⟩

end QuasilinearSystem

end Parabolic
