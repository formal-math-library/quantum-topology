import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame
import Canon.Lemmas.StatementNotions.ChernForm.Pluriharmonic
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# Hermitian metrics on line bundles over complex points

A Hermitian metric on a line bundle over a manifold of complex points is given by the lengths of
generators on a covering.  Its Chern form can be computed with any of the generators.

## Main results

* `StatementNotions.exists_metric`: a metric from the lengths of generators.
* `StatementNotions.extDeriv_log_metric`: the curvature does not depend on the generator.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

open SchemePoints

variable {X : Over (Spec (CommRingCat.of ℂ))} {N : X.left.Modules} {M : Type*}
  {j : M → analyticPoints X}

section Value

variable {U V : X.left.Opens} {p : analyticPoints X}

/-- The value of a product. -/
theorem evalOrZero_mul (f g : Γ(X.left, U)) (h : p ∈ pointsIn U) :
    evalOrZero (f * g) p = evalOrZero f p * evalOrZero g p := by
  rw [evalOrZero_of_mem _ h, evalOrZero_of_mem _ h, evalOrZero_of_mem _ h, map_mul]

/-- The value of a restriction. -/
theorem evalOrZero_res (i : V ≤ U) (f : Γ(X.left, U)) (h : p ∈ pointsIn V) :
    evalOrZero (X.left.presheaf.map (homOfLE i).op f) p = evalOrZero f p := by
  rw [evalOrZero_of_mem _ h, evalOrZero_of_mem _ (pointsIn_mono i h), evalHom_res]

end Value

/-- **A metric from local generators.**  Positive functions `a i` on the sets where generators `s i`
are defined, with `a i = |g|² a k` where `s i = g s k`, are the squares of the lengths of the `s i`.
-/
theorem exists_metric {ι : Type*} {U : ι → X.left.Opens} (s : ∀ i, Γ(N, U i))
    (hs : ∀ i, IsGenerator N (s i)) (hU : ∀ x, ∃ i, j x ∈ pointsIn (U i)) (a : ι → M → ℝ)
    (ha : ∀ i k (V : X.left.Opens) (hi : V ≤ U i) (hk : V ≤ U k) (g : Γ(X.left, V)),
      g • N.res hk (s k) = N.res hi (s i) → ∀ x, j x ∈ pointsIn V →
        a i x = ‖evalOrZero g (j x)‖ ^ 2 * a k x) :
    ∃ h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ,
      ∀ {W V : X.left.Opens} (hW : V ≤ W) (i : ι) (hi : V ≤ U i) (t : Γ(N, W)) (f : Γ(X.left, V)),
        f • N.res hi (s i) = N.res hW t → ∀ x, j x ∈ pointsIn V →
          h t x = ‖evalOrZero f (j x)‖ ^ 2 * a i x := by
  choose i₀ hi₀ using hU
  choose c hc using fun (W : X.left.Opens) (t : Γ(N, W)) (i : ι) =>
    (hs i (W ⊓ U i) inf_le_right).2 (N.res inf_le_left t)
  refine ⟨fun {W} t x => ‖evalOrZero (c W t (i₀ x)) (j x)‖ ^ 2 * a (i₀ x) x,
    fun {W V} hW i hi t f hf x hx => ?_⟩
  have hxi := hi₀ x
  show ‖evalOrZero (c W t (i₀ x)) (j x)‖ ^ 2 * a (i₀ x) x = _
  generalize i₀ x = k at hxi
  let V' : X.left.Opens := V ⊓ U k
  have hV' : j x ∈ pointsIn V' := by
    rw [pointsIn_inf]
    exact ⟨hx, hxi⟩
  obtain ⟨g, hg⟩ := (hs k V' inf_le_right).2 (N.res (inf_le_left.trans hi) (s i))
  have h1 : X.left.presheaf.map (homOfLE (inf_le_inf_right _ hW : V' ≤ W ⊓ U k)).op (c W t k) =
      X.left.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op f * g := by
    refine (hs k V' inf_le_right).1 ?_
    have h2 := congrArg (N.res (inf_le_inf_right _ hW : V' ≤ W ⊓ U k)) (hc W t k)
    have h3 := congrArg (N.res (inf_le_left : V' ≤ V)) hf
    dsimp only at hg h2 ⊢
    rw [res_smul, res_res, res_res] at h2 h3
    rw [mul_smul, hg, h2, ← h3]
  have h4 := congrArg (fun f => evalOrZero f (j x)) h1
  dsimp only at h4
  rw [evalOrZero_res _ _ hV', evalOrZero_mul _ _ hV', evalOrZero_res _ _ hV'] at h4
  rw [h4, ha i k V' _ inf_le_right g hg x hV', norm_mul]
  ring

section Properties

variable {ι : Type*} {U : ι → X.left.Opens} {s : ∀ i, Γ(N, U i)} (hs : ∀ i, IsGenerator N (s i))
  {a : ι → M → ℝ} {h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ}
  (hh : ∀ {W V : X.left.Opens} (hW : V ≤ W) (i : ι) (hi : V ≤ U i) (t : Γ(N, W)) (f : Γ(X.left, V)),
    f • N.res hi (s i) = N.res hW t → ∀ x, j x ∈ pointsIn V →
      h t x = ‖evalOrZero f (j x)‖ ^ 2 * a i x)

include hs hh

/-- A metric given by generators is quadratic in multiples of sections. -/
theorem metric_smul_res (hU : ∀ x, ∃ i, j x ∈ pointsIn (U i)) {W W' : X.left.Opens} (hW : W' ≤ W)
    (t : Γ(N, W)) (f : Γ(X.left, W')) (x : M) (hx : j x ∈ pointsIn W') :
    h (f • N.res hW t) x = ‖evalOrZero f (j x)‖ ^ 2 * h t x := by
  obtain ⟨i, hi⟩ := hU x
  let V : X.left.Opens := W' ⊓ U i
  have hV : j x ∈ pointsIn V := by
    rw [pointsIn_inf]
    exact ⟨hx, hi⟩
  obtain ⟨g, hg⟩ := (hs i V inf_le_right).2 (N.res (inf_le_left.trans hW) t)
  dsimp only at hg
  rw [hh (inf_le_left.trans hW) i inf_le_right t g hg x hV, hh (inf_le_left : V ≤ W') i inf_le_right
    (f • N.res hW t) (X.left.presheaf.map (homOfLE inf_le_left).op f * g) (by
      rw [mul_smul, hg, res_smul, res_res]) x hV, evalOrZero_mul _ _ hV, evalOrZero_res _ _ hV,
    norm_mul]
  ring

/-- Near a point a generator is an invertible multiple of one of the given generators. -/
theorem exists_eq_norm_sq_mul {W : X.left.Opens} {t : Γ(N, W)} (ht : IsGenerator N t) {i : ι}
    {x : M} (hx : j x ∈ pointsIn W) (hi : j x ∈ pointsIn (U i)) :
    ∃ (V : X.left.Opens) (f : Γ(X.left, V)), j x ∈ pointsIn V ∧
      (∀ y, j y ∈ pointsIn V → evalOrZero f (j y) ≠ 0) ∧
        ∀ y, j y ∈ pointsIn V → h t y = ‖evalOrZero f (j y)‖ ^ 2 * a i y := by
  let V : X.left.Opens := W ⊓ U i
  obtain ⟨f, hf⟩ := (hs i V inf_le_right).2 (N.res inf_le_left t)
  obtain ⟨g, hg⟩ := (ht V inf_le_left).2 (N.res inf_le_right (s i))
  dsimp only at hf hg
  have h1 : g * f = 1 := by
    refine (hs i V inf_le_right).1 ?_
    dsimp only
    rw [mul_smul, hf, hg, one_smul]
  refine ⟨V, f, ?_, fun y hy h0 => ?_, fun y hy => hh inf_le_left i inf_le_right t f hf y hy⟩
  · rw [pointsIn_inf]
    exact ⟨hx, hi⟩
  · have h2 := congrArg (fun f => evalOrZero f (j y)) h1
    rw [evalOrZero_mul _ _ hy, h0, mul_zero, evalOrZero_of_mem _ hy, map_one] at h2
    exact one_ne_zero h2.symm

/-- A metric given by positive functions is positive on generators. -/
theorem metric_pos (hU : ∀ x, ∃ i, j x ∈ pointsIn (U i))
    (ha : ∀ i x, j x ∈ pointsIn (U i) → 0 < a i x) {W : X.left.Opens} {t : Γ(N, W)}
    (ht : IsGenerator N t) (x : M) (hx : j x ∈ pointsIn W) : 0 < h t x := by
  obtain ⟨i, hi⟩ := hU x
  obtain ⟨V, f, hxV, hf, hV⟩ := exists_eq_norm_sq_mul hs hh ht hx hi
  rw [hV x hxV]
  have := hf x hxV
  exact mul_pos (by positivity) (ha i x hi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (hj : Continuous j)
  (hreg : ∀ {W : X.left.Opens} (f : Γ(X.left, W)) (x : M), j x ∈ pointsIn W →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => evalOrZero f (j y)) x)

include hj hreg

/-- A metric given by smooth functions is smooth. -/
theorem contMDiffAt_metric (hU : ∀ x, ∃ i, j x ∈ pointsIn (U i))
    (ha : ∀ i x, j x ∈ pointsIn (U i) → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (a i) x) {W : X.left.Opens}
    {t : Γ(N, W)} (ht : IsGenerator N t) (x : M) (hx : j x ∈ pointsIn W) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (h t) x := by
  obtain ⟨i, hi⟩ := hU x
  obtain ⟨V, f, hxV, hf, hV⟩ := exists_eq_norm_sq_mul hs hh ht hx hi
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => ‖evalOrZero f (j y)‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp x (hreg f x hxV)
  have h2 : ContDiff ℝ ∞ fun r : ℝ × ℝ => r.1 * r.2 := contDiff_fst.mul contDiff_snd
  refine (h2.contDiffAt.contMDiffAt.comp x (h1.prodMk_space (ha i x hi))).congr_of_eventuallyEq ?_
  filter_upwards [hj.continuousAt.eventually_mem ((isOpen_pointsIn V).mem_nhds hxV)] with y hy
  exact hV y hy

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (hJ : ∀ {W : X.left.Opens} (f : Γ(X.left, W)) (x : M), j x ∈ pointsIn W → ∀ v,
    mvfderiv 𝓘(ℝ, E) (fun y => evalOrZero f (j y)) x (J x v) =
      Complex.I * mvfderiv 𝓘(ℝ, E) (fun y => evalOrZero f (j y)) x v)

include hJ

/-- **The Chern form does not depend on the generator.** -/
theorem extDeriv_log_metric (ha0 : ∀ i x, j x ∈ pointsIn (U i) → 0 < a i x)
    (ha : ∀ i x, j x ∈ pointsIn (U i) → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (a i) x) {W : X.left.Opens}
    {t : Γ(N, W)} (ht : IsGenerator N t) {i : ι} {x : M} (hx : j x ∈ pointsIn W)
    (hi : j x ∈ pointsIn (U i))
    (hJx : DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x)) :
    Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => Real.log (h t y)) x =
      Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J fun y => Real.log (a i y)) x := by
  obtain ⟨V, f, hxV, hf, hV⟩ := exists_eq_norm_sq_mul hs hh ht hx hi
  have hVx : ∀ᶠ y in 𝓝 x, j y ∈ pointsIn V :=
    hj.continuousAt.eventually_mem ((isOpen_pointsIn V).mem_nhds hxV)
  have hix : ∀ᶠ y in 𝓝 x, j y ∈ pointsIn (U i) :=
    hj.continuousAt.eventually_mem ((isOpen_pointsIn (U i)).mem_nhds hi)
  have h1 : (fun y => Real.log (h t y)) =ᶠ[𝓝 x]
      (fun y => Real.log (‖evalOrZero f (j y)‖ ^ 2)) + fun y => Real.log (a i y) := by
    filter_upwards [hVx, hix] with y hy hyi
    have := hf y hy
    show Real.log (h t y) = Real.log (‖evalOrZero f (j y)‖ ^ 2) + Real.log (a i y)
    rw [hV y hy, Real.log_mul (by positivity) (ha0 i y hyi).ne']
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y => Real.log (‖evalOrZero f (j y)‖ ^ 2)) x := by
    have hn : ContDiffAt ℝ ∞ (fun z : ℂ => Real.log (‖z‖ ^ 2)) (evalOrZero f (j x)) :=
      (contDiff_norm_sq ℝ).contDiffAt.log (by have := hf x hxV; positivity)
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (‖evalOrZero f (j y)‖ ^ 2)) x :=
      hn.contMDiffAt.comp x (hreg f x hxV)
    exact hc.of_le ENat.LEInfty.out
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y => Real.log (a i y)) x :=
    (((Real.contDiffAt_log (n := ∞)).2 (ha0 i x hi).ne').contMDiffAt.comp x (ha i x hi)).of_le
      ENat.LEInfty.out
  have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 2 (fun y => evalOrZero f (j y)) x :=
    (hreg f x hxV).of_le ENat.LEInfty.out
  rw [extDeriv_twistedDifferential_congr J h1, extDeriv_twistedDifferential_add J h2 h3 hJx,
    extDeriv_twistedDifferential_log_norm_sq h4 (hf x hxV) (hVx.mono fun y hy => hJ f y hy),
    zero_add]

end Properties

end StatementNotions
