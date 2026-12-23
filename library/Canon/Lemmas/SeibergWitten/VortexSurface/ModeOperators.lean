/-
Functions on a strip and variations of vortices, as bounded operators on paths.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalProducts
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneFunctions
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripTests
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Inverse
import Canon.Lemmas.SeibergWitten.VortexSurface.AdjointPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.StripModes
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Variations of vortices as operators on paths

Smooth functions on a strip are dense in the square integrable ones. So linear maps from such
functions to fields over a cylinder that are bounded in mean square give bounded operators on paths.

## Main results

* `SeibergWitten.VortexSurface.isPlanePath_of_inner`: paths are known by their products.
* `SeibergWitten.VortexSurface.exists_pathOperator`: bounded operators on paths.
* `SeibergWitten.VortexSurface.IsStripLift.exists_pathOperators`: **the variations of both types.**
-/

open Manifold MeasureTheory Set UniformSpace
open FloerAnalysis FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum} {g : ℕ} {α β : ℝ}

/-- Smooth functions on a strip. -/
private def stripTests (g : ℕ) (α β : ℝ) : Submodule ℝ (ℂ → EuclideanSpace ℂ (Fin g)) where
  carrier := {a | IsStripTest α β a}
  add_mem' ha hb := ⟨ha.contDiff.add hb.contDiff, ha.hasCompactSupport.add hb.hasCompactSupport,
    fun t => by rw [Pi.add_apply, map_add, ha.left, hb.left],
    fun t => by rw [Pi.add_apply, map_add, ha.right, hb.right]⟩
  zero_mem' := ⟨contDiff_const, .zero, fun _ => map_zero _, fun _ => map_zero _⟩
  smul_mem' c a ha := ⟨ha.contDiff.const_smul c, ha.hasCompactSupport.smul_left (f := fun _ => c),
    fun t => by rw [Pi.smul_apply, map_smul, ha.left],
    fun t => by rw [Pi.smul_apply, map_smul, ha.right]⟩

/-- Smooth functions on a strip as paths. -/
private theorem exists_testPath (g : ℕ) (α β : ℝ) :
    ∃ P : stripTests g α β →ₗ[ℝ] SquarePaths (IntervalFunctions g α β),
      ∀ a, IsPlanePath a.1 (P a) := by
  choose u hu using fun a : stripTests g α β =>
    exists_isPlanePath (α := α) (β := β) a.2.contDiff.continuous a.2.hasCompactSupport
  refine ⟨⟨⟨u, fun a b => (hu (a + b)).unique ((hu a).add (hu b))⟩,
    fun c a => (hu (c • a)).unique ?_⟩, hu⟩
  · filter_upwards [hu a, Lp.coeFn_smul c (u a)] with t h1 h3
    rw [RingHom.id_apply, h3, Pi.smul_apply]
    filter_upwards [h1, Lp.coeFn_smul c (u a t)] with s h4 h6
    rw [h6, Pi.smul_apply, h4]
    rfl

/-- **Smooth functions on a strip are dense.** -/
private theorem denseRange_testPath (hαβ : α < β)
    {P : stripTests g α β →ₗ[ℝ] SquarePaths (IntervalFunctions g α β)}
    (hP : ∀ a, IsPlanePath a.1 (P a)) : DenseRange P := by
  choose u u' y h1 h2 h3 h4 h5 using fun a : {a : ℂ → EuclideanSpace ℂ (Fin g) //
    IsStripTest α β a} => a.2.exists_path hαβ
  obtain ⟨f, hf, h6⟩ := isKnownOn_stripTest hαβ h1 fun a => (h2 a).add (h3 a)
  have h7 := isInverse_timeGreen (isSymmetric_intervalInverse (d := g) hαβ subset_rfl)
    (injective_intervalInverse hαβ)
  refine (h7.denseRange.comp hf (timeGreen _).continuous).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a.1, a.2⟩, (hP _).unique (by rw [Function.comp_apply, (h6 a).1]; exact h1 a)⟩

/-- **A path is a function on the plane** if its products with smooth functions are those of the
function. -/
theorem isPlanePath_of_inner (hαβ : α < β) {u : SquarePaths (IntervalFunctions g α β)}
    {x : ℂ → EuclideanSpace ℂ (Fin g)} (hx : MemLp x 2)
    (h : ∀ a f, IsStripTest α β a → IsPlanePath a f →
      ⟪u, f⟫ = ∫ z in {z : ℂ | z.re ∈ Icc α β}, ⟪x z, a z⟫) : IsPlanePath x u := by
  obtain ⟨P, hP⟩ := exists_testPath g α β
  obtain ⟨v, hv⟩ := exists_isPlanePath_of_memLp (α := α) (β := β) hx
  obtain rfl : u = v := (denseRange_testPath hαβ hP).eq_of_inner_left ℝ fun a => by
    rw [h a.1 _ a.2 (hP a), hv.inner_eq (hP a) hx.1 a.2.contDiff.continuous.aestronglyMeasurable]
  exact hv

/-- Fields over the cylinder as paths. -/
private theorem fieldPath_add {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (hW : IsTestField univ W) :
    D.fieldPath (fun t y => V t y + W t y) = D.fieldPath V + D.fieldPath W := by
  rw [D.fieldPath_eq, D.fieldPath_eq, D.fieldPath_eq,
    SliceDatum.quaternionLp_add hV.isCompactPath hW.isCompactPath, map_add]

private theorem fieldPath_smul {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (c : ℝ) :
    D.fieldPath (fun t y => c • V t y) = c • D.fieldPath V := by
  rw [D.fieldPath_eq, D.fieldPath_eq, SliceDatum.quaternionLp_smul hV.isCompactPath, map_smul]

/-- The norm of a function on a strip. -/
private theorem norm_path {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : Continuous a)
    {f : SquarePaths (IntervalFunctions g α β)} (h : IsPlanePath a f) :
    ‖f‖ = √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, h.inner_eq h ha.aestronglyMeasurable ha.aestronglyMeasurable]
  simp only [real_inner_self_eq_norm_sq]

/-- **Linear maps from functions on a strip to fields** that are bounded in mean square give bounded
operators on paths. -/
theorem exists_pathOperator (hαβ : α < β)
    {F : (ℂ → EuclideanSpace ℂ (Fin g)) → ℝ → D.Slice → SpinorPair}
    (hadd : ∀ a b t y, F (a + b) t y = F a t y + F b t y)
    (hsmul : ∀ (c : ℝ) a t y, F (c • a) t y = c • F a t y)
    (hF : ∀ a, IsStripTest α β a → IsTestField univ (F a)) {C : ℝ}
    (hC : ∀ a, IsStripTest α β a →
      pathMean D.frame (F a) ≤ C * √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z‖ ^ 2)) :
    ∃ N : SquarePaths (IntervalFunctions g α β) →L[ℝ]
        SquarePaths (Completion (SmoothSection D.pairs)), (0 ≤ C → ‖N‖ ≤ C) ∧
      ∀ a f, IsStripTest α β a → IsPlanePath a f → N f = D.fieldPath (F a) := by
  obtain ⟨P, hP⟩ := exists_testPath g α β
  let Q : stripTests g α β →ₗ[ℝ] SquarePaths (Completion (SmoothSection D.pairs)) :=
    { toFun a := D.fieldPath (F a.1)
      map_add' a b := by
        rw [← fieldPath_add (hF _ a.2) (hF _ b.2)]
        exact congrArg D.fieldPath (funext₂ (hadd _ _))
      map_smul' c a := by
        rw [RingHom.id_apply, ← fieldPath_smul (hF _ a.2)]
        exact congrArg D.fieldPath (funext₂ (hsmul _ _)) }
  have h0 (a : stripTests g α β) : ‖Q a‖ ≤ C * ‖P a‖ := by
    change ‖D.fieldPath (F a.1)‖ ≤ _
    rw [SliceDatum.norm_fieldPath (hF _ a.2), norm_path a.2.contDiff.continuous (hP a)]
    exact hC _ a.2
  have h1 := denseRange_testPath hαβ hP
  refine ⟨Q.extendOfNorm P, fun hC0 => LinearMap.opNorm_extendOfNorm_le h1 hC0 h0,
    fun a f ha hf => ?_⟩
  rw [← (hP ⟨a, ha⟩).unique hf]
  exact Q.extendOfNorm_eq h1 ⟨C, h0⟩ ⟨a, ha⟩

section Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d ρ : ℝ} {f : ℂ → ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {π : ℝ × Y → ℂ}
  {L : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}

private theorem stripMode_add (a b : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ) (y : Y) :
    stripMode he u v κ f σ d foot π L ρ (a + b) t y =
      stripMode he u v κ f σ d foot π L ρ a t y + stripMode he u v κ f σ d foot π L ρ b t y := by
  simp only [stripMode, unitMode, mode, normalField, alphaPart, spread, Pi.add_apply, map_add,
    smul_add, mul_add, add_mul, add_sub_add_comm, normalVector_add, star_add, modeValue_add]

private theorem stripMode_smul (c : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ) (y : Y) :
    stripMode he u v κ f σ d foot π L ρ (c • a) t y =
      c • stripMode he u v κ f σ d foot π L ρ a t y := by
  simp only [stripMode, unitMode, mode, normalField, alphaPart, spread, Pi.smul_apply, map_smul,
    smul_comm _ c, mul_smul_comm, smul_mul_assoc, ← smul_sub, normalVector_smul,
    Quaternion.star_smul, modeValue_smul]

private theorem stripComode_add (a b : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ) (y : Y) :
    stripComode he u κ f σ d foot π L ρ (a + b) t y =
      stripComode he u κ f σ d foot π L ρ a t y + stripComode he u κ f σ d foot π L ρ b t y := by
  simp only [stripComode, unitComode, comode, spread, Pi.add_apply, map_add, smul_add, mul_add,
    add_mul, Finset.sum_add_distrib, Quaternion.im_add, modeValue_add]

private theorem stripComode_smul (c : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)) (t : ℝ) (y : Y) :
    stripComode he u κ f σ d foot π L ρ (c • a) t y =
      c • stripComode he u κ f σ d foot π L ρ a t y := by
  simp only [stripComode, unitComode, comode, spread, Pi.smul_apply, map_smul, smul_comm _ c,
    mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Quaternion.im_smul, modeValue_smul]

end Linear

variable {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {v : ℝ → D.Slice → Fin 3 → ℝ}
  {Ω : Set (ℝ × D.Slice)} {σ P B : ℝ → D.Slice → ℍ[ℝ]} {d κ K : ℝ}
  {foot : ℝ × D.Slice → ℝ × D.Slice} {R : ℝ → D.Slice → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {f : ℂ → ℝ}
  {W : Fin g → Set ℂ} {π : ℝ × D.Slice → ℂ}
  {L L' : ℝ × D.Slice → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- **Functions on a strip as variations of vortices** are bounded operators on paths. -/
theorem IsStripLift.exists_pathOperators
    (h : IsStripLift D.isLocalFrameOn u v Ω σ P B d foot K W π L L' A A' C)
    (hS : IsCurveSetting D.isLocalFrameOn u v Ω σ P B d foot R)
    (hΩ : ∀ p q : ℝ × D.Slice, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hσ : IsTransverseSection D.isLocalFrameOn u v σ) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hαβ : α < β) {k : Fin g → ℂ → ℝ} (hk : ∀ i, ContDiff ℝ ∞ (k i)) {b : ℝ}
    (hkb : ∀ i z, |k i z| ≤ b) (hkW : ∀ i, tsupport (k i) ⊆ W i)
    (hkαβ : ∀ i z, k i z ≠ 0 → z.re ∈ Icc α β) :
    ∃ C₁ : ℝ, ∀ ρ ≥ 1, ∃ N N' : SquarePaths (IntervalFunctions g α β) →L[ℝ]
        SquarePaths (Completion (SmoothSection D.pairs)), ‖N‖ ≤ C₁ ∧ ‖N'‖ ≤ C₁ ∧
      ∀ a f₀, IsStripTest α β a → IsPlanePath a f₀ →
        N f₀ = D.fieldPath (stripMode D.isLocalFrameOn u v κ f σ d foot π L ρ (cutComponents k a)) ∧
        N' f₀ = D.fieldPath
          (stripComode D.isLocalFrameOn u κ f σ d foot π L' ρ (cutComponents k a)) := by
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_pathMean_le hS hΩ hσ hf hκ
  -- the products with the functions `k`
  have hka (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) (i : Fin g) :
      IsPlaneTest (W i) fun z => cutComponents k a z i := by
    refine ⟨(hk i).smul (((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff.comp ha.contDiff), ?_, (tsupport_smul_subset_left _ _).trans (hkW i)⟩
    exact ha.hasCompactSupport.mono fun z hz h0 => hz (by simp [cutComponents, h0])
  have hk2 (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) :
      √(∫ z, ‖cutComponents k a z‖ ^ 2) ≤
        |b| * √(∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z‖ ^ 2) := by
    have h2 (z : ℂ) : ‖cutComponents k a z‖ ^ 2 ≤
        {z : ℂ | z.re ∈ Icc α β}.indicator (fun z => b ^ 2 * ‖a z‖ ^ 2) z := by
      rw [EuclideanSpace.norm_sq_eq]
      by_cases hz : z.re ∈ Icc α β
      · rw [indicator_of_mem (by exact hz), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        change ‖k i z • a z i‖ ^ 2 ≤ _
        rw [norm_smul, mul_pow, Real.norm_eq_abs]
        gcongr ?_ * _
        exact sq_le_sq' (by linarith [abs_nonneg (k i z), hkb i z]) (hkb i z)
      · rw [indicator_of_notMem (by exact hz)]
        refine (Finset.sum_eq_zero fun i _ => ?_).le
        have h3 : k i z = 0 := of_not_not fun h => hz (hkαβ i z h)
        change ‖k i z • a z i‖ ^ 2 = 0
        rw [h3, zero_smul, norm_zero, sq, mul_zero]
    have hm : MeasurableSet {z : ℂ | z.re ∈ Icc α β} :=
      measurableSet_Icc.preimage Complex.measurable_re
    have hi : Integrable fun z => b ^ 2 * ‖a z‖ ^ 2 :=
      (integrable_norm_sq ha.contDiff.continuous ha.hasCompactSupport).const_mul _
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg b), ← integral_const_mul,
      ← integral_indicator hm]
    exact Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      (hi.indicator hm) (.of_forall h2))
  have hadd (a a' : ℂ → EuclideanSpace ℂ (Fin g)) :
      cutComponents k (a + a') = cutComponents k a + cutComponents k a' :=
    funext fun z => PiLp.ext fun i => smul_add _ _ _
  have hsmul (c : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)) :
      cutComponents k (c • a) = c • cutComponents k a :=
    funext fun z => PiLp.ext fun i => smul_comm (k i z) c (a z i)
  refine ⟨C₁ * |b|, fun ρ hρ => ?_⟩
  have h2 (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) :=
    h1 ρ (cutComponents k a) hρ (hka a ha)
  obtain ⟨N, hN, h3⟩ := exists_pathOperator hαβ
    (F := fun a => stripMode D.isLocalFrameOn u v κ f σ d foot π L ρ (cutComponents k a))
    (fun a a' t y => by rw [hadd, stripMode_add]) (fun c a t y => by rw [hsmul, stripMode_smul])
    (fun a ha => (h2 a ha _ (.inl rfl)).1) (C := C₁ * |b|)
    fun a ha => (h2 a ha _ (.inl rfl)).2.trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hk2 a ha) hC₁)
  obtain ⟨N', hN', h4⟩ := exists_pathOperator hαβ
    (F := fun a => stripComode D.isLocalFrameOn u κ f σ d foot π L' ρ (cutComponents k a))
    (fun a a' t y => by rw [hadd, stripComode_add]) (fun c a t y => by rw [hsmul, stripComode_smul])
    (fun a ha => (h2 a ha _ (.inr rfl)).1) (C := C₁ * |b|)
    fun a ha => (h2 a ha _ (.inr rfl)).2.trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hk2 a ha) hC₁)
  exact ⟨N, N', hN (by positivity), hN' (by positivity),
    fun a f₀ ha hf₀ => ⟨h3 a f₀ ha hf₀, h4 a f₀ ha hf₀⟩⟩

end SeibergWitten.VortexSurface
