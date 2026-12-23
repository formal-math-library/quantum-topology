/-
The linearised Seiberg-Witten equations between a solution and an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DirectionHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.PairPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidSegments
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedOperators

/-!
# From a solution to an approximate solution

A solution of the Seiberg-Witten equations near an explicit path of pairs is joined with it by other
paths of pairs: its gauge is turned, and its distance to the explicit path shrinks. On the way the
linearised equations, as operators on square integrable paths, stay invertible together with
finitely many products, and so do their static limits.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsStaticPath`: the linearised equations at the static
  pairs at an end.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isPairPath_turned`: **the way from a solution to
  an approximate solution**, if there are estimates.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_explicitPath`: this is so for solutions near a
  path that comes to rest.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

open FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : SquarePaths H →L[ℝ] SquarePaths H}

/-- **Pair operators** for fields with the same direction. -/
theorem IsPairOperator.of_direction_eq {u u' : (y : Y) → TangentSpace (𝓡 3) y}
    {b : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]} (h : IsPairOperator he u ι R b A φ)
    (hu : direction he u = direction he u') : IsPairOperator he u' ι R b A φ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [pathHessian_eq_of_direction hu] at h2 h4
  exact ⟨h1, h2, h3, h4⟩

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open SeibergWitten SeibergWitten.VortexSurface

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}

/-- The operators `1 + p s R` are the linearised equations at the static pairs `(A, φ) + r s V`, in
the gauge `g` turned by the phase `f s θ`. -/
def IsStaticPath (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : D.Slice) → TangentSpace (𝓡 3) y)
    (R : PathOperator (Completion (SmoothSection D.pairs))) (f r : unitInterval → ℝ)
    (g : D.Slice → ℂ) (A φ : D.Slice → ℍ[ℝ]) (V : D.Slice → SpinorPair) (θ : D.Slice → ℝ)
    (p : unitInterval → D.ZeroTerm) : Prop :=
  ∀ s, IsPairOperator he u (D.oppositePath fun y => exp ((f s * θ y : ℝ) * I) * g y) R
    (.const ℝ (p s)) (fun _ y => A y - 2 * star (r s • V y).fst) fun _ y => φ y + (r s • V y).snd

/-- Fields without spinors do not see gauge transformations. -/
theorem oppositePath_eq {W : ℝ → D.Slice → SpinorPair} (hW : ∀ t y, (W t y).snd = 0)
    (g g' : D.Slice → ℂ) : D.oppositePath g W = D.oppositePath g' W := by
  have h1 (t : ℝ) (y : D.Slice) (c : ℂ) :
      gaugePair (direction D.isLocalFrameOn D.field y) c (flipPair (W t y)) =
        WithLp.toLp 2 (-(W t y).fst, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [gaugePair, flipPair, hW, spinorSMul]))
  simp only [oppositePath, h1]

variable {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
include hg ho

omit hg in
/-- Variations in another gauge. -/
private theorem oppositePath_mul (g g' : D.Slice → ℂ) (V : ℝ → D.Slice → SpinorPair) :
    D.oppositePath (fun y => g' y * g y) V =
      D.oppositePath g fun t y => gaugePair (direction he u y) (g' y) (V t y) := by
  refine congrArg D.squarePath (funext₂ fun t y => ?_)
  rw [← ho.direction he D.isLocalFrameOn]
  exact (gaugePair_gaugePair (he := D.isLocalFrameOn) D.field_ne_zero y (g y) (g' y) _).symm

/-- **The way from a solution to an approximate solution** near it. The solution is `(A, φ) + V`
after the gauge transformation with the phase `θ`. If there are estimates for all pairs between
them, and if the linearised equations at the solution are invertible with the clocks `W i`, then
this is true for all pairs on the way. -/
theorem exists_isPairPath_turned {R : PathOperator (Completion (SmoothSection D.pairs))}
    (hR : IsGreen R) {A φ : ℝ → D.Slice → ℍ[ℝ]}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    {V : ℝ → D.Slice → SpinorPair}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × D.Slice => V p.1 p.2)
    {θ : ℝ → D.Slice → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => θ p.1 p.2)
    {A₀ φ₀ A₁ φ₁ : D.Slice → ℍ[ℝ]} {V₀ V₁ : D.Slice → SpinorPair} {θ₀ θ₁ : D.Slice → ℝ}
    (h0 : TendsToStatic e atBot A φ V θ A₀ φ₀ V₀ θ₀)
    (h1 : TendsToStatic e atTop A φ V θ A₁ φ₁ V₁ θ₁)
    {k : ℕ} {W : Fin k → ℝ → D.Slice → SpinorPair} (hW : ∀ i, IsTestField univ (W i))
    (hW' : ∀ i t y, (W i t y).snd = 0)
    (hC : ∀ r ∈ Icc (0 : ℝ) 1, ∃ C, ∀ F, IsTestField univ F → pathMean e F ≤
      C * (pathMean e (pathHessian he u 1 (fun t y => A t y - 2 * star (r • V t y).fst)
        (fun t y => φ t y + (r • V t y).snd) F) +
          ‖fun i => ∫ p : ℝ × D.Slice, ⟪W i p.1 p.2, F p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖))
    {b₀ : ℝ →ᵇ D.ZeroTerm} {β β' : D.ZeroTerm} (hβ : Tendsto b₀ atBot (𝓝 β))
    (hβ' : Tendsto b₀ atTop (𝓝 β')) (hi : (greenOperator R (.const ℝ β)).IsInvertible)
    (hi' : (greenOperator R (.const ℝ β')).IsInvertible)
    (hS : (borderedBy (p := 0) (greenOperator R b₀) ![]
      (fun i => innerSL ℝ (D.oppositePath g (W i)) ∘L R) 0).IsInvertible)
    (h : IsPairOperator he u (D.oppositePath g) R b₀ (turnedForm e A V θ 1 1)
      (turnedSpinor (direction he u) φ V θ 1 1)) {f r : unitInterval → ℝ} (hf : Continuous f)
    (hr : Continuous r) (hf0 : f 0 = 1) (hr0 : r 0 = 1) (hr' : ∀ s, r s ∈ Icc (0 : ℝ) 1) :
    ∃ (b : unitInterval → ℝ →ᵇ D.ZeroTerm) (p q : unitInterval → D.ZeroTerm),
      IsPairPath he u (D.oppositePath g) R W (fun s => turnedForm e A V θ (f s) (r s))
        (fun s => turnedSpinor (direction he u) φ V θ (f s) (r s)) b p q ∧
      b 0 = b₀ ∧ p 0 = β ∧ q 0 = β' ∧ IsStaticPath he u R f r g A₀ φ₀ V₀ θ₀ p ∧
      IsStaticPath he u R f r g A₁ φ₁ V₁ θ₁ q := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  have hn := contMDiff_direction he u hu hu0
  have hθ' (s : unitInterval) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × D.Slice => f s * θ p.1 p.2 := contMDiff_const.mul hθ
  have hA' (s : unitInterval) := contMDiff_turnedForm (he := he) (f s) (r s) hA hV hθ
  have hφ' (s : unitInterval) := contMDiff_turnedSpinor (f s) (r s) hn hφ hV hθ
  have h6 {l : Filter ℝ} {A' φ' : D.Slice → ℍ[ℝ]} {V' : D.Slice → SpinorPair} {θ' : D.Slice → ℝ}
      (h : TendsToStatic e l A φ V θ A' φ' V' θ') (hl : l = atBot ∨ l = atTop) {s : unitInterval}
      {b : ℝ →ᵇ D.ZeroTerm} (hb : IsPairOperator he u (D.oppositePath g) R b
        (turnedForm e A V θ (f s) (r s)) (turnedSpinor (direction he u) φ V θ (f s) (r s)))
      {γ : D.ZeroTerm} (hγ : Tendsto b l (𝓝 γ)) :
      IsPairOperator he u (D.oppositePath fun y => exp ((f s * θ' y : ℝ) * I) * g y) R (.const ℝ γ)
        (fun _ y => A' y - 2 * star (r s • V' y).fst) fun _ y => φ' y + (r s • V' y).snd := by
    obtain ⟨A'', φ'', h7, h8, h9, h10, h11, h12⟩ :=
      h.exists_turned (he := he) (f s) (r s) hA hφ hV hθ hn
    refine IsPairOperator.of_turnVariation (ι := D.oppositePath g) hu hu0
      (θ := fun _ y => f s * θ' y) (contMDiff_const.mul (h.contMDiff_phase.comp contMDiff_snd))
      (oppositePath_mul (he := he) ho g _) ?_
    have h13 := isPairOperator_const_of_tendsto hg ho hR hb (hA' s) (hφ' s) hl h7 h8 h11 h12 hγ
    rw [← h9, ← h10] at h13
    exact h13
  have key := exists_isPairPath (he := he) hg ho hR
    (A := fun s => turnedForm e A V θ (f s) (r s))
    (φ := fun s => turnedSpinor (direction he u) φ V θ (f s) (r s))
    (a := fun s y d => (2 * (1 - r s)) • star d.2.2.1.fst + (2 * (1 - f s)) • d.2.2.2.2)
    (c := fun s y d => spinorSMul (direction he u y) (exp ((f s * d.2.2.2.1 : ℝ) * I))
      (d.2.1 + r s • d.2.2.1.snd) - spinorSMul (direction he u y) (exp (d.2.2.2.1 * I))
        (d.2.1 + d.2.2.1.snd)) ?_ hA' hφ' ?_ h0.tendstoUniformly h1.tendstoUniformly ?_ ?_ ?_ ?_ hW
          ?_ hβ hβ' hi hi' hS
  · refine key.imp fun b h => h.imp fun p h => h.imp fun q ⟨h2, h3, h4, h5⟩ =>
      ⟨h2, h3, h4, h5, fun s => ?_, fun s => ?_⟩
    · exact h6 h0 (.inl rfl) (h2.isPairOperator s) (h2.tendsto s).1
    · exact h6 h1 (.inr rfl) (h2.isPairOperator s) (h2.tendsto s).2
  · simpa only [hf0, hr0] using h
  · exact hA.continuous.prodMk (hφ.continuous.prodMk (hV.continuous.prodMk (hθ.continuous.prodMk
      (contMDiff_pathGradient he hθ).continuous)))
  · have h1 : Continuous fun f : SpinorPair => f.fst := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous
    fun_prop
  · have h1 {E : unitInterval × D.Slice × ℍ[ℝ] × ℍ[ℝ] × SpinorPair × ℝ × ℍ[ℝ] → ℂ × ℍ[ℝ]}
        (hE : Continuous E) := contDiff_spinorSMul.continuous.comp
      ((hn.continuous.comp (continuous_fst.comp continuous_snd)).prodMk hE)
    have h2 : Continuous fun f : SpinorPair => f.snd := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous
    have h3 := (h1 (E := fun q => (exp ((f q.1 * q.2.2.2.2.2.1 : ℝ) * I),
      q.2.2.2.1 + r q.1 • q.2.2.2.2.1.snd)) (by fun_prop)).sub
      (h1 (E := fun q => (exp (q.2.2.2.2.2.1 * I), q.2.2.2.1 + q.2.2.2.2.1.snd)) (by fun_prop))
    exact h3
  · intro s t y
    have h1 (c : ℝ) : star (c • V t y).fst = c • star (V t y).fst :=
      Quaternion.star_smul c (V t y).fst
    simp only [turnedForm_eq _ _ hθ, h1, two_mul, hf0, hr0]
    module
  · intro s t y
    simp only [turnedSpinor, hf0, hr0, one_mul, one_smul]
    rfl
  · exact fun s => exists_pathMean_le_turn hu hu0 (hθ' s) hW' (hC _ (hr' s))

variable {u' : (y : D.Slice) → TangentSpace (𝓡 3) y} (hu' : direction he u = direction he u')
include hu'

/-- **The way from a solution `z` to the approximate solution `(A, φ)`** near it. The phase of the
gauge transformation between them is multiplied by `f`, and their distance `V` by `r`. The operators
`1 + b s R` are the linearised equations at these pairs, in a static gauge that may be turned by any
phase `η`. They stay invertible together with the products with the forms `W i`, and so do their
static limits `1 + p s R` and `1 + q s R`. These are the linearised equations at static pairs of the
same kind. -/
theorem exists_explicitPath {R : PathOperator (Completion (SmoothSection D.pairs))} (hR : IsGreen R)
    {v m w : ℝ → D.Slice → Fin 3 → ℝ} {K τ₀ τ ρ : ℝ} {χ : ℝ → D.Slice → ℝ} {k : ℕ}
    {W : Fin k → ℝ → D.Slice → SpinorPair} {A φ : ℝ → D.Slice → ℍ[ℝ]}
    {V : ℝ → D.Slice → SpinorPair} {z : ℝ → MonopoleFloer.Field D.Slice}
    (h : IsMovingStart he u' w v m K τ₀ ρ χ W A φ) (hV : IsNearbyLine he u' v m τ ρ χ w A φ V z)
    (hE : IsRigidSegment he u' W A φ V) (hW : ∀ i, IsTestField univ (W i))
    (hW' : ∀ i t y, (W i t y).snd = 0) {b₀ : ℝ →ᵇ D.ZeroTerm} {β β' : D.ZeroTerm}
    (hβ : Tendsto b₀ atBot (𝓝 β)) (hβ' : Tendsto b₀ atTop (𝓝 β'))
    (hi : (greenOperator R (.const ℝ β)).IsInvertible)
    (hi' : (greenOperator R (.const ℝ β')).IsInvertible)
    (hb : IsPairOperator he u' (D.oppositePath g) R b₀ (fun t y => imQ ((z t).1 y))
      fun t => (z t).2)
    (hS : (borderedBy (p := 0) (greenOperator R b₀) ![]
      (fun i => innerSL ℝ (D.oppositePath g (W i)) ∘L R) 0).IsInvertible)
    {f r : unitInterval → ℝ} (hf : Continuous f) (hr : Continuous r) (hf0 : f 0 = 1) (hr0 : r 0 = 1)
    (hr' : ∀ s, r s ∈ Icc (0 : ℝ) 1) :
    ∃ (g' : D.Slice → ℂ) (θ : ℝ → D.Slice → ℝ) (θ' : D.Slice → ℝ) (V₀ V₁ : D.Slice → SpinorPair)
      (x₀ x₁ : MonopoleFloer.Field D.Slice), g' ∈ gaugeGroup D.Slice ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' ∧
      IsNearbyEnd e τ ρ (A (-ρ ^ τ₀)) (φ (-ρ ^ τ₀)) V₀ x₀ ∧
      IsNearbyEnd e τ ρ (A (ρ ^ τ₀)) (φ (ρ ^ τ₀)) V₁ x₁ ∧
      IsSlowlySmall he u' (fun _ => v (-ρ ^ τ₀)) (fun _ => m (-ρ ^ τ₀)) τ ρ (fun _ => χ (-ρ ^ τ₀))
        (fun _ => V₀) ∧
      IsSlowlySmall he u' (fun _ => v (ρ ^ τ₀)) (fun _ => m (ρ ^ τ₀)) τ ρ (fun _ => χ (ρ ^ τ₀))
        (fun _ => V₁) ∧
      ∀ η : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η →
        let g'' (y : D.Slice) : ℂ := exp (η y * I) * g' y
        ∃ (b : unitInterval → ℝ →ᵇ D.ZeroTerm) (p q : unitInterval → D.ZeroTerm),
          IsPairPath he u' (D.oppositePath g'') R W
            (fun s => turnedForm e A V (fun t y => θ t y - η y) (f s) (r s))
            (fun s => turnedSpinor (direction he u') φ V (fun t y => θ t y - η y) (f s) (r s))
              b p q ∧
          b 0 = b₀ ∧ p 0 = β ∧ q 0 = β' ∧
          IsStaticPath he u' R f r g'' (A (-ρ ^ τ₀)) (φ (-ρ ^ τ₀)) V₀ (fun y => -η y) p ∧
          IsStaticPath he u' R f r g'' (A (ρ ^ τ₀)) (φ (ρ ^ τ₀)) V₁ (fun y => θ' y - η y) q := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  have hu0' (y : D.Slice) : u' y ≠ 0 := fun h => by
    have h1 := direction_sq_add_sq_add_sq he u (hu0 y)
    rw [hu'] at h1
    simp [direction, h] at h1
  have hn : Continuous (direction he u') := hu' ▸ (contMDiff_direction he u hu hu0).continuous
  obtain ⟨g', θ, θ', V₀, V₁, x₀, x₁, hg', hθ, hθA, hz, hV₀, hV₁, h0, h1⟩ :=
    hV.exists_tendsToStatic hu0' h
  have h3 := hV.isSlowlySmall_of_tendsToStatic h hn (s := -1) (by simp) (l := atBot)
    (by simpa only [neg_one_mul] using tendsto_neg_atTop_atBot) h0
  have h4 := hV.isSlowlySmall_of_tendsToStatic h hn (s := 1) (by simp) (l := atTop)
    (by simp only [one_mul]; exact tendsto_id) h1
  simp only [neg_one_mul, one_mul] at h3 h4
  refine ⟨_, θ, θ', V₀, V₁, x₀, x₁, mul_mem_gaugeGroup hg' hg, h1.contMDiff_phase, hV₀, hV₁, h3, h4,
    fun η hη => ?_⟩
  rw [← gaugeField_eq_of_direction_eq hu'] at hz
  have hθη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => θ p.1 p.2 - η p.2 :=
    hθ.sub (hη.comp contMDiff_snd)
  have hexp {η : D.Slice → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η) :
      (fun y => exp (η y * I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup hη 1
  have hg₂ := mul_mem_gaugeGroup (hexp hη) hg'
  have hι (V : ℝ → D.Slice → SpinorPair) :
      D.oppositePath (fun y => exp (η y * I) * (g' y * g y)) V = D.oppositePath g fun t y =>
        gaugePair (direction he u y) (exp (η y * I) * g' y) (V t y) := by
    simp only [← mul_assoc]
    exact oppositePath_mul ho g _ V
  have h2 := (hb.of_direction_eq hu'.symm).of_gaugeField hu hu0 hθη
    (A := fun t y => A t y - 2 * star (V t y).fst) (φ := fun t y => φ t y + (V t y).snd)
    (fun t y => (deriv_sub_const _).trans (hθA t y)) hg₂ (fun t => ?_) hι
  · have h0' := h0.sub_phase hθ hη
    simp only [Pi.zero_apply, zero_sub] at h0'
    have hS' : (borderedBy (p := 0) (greenOperator R b₀) ![] (fun i => innerSL ℝ (D.oppositePath
        (fun y => exp (η y * I) * (g' y * g y)) (W i)) ∘L R) 0).IsInvertible := by
      simpa only [oppositePath_eq (hW' _) (fun y => exp (η y * I) * (g' y * g y)) g] using hS
    have key := exists_isPairPath_turned (he := he)
      (mul_mem_gaugeGroup (hexp hη) (mul_mem_gaugeGroup hg' hg)) ho hR h.contMDiff_form
      h.contMDiff_spinor hV.contMDiff hθη h0' (h1.sub_phase hθ hη) hW hW' ?_ hβ hβ' hi hi' hS' ?_
      hf hr hf0 hr0 hr'
    · rw [hu'] at key
      exact key.imp fun b h => h.imp fun p h => h.imp fun q ⟨h2, h3, h4, h5, h6, h7⟩ =>
        ⟨⟨h2.continuous, fun s => (h2.isPairOperator s).of_direction_eq hu', h2.tendsto,
          h2.isInvertible⟩, h3, h4, h5, fun s => (h6 s).of_direction_eq hu',
            fun s => (h7 s).of_direction_eq hu'⟩
    · intro r hr
      rw [pathHessian_eq_of_direction hu']
      exact (hE r hr).2
    · exact (congrArg₂ (IsPairOperator he u _ R b₀)
        (funext₂ fun t y => by simp only [turnedForm, one_smul, one_mul])
        (funext₂ fun t y => by simp only [turnedSpinor, one_smul, one_mul])).mpr h2
  · have hs {θ : ℝ → D.Slice → ℝ}
        (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => θ p.1 p.2) :
        (fun y => exp (θ t y * I)) ∈ gaugeGroup D.Slice :=
      hexp (η := θ t) (hθ.comp (contMDiff_const.prodMk contMDiff_id))
    rw [hz, gaugeField_gaugeField hu0 hg' (hs hθ),
      gaugeField_gaugeField hu0 hg₂ (hs (θ := fun t y => θ t y - η y) hθη)]
    refine congrArg (fun a => MonopoleFloer.gaugeField he u a _) (funext fun y => ?_)
    rw [← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]

end FurtherProofs.MonopoleKnot.SliceDatum
