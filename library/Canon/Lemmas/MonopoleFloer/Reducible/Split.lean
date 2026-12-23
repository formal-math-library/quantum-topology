/-
The dimensions at paths on the boundary of the blow-up along which the vector field splits.
-/
import Canon.Lemmas.MonopoleFloer.DimensionRank
import Canon.Lemmas.MonopoleFloer.Reducible.RadialEquation

/-!
# The normal component of the linearised flow

Let the vector field split along a path on the boundary of the blow-up.  Then the normal component
of a variation satisfies an equation of its own.  If it has a decaying solution, then the moduli
space has one dimension more than its reducible part, and otherwise the same.

## Main definition

* `MonopoleFloer.IsSplitAlong he u q γ`: the vector field on the blow-up splits along the path `γ`
  on the boundary.

## Main results

* `MonopoleFloer.IsSplitAlong.hasDimension_add_one_iff`,
  `MonopoleFloer.IsSplitAlong.hasDimension_iff`: the dimensions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The vector field on the blow-up *splits* along the path `γ` on the boundary: its derivative
multiplies the component normal to the boundary by the rate, which depends smoothly on the time. -/
structure IsSplitAlong (γ : ℝ → BlownUp Y) : Prop where
  radius_eq_zero (t : ℝ) : (γ t).radius = 0
  contDiff_rate : ContDiff ℝ ∞ fun t => rate he u q (γ t)
  hessian_eq (t : ℝ) (v : Tangent Y) : IsTangent e (γ t) v → hessian he u q (γ t) v =
    hessian he u q (γ t) (v.1, 0, v.2.2) + (0, rate he u q (γ t) * v.2.1, 0)

/-- The part of a path of variations that is tangent to the boundary. -/
def boundaryPart {Y : Type*} (v : ℝ → Tangent Y) (t : ℝ) : Tangent Y := ((v t).1, 0, (v t).2.2)

/-- The path of variations normal to the boundary with component `r`. -/
def normalPath (Y : Type*) (r : ℝ → ℝ) (t : ℝ) : Tangent Y := (0, r t, 0)

/-- A path of variations is the sum of its two parts. -/
theorem boundaryPart_add_normalPath {Y : Type*} (v : ℝ → Tangent Y) :
    boundaryPart v + normalPath Y (fun t => (v t).2.1) = v :=
  funext fun _ => Prod.ext (add_zero _) (Prod.ext (zero_add _) (add_zero _))

variable {he u q} {γ : ℝ → BlownUp Y}

/-- A path of variations decays exactly if its boundary part and its normal component do. -/
theorem isDecaying_iff {v : ℝ → Tangent Y} : IsDecaying he u γ v ↔
    IsDecaying he u γ (boundaryPart v) ∧ ContDiff ℝ ∞ (fun t => (v t).2.1) ∧
      Tendsto (fun t => (v t).2.1) atBot (𝓝 0) ∧ Tendsto (fun t => (v t).2.1) atTop (𝓝 0) := by
  constructor
  · rintro ⟨⟨hv, ht⟩, ⟨c, w, hc, ⟨f, hf, rfl⟩, hw⟩, ⟨c', w', hc', ⟨f', hf', rfl⟩, hw'⟩⟩
    exact ⟨⟨⟨⟨hv.1, contDiff_const⟩, ht⟩,
      ⟨c, _, hc, ⟨f, hf, rfl⟩, hw.1, tendsto_const_nhds, hw.2.2⟩,
      ⟨c', _, hc', ⟨f', hf', rfl⟩, hw'.1, tendsto_const_nhds, hw'.2.2⟩⟩, hv.2, hw.2.1, hw'.2.1⟩
  · rintro ⟨⟨⟨hv, ht⟩, ⟨c, w, hc, ⟨f, hf, rfl⟩, hw⟩, ⟨c', w', hc', ⟨f', hf', rfl⟩, hw'⟩⟩, h, h1, h2⟩
    exact ⟨⟨⟨hv.1, h⟩, ht⟩, ⟨c, _, hc, ⟨f, hf, rfl⟩, hw.1, h1, hw.2.2⟩,
      ⟨c', _, hc', ⟨f', hf', rfl⟩, hw'.1, h2, hw'.2.2⟩⟩

namespace IsSplitAlong

variable (h : IsSplitAlong he u q γ)

include h

/-- **The linearised flow at the boundary** splits. -/
theorem linearisedFlow_eq {v : ℝ → Tangent Y} (hv : ∀ t, IsTangent e (γ t) (v t)) (t : ℝ) :
    linearisedFlow he u q γ v t = linearisedFlow he u q γ (boundaryPart v) t +
      (0, deriv (fun s => (v s).2.1) t + rate he u q (γ t) * (v t).2.1, 0) := by
  rw [linearisedFlow, linearisedFlow, h.hessian_eq t _ (hv t), ← add_assoc]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [tangentTimeDeriv, boundaryPart]
  · simp [tangentTimeDeriv, boundaryPart]
    ring
  · simp [tangentTimeDeriv, boundaryPart]

/-- The normal component of a solution satisfies the radial equation, and its boundary part is a
solution too. -/
theorem linearisedFlow_eq_zero_iff {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) :
    linearisedFlow he u q γ v = 0 ↔ linearisedFlow he u q γ (boundaryPart v) = 0 ∧
      ∀ t, HasDerivAt (fun s => (v s).2.1) (-rate he u q (γ t) * (v t).2.1) t := by
  have h1 (t : ℝ) := h.linearisedFlow_eq hv.2 t
  have h2 (t : ℝ) : (linearisedFlow he u q γ (boundaryPart v) t).2.1 = 0 := by
    simp [linearisedFlow, tangentTimeDeriv, boundaryPart, hessian, blownGradient, BlownUp.move,
      h.radius_eq_zero]
  have h3 (t : ℝ) : HasDerivAt (fun s => (v s).2.1) (-rate he u q (γ t) * (v t).2.1) t ↔
      deriv (fun s => (v s).2.1) t + rate he u q (γ t) * (v t).2.1 = 0 := by
    rw [← eq_neg_iff_add_eq_zero, ← neg_mul]
    exact ⟨HasDerivAt.deriv, fun h => h ▸ (hv.1.2.differentiable (by simp) t).hasDerivAt⟩
  simp_rw [h3]
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => funext fun t => ?_⟩
  · have h4 (t : ℝ) := (h1 t).symm.trans (congrFun h t)
    refine ⟨funext fun t => Prod.ext ?_ (Prod.ext (h2 t) ?_), fun t => ?_⟩
    · simpa using congrArg (fun w : Tangent Y => w.1) (h4 t)
    · simpa using congrArg (fun w : Tangent Y => w.2.2) (h4 t)
    · simpa [h2] using congrArg (fun w : Tangent Y => w.2.1) (h4 t)
  · rw [h1, h, h']
    exact add_zero _

/-- **The dimension if no normal variation decays.** -/
theorem hasDimension_iff {n : ℕ}
    (hl : (∃ L, 0 < L ∧ Tendsto (fun t => rate he u q (γ t)) atBot (𝓝 L)) ∨
      ∃ L, L < 0 ∧ Tendsto (fun t => rate he u q (γ t)) atTop (𝓝 L)) :
    HasDimension he u q γ n ↔ HasReducibleDimension he u q γ n := by
  suffices hs : decayingSolutions he u q univ γ = decayingSolutions he u q boundaryVariations γ by
    rw [HasDimension, HasReducibleDimension, hasDimensionWithin_iff, hasDimensionWithin_iff,
      solutionSpace, solutionSpace, hs]
  refine Subset.antisymm (fun v hv => ⟨?_, hv.2⟩) fun v hv => ⟨mem_univ v, hv.2⟩
  obtain ⟨-, hd, hv0⟩ := hv
  obtain ⟨-, -, h1, h2⟩ := isDecaying_iff.1 hd
  have h3 := ((h.linearisedFlow_eq_zero_iff hd.1).1 hv0).2
  rcases hl with ⟨L, hL, hl⟩ | ⟨L, hL, hl⟩
  · exact radial_eq_zero_of_tendsto_atBot h.contDiff_rate.continuous hl hL h3 h1
  · exact radial_eq_zero_of_tendsto_atTop h.contDiff_rate.continuous hl hL h3 h2

variable {c c' : BlownUp Y} (hc : TendsToPoint e atBot γ c) (hc' : TendsToPoint e atTop γ c')
  {L L' : ℝ} (hL : L < 0) (hl : Tendsto (fun t => rate he u q (γ t)) atBot (𝓝 L))
  (hL' : 0 < L') (hl' : Tendsto (fun t => rate he u q (γ t)) atTop (𝓝 L'))

include hc hc' hL hl hL' hl'

/-- The solution normal to the boundary. -/
theorem normalPath_mem_decayingSolutions :
    normalPath Y (radialSolution fun t => rate he u q (γ t)) ∈ decayingSolutions he u q univ γ := by
  have hs := h.contDiff_rate
  have hz (c : BlownUp Y) : IsOrbitTangent he u c 0 := ⟨fun _ => 0, contMDiff_const, by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_)) <;>
      simp [gaugeDirection, frameDeriv_fun_const]⟩
  have hn {l : Filter ℝ} : TendsToTangent e l (fun _ => (0 : Tangent Y)) 0 :=
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩
  have ht {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) : IsTangentAlong e γ (normalPath Y r) :=
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, hr⟩, fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by
      simp [normalPath]⟩⟩
  refine ⟨mem_univ _, isDecaying_iff.2 ⟨⟨ht contDiff_const, ⟨c, 0, hc, hz c, hn⟩, c', 0, hc', hz c',
    hn⟩, contDiff_radialSolution hs, tendsto_radialSolution_atBot hs.continuous hl hL,
      tendsto_radialSolution_atTop hs.continuous hl' hL'⟩, ?_⟩
  refine (h.linearisedFlow_eq_zero_iff (ht (contDiff_radialSolution hs))).2
    ⟨funext fun t => ?_, hasDerivAt_radialSolution hs.continuous⟩
  have h1 : boundaryPart (normalPath Y (radialSolution fun t => rate he u q (γ t))) = 0 := rfl
  simp only [h1, linearisedFlow, tangentTimeDeriv, hessian, BlownUp.move, Pi.zero_apply,
    Prod.fst_zero, Prod.snd_zero, smul_zero, mul_zero, add_zero, deriv_const]
  exact Prod.ext (add_zero 0) (Prod.ext (add_zero 0) (add_zero 0))

/-- **The dimension if a normal variation decays.** -/
theorem hasDimension_add_one_iff {n : ℕ} :
    HasDimension he u q γ (n + 1) ↔ HasReducibleDimension he u q γ n := by
  set E := radialSolution fun t => rate he u q (γ t) with hE
  set G := gaugePaths he u γ
  have h1 := h.normalPath_mem_decayingSolutions hc hc' hL hl hL' hl'
  have h2 : solutionSpace he u q univ γ = solutionSpace he u q boundaryVariations γ ⊔
      Submodule.span ℝ {G.mkQ (normalPath Y E)} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (Submodule.span_mono (image_mono
      fun v hv => ⟨mem_univ v, hv.2⟩)) ?_)
    · rintro _ ⟨v, ⟨-, hd, hv0⟩, rfl⟩
      obtain ⟨h3, h4⟩ := (h.linearisedFlow_eq_zero_iff hd.1).1 hv0
      have h5 : v = boundaryPart v + (v 0).2.1 • normalPath Y E := by
        nth_rw 1 [← boundaryPart_add_normalPath v]
        refine congrArg (boundaryPart v + ·) (funext fun t => ?_)
        simp [normalPath, eq_mul_radialSolution h.contDiff_rate.continuous h4 t, hE]
      rw [h5, map_add, map_smul]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, ⟨fun t => rfl, (isDecaying_iff.1 hd).1,
        h3⟩, rfl⟩) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
  have h3 : G.mkQ (normalPath Y E) ∉ solutionSpace he u q boundaryVariations γ := by
    let f : (ℝ → Tangent Y) →ₗ[ℝ] ℝ :=
      LinearMap.fst ℝ ℝ (Y → ℍ[ℝ]) ∘ₗ LinearMap.snd ℝ (Y → Fin 3 → ℝ) _ ∘ₗ LinearMap.proj 0
    have hf : G ≤ LinearMap.ker f := fun v ⟨g, _, hv⟩ => by
      rw [LinearMap.mem_ker]
      exact congrArg (fun w : Tangent Y => w.2.1) (hv 0)
    have h4 : solutionSpace he u q boundaryVariations γ ≤ LinearMap.ker (G.liftQ f hf) := by
      rw [solutionSpace, Submodule.span_le]
      rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
      exact hv 0
    intro h
    have h5 : E 0 = 0 := h4 h
    simp [hE] at h5
  rw [HasDimension, HasReducibleDimension, hasDimensionWithin_iff, hasDimensionWithin_iff, h2]
  exact finite_and_finrank_sup_span_singleton h3

end IsSplitAlong

end MonopoleFloer
