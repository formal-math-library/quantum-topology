/-
Small splicing widths are fine, locally uniformly in the diagram and in the system of tails.
-/
import Canon.Lemmas.RibbonGraph.Tail.FineWidth
import Canon.Lemmas.RibbonGraph.Tail.Follow
import Canon.Lemmas.RibbonGraph.Tail.Junction

/-!
# Small splicing widths are fine for moving diagrams

Let a ribbon diagram with a separated system of tails move with a parameter: the ribbons, their
framings, the continuations of the legs, their framings and lengths, and the two partial
derivatives of the charts at the legs are functions of the parameter that are continuous at a
parameter `x₀`, where they are the data of the diagram. Then one window and all small splicing
widths are fine for every system of tails of every diagram with the same graph whose data are
the values of these functions at a parameter near `x₀`
(`RibbonGraphB.Diagram.TailSystem.eventually_isFine_of_continuousAt`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The determinant of three vectors that depend continuously on a point is continuous. -/
theorem continuousAt_det3 {Z : Type*} [TopologicalSpace Z] {a b c : Z → ℝ × ℝ × ℝ} {z : Z}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) (hc : ContinuousAt c z) :
    ContinuousAt (fun z => det3 (a z) (b z) (c z)) z := by
  have h : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      det3 p.1 p.2.1 p.2.2 := by
    unfold det3
    fun_prop
  exact h.continuousAt.comp (ha.prodMk (hb.prodMk hc))

/-- The vector product of two vectors that depend continuously on a point is continuous. -/
theorem continuousAt_cross3 {Z : Type*} [TopologicalSpace Z] {a b : Z → ℝ × ℝ × ℝ} {z : Z}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) :
    ContinuousAt (fun z => cross3 (a z) (b z)) z := by
  have h : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => cross3 p.1 p.2 := by
    unfold cross3
    fun_prop
  exact h.continuousAt.comp (ha.prodMk hb)

/-- A family of curves that is continuous in the parameter and the time at an end of the
curves is continuous at the time `0` after the end. -/
theorem continuousAt_comp_level {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {f : X → ℝ → E} {x₀ : X} (b : Bool)
    (h : ContinuousAt (fun z : X × ℝ => f z.1 z.2) (x₀, level b)) :
    ContinuousAt (fun z : X × ℝ => f z.1 (level b + outward b * z.2)) (x₀, 0) := by
  have h1 : ContinuousAt (fun z : X × ℝ => (z.1, level b + outward b * z.2)) (x₀, (0 : ℝ)) := by
    fun_prop
  exact ContinuousAt.comp_of_eq (g := fun z : X × ℝ => f z.1 z.2) h h1 (by simp)

/-- The velocity of a curve in the time after an end. -/
theorem deriv_comp_level {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (b : Bool) (t : ℝ) :
    deriv (fun t => f (level b + outward b * t)) t =
      outward b • deriv f (level b + outward b * t) := by
  have h := deriv_comp_mul_left (outward b) (fun s => f (level b + s)) t
  rw [deriv_comp_const_add] at h
  exact h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- At the end of the ribbon of a leg, the ribbon and the continuation of the leg cross the
base of the coupon with one positive speed. -/
theorem legForm_deriv_zero (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    0 < τ.legForm ℓ (deriv (D.legPath ℓ) 0) ∧
      τ.legForm ℓ (deriv (τ.cont ℓ) 0) = τ.legForm ℓ (deriv (D.legPath ℓ) 0) := by
  obtain ⟨hsp, a, ha⟩ := τ.legSpeed_spec ℓ
  have hdet := τ.det3_legNormal_pos ℓ
  have hc0 := (τ.hasDerivAt_cont_zero ℓ).deriv
  have hg0 := (D.hasDerivAt_legPath ℓ 0).deriv
  rw [mul_zero, add_zero, ha] at hg0
  have ho := outward_mul_self ℓ.top
  rw [hg0, hc0, τ.legForm_apply, τ.legForm_apply]
  generalize fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0) = K₁ at hdet ⊢
  generalize fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1) = K₂ at hdet ⊢
  generalize τ.legNormal ℓ = N at hdet ⊢
  have e1 : det3 K₁ (a • K₁ + (-outward ℓ.top * τ.legSpeed ℓ) • K₂) N =
      -outward ℓ.top * τ.legSpeed ℓ * det3 K₁ K₂ N := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have e2 : det3 K₁ ((-outward ℓ.top * τ.legSpeed ℓ) • K₂) N =
      -outward ℓ.top * τ.legSpeed ℓ * det3 K₁ K₂ N := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e1, e2]
  refine ⟨?_, rfl⟩
  have e3 : -outward ℓ.top * (-outward ℓ.top * τ.legSpeed ℓ * det3 K₁ K₂ N) =
      outward ℓ.top * outward ℓ.top * (τ.legSpeed ℓ * det3 K₁ K₂ N) := by ring
  rw [e3, ho, one_mul]
  exact mul_pos hsp hdet

/-- At the end of the ribbon of a leg, the velocities of the ribbon and of the continuation of
the leg are tangent to the coupon. -/
theorem det3_deriv_zero (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (deriv (D.legPath ℓ) 0) = 0 ∧
      det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (deriv (τ.cont ℓ) 0) = 0 := by
  obtain ⟨-, a, ha⟩ := τ.legSpeed_spec ℓ
  have hc0 := (τ.hasDerivAt_cont_zero ℓ).deriv
  have hg0 := (D.hasDerivAt_legPath ℓ 0).deriv
  rw [mul_zero, add_zero, ha] at hg0
  rw [hg0, hc0]
  generalize fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0) = K₁
  generalize fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1) = K₂
  constructor
  · simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- At the end of the ribbon of a leg, the framings of the ribbon and of the continuation of
the leg point to the front of the coupon. -/
theorem det3_frame_zero_pos (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    0 < det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (D.legFramePath ℓ 0) ∧
      0 < det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.contFrame ℓ 0) := by
  constructor
  · rw [legFramePath, mul_zero, add_zero, τ.fderiv_chart_legBase]
    exact (D.isLegAt_leg ℓ).2.2
  · rw [τ.contFrame_zero]
    exact τ.det3_legNormal_pos ℓ

variable {X : Type*} [TopologicalSpace X]

/-- **Small splicing widths are fine for a moving diagram.** Let `τ` be a separated system of
tails of a diagram `D`, and let the ribbons `γ`, their framings `ν`, the continuations `c` of
the legs, their framings `cF` and lengths `ld`, and the two partial derivatives `K₁`, `K₂` of
the charts at the legs be functions of a parameter that are the data of `D` and `τ` at the
parameter `x₀` and are continuous there: the ribbons, their velocities and framings jointly
with the time at the times of `[0, 1]`, the continuations jointly with the time, and their
velocities and framings jointly with the time at the time `0`. Then there is a window `η` such
that for all parameters `x` near `x₀` and all small splicing widths `δ`, the width `δ` is fine
with the window `η` for every system of tails of every diagram with the graph of `D` whose data
are the values of these functions at `x`. -/
theorem eventually_isFine_of_continuousAt (τ : D.TailSystem) (hsep : τ.IsSeparated) (x₀ : X)
    (γ ν : Fin D.graph.ribbons → X → ℝ → ℝ × ℝ × ℝ)
    (c cF : D.graph.Leg → X → ℝ → ℝ × ℝ × ℝ) (ld : D.graph.Leg → X → ℝ)
    (K₁ K₂ : D.graph.Leg → X → ℝ × ℝ × ℝ)
    (hγ₀ : ∀ r, γ r x₀ = D.strand r) (hν₀ : ∀ r, ν r x₀ = D.framing r)
    (hc₀ : ∀ ℓ, c ℓ x₀ = τ.cont ℓ) (hcF₀ : ∀ ℓ, cF ℓ x₀ = τ.contFrame ℓ)
    (hld₀ : ∀ ℓ, ld ℓ x₀ = τ.lead ℓ)
    (hK₁₀ : ∀ ℓ, K₁ ℓ x₀ = fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
    (hK₂₀ : ∀ ℓ, K₂ ℓ x₀ = fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1))
    (hγ : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (fun z : X × ℝ => γ r z.1 z.2) (x₀, u))
    (hγ' : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1,
      ContinuousAt (fun z : X × ℝ => deriv (γ r z.1) z.2) (x₀, u))
    (hν : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (fun z : X × ℝ => ν r z.1 z.2) (x₀, u))
    (hc : ∀ ℓ t, ContinuousAt (fun z : X × ℝ => c ℓ z.1 z.2) (x₀, t))
    (hc' : ∀ ℓ, ContinuousAt (fun z : X × ℝ => deriv (c ℓ z.1) z.2) (x₀, 0))
    (hcF : ∀ ℓ, ContinuousAt (fun z : X × ℝ => cF ℓ z.1 z.2) (x₀, 0))
    (hld : ∀ ℓ, ContinuousAt (ld ℓ) x₀)
    (hK₁ : ∀ ℓ, ContinuousAt (K₁ ℓ) x₀) (hK₂ : ∀ ℓ, ContinuousAt (K₂ ℓ) x₀) :
    ∃ η > 0, ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ {A' B' : Boundary C} (D' : Diagram A' B')
      (e : D'.graph = D.graph) (τ' : D'.TailSystem),
      (∀ r, D'.strand (Fin.cast (congrArg ribbons e.symm) r) = γ r z.1) →
      (∀ r, D'.framing (Fin.cast (congrArg ribbons e.symm) r) = ν r z.1) →
      (∀ ℓ, τ'.cont (ℓ.cast e.symm) = c ℓ z.1) →
      (∀ ℓ, τ'.contFrame (ℓ.cast e.symm) = cF ℓ z.1) →
      (∀ ℓ, τ'.lead (ℓ.cast e.symm) = ld ℓ z.1) →
      (∀ ℓ, fderiv ℝ (τ' (ℓ.cast e.symm).coupon).chart (D'.legBase (ℓ.cast e.symm)) (1, 0) =
        K₁ ℓ z.1) →
      (∀ ℓ, fderiv ℝ (τ' (ℓ.cast e.symm).coupon).chart (D'.legBase (ℓ.cast e.symm)) (0, 1) =
        K₂ ℓ z.1) →
      τ'.IsFine z.2 η := by
  classical
  -- the ribbons of the legs and their framings in the time after the ribbon has reached the
  -- coupon, and the two forms
  obtain ⟨g, hg⟩ : ∃ g : D.graph.Leg → X → ℝ → ℝ × ℝ × ℝ, ∀ ℓ x, g ℓ x = fun t =>
      γ (D.graph.legEnd ℓ).1 x (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨gF, hgF⟩ : ∃ gF : D.graph.Leg → X → ℝ → ℝ × ℝ × ℝ, ∀ ℓ x, gF ℓ x = fun t =>
      ν (D.graph.legEnd ℓ).1 x (level (D.graph.legEnd ℓ).2 + outward (D.graph.legEnd ℓ).2 * t) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : D.graph.Leg → X → (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ ℓ x,
      (φ ℓ x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) =
        (-outward ℓ.top) • det3Mid (K₁ ℓ x) (cross3 (K₁ ℓ x) (K₂ ℓ x)) :=
    ⟨fun ℓ x => LinearMap.toContinuousLinearMap
      ((-outward ℓ.top) • det3Mid (K₁ ℓ x) (cross3 (K₁ ℓ x) (K₂ ℓ x))), fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.graph.Leg → X → (ℝ × ℝ × ℝ) →L[ℝ] ℝ, ∀ ℓ x,
      (ψ ℓ x : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ) = det3Last (K₁ ℓ x) (K₂ ℓ x) :=
    ⟨fun ℓ x => LinearMap.toContinuousLinearMap (det3Last (K₁ ℓ x) (K₂ ℓ x)), fun _ _ => rfl⟩
  have hφ' : ∀ ℓ x w, φ ℓ x w =
      -outward ℓ.top * det3 (K₁ ℓ x) w (cross3 (K₁ ℓ x) (K₂ ℓ x)) := fun ℓ x w =>
    congrArg (fun f : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ => f w) (hφ ℓ x)
  have hψ' : ∀ ℓ x w, ψ ℓ x w = det3 (K₁ ℓ x) (K₂ ℓ x) w := fun ℓ x w =>
    congrArg (fun f : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ => f w) (hψ ℓ x)
  -- at `x₀` they are the data of the diagram
  have hg₀ : ∀ ℓ, g ℓ x₀ = D.legPath ℓ := fun ℓ => by
    rw [hg, hγ₀]
    rfl
  have hgF₀ : ∀ ℓ, gF ℓ x₀ = D.legFramePath ℓ := fun ℓ => by
    rw [hgF, hν₀]
    rfl
  have hφ₀ : ∀ ℓ w, φ ℓ x₀ w = τ.legForm ℓ w := fun ℓ w => by
    rw [hφ', hK₁₀, hK₂₀, τ.legForm_apply]
    rfl
  have hψ₀ : ∀ ℓ w, ψ ℓ x₀ w = det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
      (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) w := fun ℓ w => by
    rw [hψ', hK₁₀, hK₂₀]
  have hp : ∀ ℓ, g ℓ x₀ 0 = D.legPath ℓ 0 := fun ℓ => by rw [hg₀]
  have hcp : ∀ ℓ, c ℓ x₀ 0 = D.legPath ℓ 0 := fun ℓ => by
    rw [hc₀, D.legPath_zero, τ.cont_zero]
  -- continuity at `(x₀, 0)`
  have hgc : ∀ ℓ, ContinuousAt (fun z : X × ℝ => g ℓ z.1 z.2) (x₀, 0) := fun ℓ => by
    simp only [hg]
    exact continuousAt_comp_level _ (hγ _ _ (level_mem_Icc _))
  have hgFc : ∀ ℓ, ContinuousAt (fun z : X × ℝ => gF ℓ z.1 z.2) (x₀, 0) := fun ℓ => by
    simp only [hgF]
    exact continuousAt_comp_level _ (hν _ _ (level_mem_Icc _))
  have hg'c : ∀ ℓ, ContinuousAt (fun z : X × ℝ => deriv (g ℓ z.1) z.2) (x₀, 0) := fun ℓ => by
    simp only [hg, deriv_comp_level]
    exact (continuousAt_comp_level (f := fun x u => deriv (γ (D.graph.legEnd ℓ).1 x) u) _
      (hγ' _ _ (level_mem_Icc _))).const_smul (outward (D.graph.legEnd ℓ).2)
  have hK₁c : ∀ ℓ, ContinuousAt (fun z : X × ℝ => K₁ ℓ z.1) (x₀, 0) := fun ℓ => (hK₁ ℓ).fst'
  have hK₂c : ∀ ℓ, ContinuousAt (fun z : X × ℝ => K₂ ℓ z.1) (x₀, 0) := fun ℓ => (hK₂ ℓ).fst'
  have hNc : ∀ ℓ, ContinuousAt (fun z : X × ℝ => cross3 (K₁ ℓ z.1) (K₂ ℓ z.1)) (x₀, 0) :=
    fun ℓ => continuousAt_cross3 (hK₁c ℓ) (hK₂c ℓ)
  have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  -- near the bases of the coupons
  have hlocal : ∀ ℓ : D.graph.Leg, ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
      ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ),
        Differentiable ℝ (g ℓ z.1) → Differentiable ℝ (c ℓ z.1) → g ℓ z.1 0 = c ℓ z.1 0 →
          (∀ t ∈ Icc (-η) η, 0 < φ ℓ z.1 (deriv (spliced z.2 (g ℓ z.1) (c ℓ z.1)) t)) ∧
          (∀ t ∈ Icc 0 (2 * z.2), ∀ r, ∀ u ∈ Icc (0 : ℝ) 1,
            γ r z.1 u = spliced z.2 (g ℓ z.1) (c ℓ z.1) t →
              r = (D.graph.legEnd ℓ).1 ∧ |u - level (D.graph.legEnd ℓ).2| ≤ η) ∧
          (∀ t ∈ Icc 0 (2 * z.2), LinearIndependent ℝ
            ![deriv (spliced z.2 (g ℓ z.1) (c ℓ z.1)) t,
              spliced z.2 (gF ℓ z.1) (cF ℓ z.1) t]) ∧
          ∀ t ∈ Icc 0 (2 * z.2), spliced z.2 (g ℓ z.1) (c ℓ z.1) t ∈ openCube := by
    intro ℓ
    obtain ⟨hv1, hv2⟩ := τ.legForm_deriv_zero ℓ
    obtain ⟨hv3, hv4⟩ := τ.det3_deriv_zero ℓ
    obtain ⟨hv5, hv6⟩ := τ.det3_frame_zero_pos ℓ
    refine eventually_spliced_local (S := γ) (g := g ℓ) (c := c ℓ) (gF := gF ℓ) (cF := cF ℓ)
      (φ := φ ℓ) (ψ := ψ ℓ) (r₀ := (D.graph.legEnd ℓ).1) (u₀ := level (D.graph.legEnd ℓ).2)
      (U := openCube) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hgc ℓ) (hc ℓ 0) ?_ hγ ?_
      hopen ?_
    · simp only [hφ']
      exact continuousAt_const.mul (continuousAt_det3 (hK₁c ℓ) (hg'c ℓ) (hNc ℓ))
    · simp only [hφ']
      exact continuousAt_const.mul (continuousAt_det3 (hK₁c ℓ) (hc' ℓ) (hNc ℓ))
    · simp only [hψ']
      exact continuousAt_det3 (hK₁c ℓ) (hK₂c ℓ) (hg'c ℓ)
    · simp only [hψ']
      exact continuousAt_det3 (hK₁c ℓ) (hK₂c ℓ) (hc' ℓ)
    · simp only [hψ']
      exact continuousAt_det3 (hK₁c ℓ) (hK₂c ℓ) (hgFc ℓ)
    · simp only [hψ']
      exact continuousAt_det3 (hK₁c ℓ) (hK₂c ℓ) (hcF ℓ)
    · simp only [hφ']
      exact continuousAt_const.mul (continuousAt_det3 (hK₁c ℓ) (hgFc ℓ) (hNc ℓ))
    · simp only [hφ']
      exact continuousAt_const.mul (continuousAt_det3 (hK₁c ℓ) (hcF ℓ) (hNc ℓ))
    · rw [hφ₀, hg₀]
      exact hv1
    · rw [hφ₀, hφ₀, hg₀, hc₀]
      exact hv2
    · rw [hψ₀, hg₀]
      exact hv3
    · rw [hψ₀, hc₀]
      exact hv4
    · rw [hψ₀, hgF₀]
      exact hv5
    · rw [hψ₀, hcF₀]
      exact hv6
    · rw [hcp, hp]
    · intro r u hu he
      rw [hγ₀, hp, D.legPath_zero] at he
      obtain ⟨h1, h2⟩ := D.strand_injective r _ u _ hu (level_mem_Icc _) he
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | ⟨ha, -⟩
      · exact h2
      · rw [h1, D.graph.annular_legEnd ℓ] at ha
        exact absurd ha Bool.false_ne_true
    · rw [hp]
      exact D.legPath_zero_mem_openCube ℓ
  -- the arc of the splice of a leg misses the spliced curves of the other legs
  have hother : ∀ ℓ ℓ', ℓ ≠ ℓ' → ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * z.2),
      ∀ t' ∈ Icc 0 (ld ℓ' z.1),
        spliced z.2 (g ℓ' z.1) (c ℓ' z.1) t' ≠ spliced z.2 (g ℓ z.1) (c ℓ z.1) t := by
    intro ℓ ℓ' hne
    have hpp : D.legPath ℓ 0 ≠ D.legPath ℓ' 0 := by
      rw [D.legPath_zero, D.legPath_zero]
      intro h
      obtain ⟨h1, h2⟩ := D.strand_injective _ _ _ _ (level_mem_Icc _) (level_mem_Icc _) h
      rcases h2 with h2 | ⟨ha, -⟩
      · exact hne (D.graph.legEnd_injective (Prod.ext h1 (level_injective h2)))
      · rw [D.graph.annular_legEnd ℓ] at ha
        exact Bool.false_ne_true ha
    have hd : 0 < dist (D.legPath ℓ 0) (D.legPath ℓ' 0) := dist_pos.2 hpp
    have hmiss : ∀ t' ∈ Icc 0 (ld ℓ' x₀), c ℓ' x₀ t' ≠ D.legPath ℓ 0 := by
      intro t' ht' he
      rw [hld₀] at ht'
      rw [hc₀] at he
      rcases eq_or_lt_of_le ht'.1 with h0 | h0
      · rw [← h0, τ.cont_zero, ← D.legPath_zero] at he
        exact hpp he.symm
      · exact τ.cont_ne_strand hsep ℓ' ⟨h0, ht'.2⟩ _ (level_mem_Icc _)
          (he.trans (D.legPath_zero ℓ))
    obtain ⟨ε, hε, hev⟩ := eventually_forall_le_dist (c := c ℓ') (L := ld ℓ') (a := 0)
      (fun t _ => hc ℓ' t) (hld ℓ') hmiss
    obtain ⟨η₂, hη₂, h2⟩ := eventually_dist_spliced_lt (hgc ℓ) (hc ℓ 0) (hp ℓ) (hcp ℓ)
      (lt_min hε (half_pos hd))
    obtain ⟨η₃, hη₃, h3⟩ := eventually_dist_spliced_lt (hgc ℓ') (hc ℓ' 0) (hp ℓ') (hcp ℓ')
      (half_pos hd)
    have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (min η₂ η₃ / 2) :=
      Ioc_mem_nhdsGT (half_pos (lt_min hη₂ hη₃))
    filter_upwards [(hev.and (h2.and h3)).prod_inl _, hδ.prod_inr _]
      with z hz hzδ t ht t' ht' he
    obtain ⟨hz1, hz2, hz3⟩ := hz
    have hδ0 : 0 < z.2 := hzδ.1
    have hA := hz2 z.2 t (by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2, hzδ.2, min_le_left η₂ η₃])
    rcases le_or_gt t' (2 * z.2) with hle | hgt
    · have hB := hz3 z.2 t' (by
        rw [abs_of_nonneg ht'.1]
        linarith [hzδ.2, min_le_right η₂ η₃])
      rw [he] at hB
      have htri := dist_triangle_left (D.legPath ℓ 0) (D.legPath ℓ' 0)
        (spliced z.2 (g ℓ z.1) (c ℓ z.1) t)
      linarith [min_le_right ε (dist (D.legPath ℓ 0) (D.legPath ℓ' 0) / 2)]
    · rw [spliced_of_ge hδ0 _ _ hgt.le] at he
      have h4 := hz1 t' ht'
      rw [he] at h4
      linarith [min_le_left ε (dist (D.legPath ℓ 0) (D.legPath ℓ' 0) / 2)]
  -- the arc of the splice of a leg misses the continuation of the leg after the window
  have hself : ∀ ℓ, ∀ η, 0 < η → ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * z.2),
      ∀ t' ∈ Icc η (ld ℓ z.1),
        spliced z.2 (g ℓ z.1) (c ℓ z.1) t' ≠ spliced z.2 (g ℓ z.1) (c ℓ z.1) t := by
    intro ℓ η hη
    have hmiss : ∀ t' ∈ Icc η (ld ℓ x₀), c ℓ x₀ t' ≠ D.legPath ℓ 0 := by
      intro t' ht' he
      rw [hld₀] at ht'
      rw [hc₀] at he
      exact τ.cont_ne_strand hsep ℓ ⟨lt_of_lt_of_le hη ht'.1, ht'.2⟩ _ (level_mem_Icc _)
        (he.trans (D.legPath_zero ℓ))
    obtain ⟨ε, hε, hev⟩ := eventually_forall_le_dist (c := c ℓ) (L := ld ℓ) (a := η)
      (fun t _ => hc ℓ t) (hld ℓ) hmiss
    obtain ⟨η₂, hη₂, h2⟩ := eventually_dist_spliced_lt (hgc ℓ) (hc ℓ 0) (hp ℓ) (hcp ℓ) hε
    have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (min η η₂ / 2) :=
      Ioc_mem_nhdsGT (half_pos (lt_min hη hη₂))
    filter_upwards [(hev.and h2).prod_inl _, hδ.prod_inr _] with z hz hzδ t ht t' ht' he
    obtain ⟨hz1, hz2⟩ := hz
    rw [spliced_of_ge hzδ.1 _ _ (by linarith [hzδ.2, min_le_left η η₂, ht'.1])] at he
    have hA := hz2 z.2 t (by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2, hzδ.2, min_le_right η η₂])
    have h4 := hz1 t' ht'
    rw [he] at h4
    linarith
  -- one window for all legs
  choose η₀ hη₀ hloc using hlocal
  obtain ⟨η, hη, hη1, hηle, hηlead⟩ :
      ∃ η > 0, η ≤ 1 ∧ (∀ ℓ, η ≤ η₀ ℓ) ∧ ∀ ℓ, η < τ.lead ℓ := by
    rcases isEmpty_or_nonempty D.graph.Leg with hE | hN
    · exact ⟨1, one_pos, le_rfl, fun ℓ => isEmptyElim ℓ, fun ℓ => isEmptyElim ℓ⟩
    · obtain ⟨ℓ₁, hℓ₁⟩ := Finite.exists_min η₀
      obtain ⟨ℓ₂, hℓ₂⟩ := Finite.exists_min fun ℓ => τ.lead ℓ
      refine ⟨min (min (η₀ ℓ₁) (τ.lead ℓ₂ / 2)) 1,
        lt_min (lt_min (hη₀ ℓ₁) (half_pos (τ.lead_pos ℓ₂))) one_pos, min_le_right _ _,
        fun ℓ => ?_, fun ℓ => ?_⟩
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hℓ₁ ℓ)
      · have h1 := hℓ₂ ℓ
        have h2 := (min_le_left (min (η₀ ℓ₁) (τ.lead ℓ₂ / 2)) 1).trans (min_le_right _ _)
        linarith [τ.lead_pos ℓ₂]
  refine ⟨η, hη, ?_⟩
  have hpos : ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), z.2 ∈ Ioc 0 (η / 3) :=
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 (η / 3) from
      Ioc_mem_nhdsGT (by positivity)).prod_inr _
  have hlead : ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ ℓ, η ≤ ld ℓ z.1 := by
    have h : ∀ᶠ x in 𝓝 x₀, ∀ ℓ, η ≤ ld ℓ x := eventually_all.2 fun ℓ =>
      ((hld ℓ).tendsto.eventually_const_lt (by rw [hld₀]; exact hηlead ℓ)).mono
        fun x hx => hx.le
    exact h.prod_inl _
  have hall_local := eventually_all.2 fun ℓ => hloc ℓ η hη (hηle ℓ)
  have hall_other : ∀ᶠ z in 𝓝 x₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ ℓ ℓ', ℓ ≠ ℓ' → ∀ t ∈ Icc 0 (2 * z.2),
      ∀ t' ∈ Icc 0 (ld ℓ' z.1),
        spliced z.2 (g ℓ' z.1) (c ℓ' z.1) t' ≠ spliced z.2 (g ℓ z.1) (c ℓ z.1) t := by
    rw [eventually_all]
    intro ℓ
    rw [eventually_all]
    intro ℓ'
    by_cases h : ℓ = ℓ'
    · exact Eventually.of_forall fun z hne => absurd h hne
    · exact (hother ℓ ℓ' h).mono fun z hz _ => hz
  have hall_self := eventually_all.2 fun ℓ => hself ℓ η hη
  filter_upwards [hpos, hlead, hall_local, hall_other, hall_self]
    with z hz hzld hzl hzo hzs A' B' D' e τ' hst hfr hcont hcontF hlead' hK1 hK2
  -- the data of the diagram `D'`
  have hgid : ∀ ℓ, D'.legPath (ℓ.cast e.symm) = g ℓ z.1 := by
    intro ℓ
    funext t
    rw [hg, legPath, legEnd_cast e.symm ℓ, hst]
  have hgFid : ∀ ℓ, D'.legFramePath (ℓ.cast e.symm) = gF ℓ z.1 := by
    intro ℓ
    funext t
    rw [hgF, legFramePath, legEnd_cast e.symm ℓ, hfr]
  have hsp : ∀ ℓ, τ'.splice z.2 (ℓ.cast e.symm) = spliced z.2 (g ℓ z.1) (c ℓ z.1) := by
    intro ℓ
    funext t
    rw [splice, hgid, hcont]
    rfl
  have hspF : ∀ ℓ, τ'.spliceFrame z.2 (ℓ.cast e.symm) =
      spliced z.2 (gF ℓ z.1) (cF ℓ z.1) := by
    intro ℓ
    funext t
    rw [spliceFrame, hgFid, hcontF]
    rfl
  have hform : ∀ ℓ w, τ'.legForm (ℓ.cast e.symm) w = φ ℓ z.1 w := by
    intro ℓ w
    rw [hφ', τ'.legForm_apply, legNormal, chartNormal, hK1, hK2]
    rfl
  have hgD : ∀ ℓ, Differentiable ℝ (g ℓ z.1) := fun ℓ => by
    rw [← hgid]
    exact (D'.contDiff_legPath _).differentiable (by simp)
  have hcD : ∀ ℓ, Differentiable ℝ (c ℓ z.1) := fun ℓ => by
    rw [← hcont]
    exact (τ'.contDiff_cont _).differentiable (by simp)
  have h00 : ∀ ℓ, g ℓ z.1 0 = c ℓ z.1 0 := fun ℓ => by
    rw [← hgid, ← hcont, D'.legPath_zero, τ'.cont_zero]
  have hsurj : ∀ ℓ' : D'.graph.Leg, ∃ ℓ : D.graph.Leg, ℓ.cast e.symm = ℓ' :=
    fun ℓ' => ⟨ℓ'.cast e, Leg.cast_cast e ℓ'⟩
  have hrsurj : ∀ r' : Fin D'.graph.ribbons, ∃ r, Fin.cast (congrArg ribbons e.symm) r = r' :=
    fun r' => ⟨Fin.cast (congrArg ribbons e) r', rfl⟩
  exact
    { pos := hz.1
      lt := by linarith [hz.2]
      le_one := hη1
      le_lead := fun ℓ' => by
        obtain ⟨ℓ, rfl⟩ := hsurj ℓ'
        rw [hlead']
        exact hzld ℓ
      mono := fun ℓ' t ht => by
        obtain ⟨ℓ, rfl⟩ := hsurj ℓ'
        rw [hform, hsp]
        exact (hzl ℓ (hgD ℓ) (hcD ℓ) (h00 ℓ)).1 t ht
      strand := fun ℓ' t ht r' u hu he => by
        obtain ⟨ℓ, rfl⟩ := hsurj ℓ'
        obtain ⟨r, rfl⟩ := hrsurj r'
        rw [hst, hsp] at he
        obtain ⟨h1, h2⟩ := (hzl ℓ (hgD ℓ) (hcD ℓ) (h00 ℓ)).2.1 t ht r u hu he
        rw [legEnd_cast e.symm ℓ]
        exact ⟨congrArg _ h1, h2⟩
      other := fun ℓ₁' ℓ₂' hne t ht t' ht' => by
        obtain ⟨ℓ₁, rfl⟩ := hsurj ℓ₁'
        obtain ⟨ℓ₂, rfl⟩ := hsurj ℓ₂'
        rw [hsp, hsp]
        rw [hlead'] at ht'
        exact hzo ℓ₁ ℓ₂ (fun h => hne (congrArg _ h)) t ht t' ht'
      self := fun ℓ' t ht t' ht' => by
        obtain ⟨ℓ, rfl⟩ := hsurj ℓ'
        rw [hsp]
        rw [hlead'] at ht'
        exact hzs ℓ t ht t' ht'
      frame := fun ℓ' t ht => by
        obtain ⟨ℓ, rfl⟩ := hsurj ℓ'
        rw [hsp, hspF]
        exact (hzl ℓ (hgD ℓ) (hcD ℓ) (h00 ℓ)).2.2.1 t ht
      mem := fun ℓ' t ht => by
        obtain ⟨ℓ, rfl⟩ := hsurj ℓ'
        rw [hsp]
        exact (hzl ℓ (hgD ℓ) (hcD ℓ) (h00 ℓ)).2.2.2 t ht }

end TailSystem

end Diagram

end RibbonGraphB

end
