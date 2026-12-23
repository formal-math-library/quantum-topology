/-
Sides of a hyperplane and local degree.
-/
import Canon.Lemmas.Topology.LocalDegreeNormed
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Sides of a hyperplane and local degree

For a map of local degree one that respects a hyperplane, the derivative along the hyperplane
decides whether the two sides are exchanged. For an injective map of a closed half plane, the
derivative along the boundary line decides the sign of the Jacobian at nearby interior points.
Neither statement asks for differentiability across the hyperplane.

* `IsOrientationPreservingAt.of_segment`: the local degree is invariant under straight homotopies.
* `IsOrientationPreservingAt.of_injOn`: the local degree of an injective map is locally constant.
* `IsOrientationPreservingAt.eventually_side`: sides of a hyperplane and the determinant.
* `HalfPlane.eventually_det_mul_pos`: boundary derivative and interior Jacobian of a half plane.
-/

open Metric Set Filter Topology

namespace IsOrientationPreservingAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If no segment from `g y - g x` to `f y - f x` passes through the origin, then `f` preserves
orientation at `x` with `g`. -/
theorem of_segment {g f : E → E} {x : E} (hg : IsOrientationPreservingAt g x) {ε : ℝ}
    (hε : 0 < ε) (hgc : ContinuousOn g (ball x ε)) (hfc : ContinuousOn f (ball x ε))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ε \ {x},
      (1 - t) • (g y - g x) + t • (f y - f x) ≠ 0) :
    IsOrientationPreservingAt f x := by
  obtain ⟨-, ε₁, hε₁, φ₁, ψ₁, hφ₁, hψ₁, h₁⟩ := hg
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, h₂⟩ := exists_homotopic_of_le hφ₁ hψ₁ h₁ (min_le_left ε₁ ε)
  have hsub : ball x (min ε₁ ε) \ {x} ⊆ ball x ε \ {x} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))
  obtain ⟨φ₃, ψ₃, hφ₃, hψ₃, h₃⟩ := NonvanishingHomotopy.exists_homotopic_of_segment
    (S := ball x (min ε₁ ε) \ {x}) (f₀ := fun y => g y - g x) (f₁ := fun y => f y - f x)
    (((hgc.mono sdiff_subset).mono hsub).sub continuousOn_const)
    (((hfc.mono sdiff_subset).mono hsub).sub continuousOn_const)
    (fun t ht y hy => hne t ht y (hsub hy))
  have heq : φ₃ = φ₂ := by
    ext y
    rw [hφ₃, hφ₂]
  exact ⟨hfc.continuousAt (ball_mem_nhds x hε), min ε₁ ε, lt_min hε₁ hε, ψ₃, ψ₂, hψ₃, hψ₂,
    h₃.symm.trans (heq ▸ h₂)⟩

/-- An injective continuous map that preserves orientation at a point preserves it at the nearby
points. -/
theorem of_injOn {g : E → E} {a q : E} {δ : ℝ} (hg : IsOrientationPreservingAt g a)
    (hc : ContinuousOn g (ball a (2 * δ))) (hi : InjOn g (ball a (2 * δ))) (hq : q ∈ ball a δ) :
    IsOrientationPreservingAt g q := by
  have hδ : 0 < δ := pos_of_mem_ball hq
  rw [isOrientationPreservingAt_iff_zero] at hg ⊢
  obtain ⟨-, ε₁, hε₁, φ₁, ψ₁, hφ₁, hψ₁, h₁⟩ := hg
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, h₂⟩ :=
    exists_homotopic_of_le (g := fun v => g (a + v) - g a) hφ₁ hψ₁ h₁ (min_le_left ε₁ δ)
  let c : ℝ → E := fun t => a + (1 - t) • (q - a)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : E, ‖v‖ < δ → c t + v ∈ ball a (2 * δ) := by
    intro t ht v hv
    rw [mem_ball, dist_eq_norm, show c t + v - a = (1 - t) • (q - a) + v by simp [c]; abel]
    rw [mem_ball, dist_eq_norm] at hq
    calc ‖(1 - t) • (q - a) + v‖ ≤ ‖(1 - t) • (q - a)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖q - a‖ + ‖v‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
      _ < 2 * δ := by linarith
  have hball : ∀ v ∈ ball (0 : E) (min ε₁ δ) \ {0}, ‖v‖ < δ := fun v hv =>
    (mem_ball_zero_iff.1 hv.1).trans_le (min_le_right _ _)
  obtain ⟨φ₃, ψ₃, hφ₃, hψ₃, h₃⟩ := NonvanishingHomotopy.exists_homotopic
    (S := ball (0 : E) (min ε₁ δ) \ {0}) (f₀ := fun v => g (q + v) - g (q + 0))
    (f₁ := fun v => g (a + v) - g (a + 0)) (fun t v => g (c t + v) - g (c t))
    ((hc.comp (by fun_prop) fun p hp => hmem p.1 hp.1 p.2 (hball p.2 hp.2)).sub
      (hc.comp (by fun_prop) fun p hp => by
        simpa using hmem p.1 hp.1 0 (by simpa using hδ)))
    (fun v _ => by simp [c]) (fun v _ => by simp [c])
    (fun t ht v hv h => hv.2 (by
      have := hi (hmem t ht v (hball v hv)) (by simpa using hmem t ht 0 (by simpa using hδ))
        (sub_eq_zero.1 h)
      simpa using this))
  have heq : ψ₃ = φ₂ := by
    ext v
    rw [hψ₃, hφ₂]
    simp
  refine ⟨?_, min ε₁ δ, lt_min hε₁ hδ, φ₃, ψ₂, fun v => by rw [hφ₃]; simp, hψ₂,
    h₃.trans (heq ▸ h₂)⟩
  have h0 : ContinuousAt g q :=
    hc.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hq))
  exact ((show ContinuousAt g (q + 0) by simpa using h0).comp (by fun_prop)).sub continuousAt_const

/-- The linear map of `ℝ^(n+1)` that multiplies the first coordinate by `s` and acts by `A` on
the others has determinant `s` times that of `A`. -/
theorem det_cons {n : ℕ} (s : ℝ) (A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
    (M : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ)
    (hM : ∀ v, M v = Fin.cons (s * v 0) (A (Fin.tail v))) :
    M.det = s * A.det := by
  let e : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { Fin.consEquiv (fun _ => ℝ) with
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.consEquiv]
      map_smul' := fun c p => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.consEquiv] }
  have h : (M : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) =
      (e : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] Fin (n + 1) → ℝ) ∘ₗ
        ((s • LinearMap.id).prodMap (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) ∘ₗ
          (e.symm : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ)) := by
    refine LinearMap.ext fun v => ?_
    simp [e, hM, Fin.consEquiv]
  rw [ContinuousLinearMap.det, h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul,
    LinearMap.det_id]
  simp [ContinuousLinearMap.det]

/-- A map of local degree one at a point of the hyperplane `y₀ = 0` that is a local surjection
respecting the hyperplane exchanges the two sides exactly when its restriction to the hyperplane
has a derivative of negative determinant. -/
theorem eventually_side {n : ℕ} {g : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {a : Fin (n + 1) → ℝ}
    (hg : IsOrientationPreservingAt g a) (hmap : 𝓝 (g a) ≤ map g (𝓝 a)) (ha : a 0 = 0)
    (hplane : ∀ᶠ y in 𝓝 a, g y 0 = 0 ↔ y 0 = 0) {h : (Fin n → ℝ) → Fin n → ℝ}
    {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hh : HasFDerivAt h A (Fin.tail a)) (hA : A.det ≠ 0)
    (hgh : ∀ᶠ y in 𝓝 a, y 0 = 0 → Fin.tail (g y) = h (Fin.tail y)) :
    ∀ᶠ y in 𝓝 a, y 0 ≠ 0 → 0 < g y 0 * y 0 * A.det := by
  let Λ := A.toContinuousLinearEquivOfDetNeZero hA
  obtain ⟨K, hK, hKA⟩ : ∃ K : ℝ, 0 < K ∧ ∀ v, K * ‖v‖ ≤ ‖A v‖ := by
    refine ⟨(‖(Λ.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ‖v‖ = ‖(Λ.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) (A v)‖ := by
          rw [show A v = Λ v from rfl]; simp
      _ ≤ ‖(Λ.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)‖ * ‖A v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖(Λ.symm : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)‖ + 1) * ‖A v‖ := by gcongr; linarith
  have hT : Continuous fun y : Fin (n + 1) → ℝ => Fin.tail y :=
    continuous_pi fun i => continuous_apply i.succ
  have hsmall : ∀ᶠ y in 𝓝 a, ‖h (Fin.tail y) - h (Fin.tail a) - A (Fin.tail y - Fin.tail a)‖ ≤
      K / 2 * ‖Fin.tail y - Fin.tail a‖ :=
    hT.continuousAt.eventually (hh.isLittleO.def (by positivity))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hg.eventually_continuousAt.and hplane).and hgh).and hsmall)
  have hc : ContinuousOn g (ball a r) := fun y hy => (hball y hy).1.1.1.continuousWithinAt
  have hc0 : ContinuousOn (fun y => g y 0) (ball a r) :=
    (continuous_apply 0).comp_continuousOn hc
  have hga : g a 0 = 0 := (hball a (mem_ball_self hr)).1.1.2.2 ha
  -- on each half of the ball the first coordinate of `g` has constant sign
  have hhalf : ∀ P : Set (Fin (n + 1) → ℝ), Convex ℝ P → (∀ y ∈ P, y 0 ≠ 0) →
      (∀ y ∈ ball a r ∩ P, 0 < g y 0) ∨ ∀ y ∈ ball a r ∩ P, g y 0 < 0 := by
    intro P hP hP0
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := hcon
    obtain ⟨w, hw, hw0⟩ := ((convex_ball a r).inter hP).isPreconnected.intermediate_value hy hz
      (hc0.mono inter_subset_left) ⟨hy', hz'⟩
    exact hP0 w hw.2 ((hball w hw.1).1.1.2.1 hw0)
  have hpos : Convex ℝ {y : Fin (n + 1) → ℝ | 0 < y 0} :=
    convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear 0
  have hneg : Convex ℝ {y : Fin (n + 1) → ℝ | y 0 < 0} :=
    convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear 0
  have hopen : g '' ball a r ∈ 𝓝 (g a) := hmap (image_mem_map (ball_mem_nhds a hr))
  -- both signs occur
  have hboth : ∀ s : ℝ, s ≠ 0 → ∃ y ∈ ball a r, 0 < s * g y 0 := by
    intro s hs
    have hline : Tendsto (fun t : ℝ => g a + t • Pi.single (0 : Fin (n + 1)) s) (𝓝[>] 0)
        (𝓝 (g a)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨t, ⟨y, hy, hyt⟩, ht⟩ := ((hline.eventually hopen).and self_mem_nhdsWithin).exists
    have ht' : (0 : ℝ) < t := ht
    refine ⟨y, hy, ?_⟩
    rw [hyt]
    simp only [Pi.add_apply, hga, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, zero_add]
    have : 0 < t * (s * s) := mul_pos ht' (mul_self_pos.2 hs)
    linarith [show s * (t * s) = t * (s * s) by ring]
  obtain ⟨s, hs, hside⟩ : ∃ s : ℝ, s ≠ 0 ∧ ∀ y ∈ ball a r, y 0 ≠ 0 → 0 < s * (g y 0 * y 0) := by
    rcases hhalf _ hpos fun y hy => ne_of_gt hy with hp | hp <;>
      rcases hhalf _ hneg fun y hy => ne_of_lt hy with hn | hn
    · obtain ⟨y, hy, hy'⟩ := hboth (-1) (by norm_num)
      rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
      · linarith [hn y ⟨hy, h0⟩]
      · linarith [(hball y hy).1.1.2.2 h0]
      · linarith [hp y ⟨hy, h0⟩]
    · refine ⟨1, one_ne_zero, fun y hy h0 => ?_⟩
      rw [one_mul]
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · exact mul_pos_of_neg_of_neg (hn y ⟨hy, h0⟩) h0
      · exact mul_pos (hp y ⟨hy, h0⟩) h0
    · refine ⟨-1, by norm_num, fun y hy h0 => ?_⟩
      rw [neg_one_mul, neg_pos]
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · exact mul_neg_of_pos_of_neg (hn y ⟨hy, h0⟩) h0
      · exact mul_neg_of_neg_of_pos (hp y ⟨hy, h0⟩) h0
    · obtain ⟨y, hy, hy'⟩ := hboth 1 one_ne_zero
      rcases lt_trichotomy (y 0) 0 with h0 | h0 | h0
      · linarith [hn y ⟨hy, h0⟩]
      · linarith [(hball y hy).1.1.2.2 h0]
      · linarith [hp y ⟨hy, h0⟩]
  let M : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => Fin.cons (s * v 0) (A (Fin.tail v))
        map_add' := fun v w => by
          ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [mul_add]
          · simp [show Fin.tail (v + w) = Fin.tail v + Fin.tail w from rfl]
        map_smul' := fun c v => by
          ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [mul_left_comm]
          · simp [show Fin.tail (c • v) = c • Fin.tail v from rfl] }
  have hMv : ∀ v, M v = Fin.cons (s * v 0) (A (Fin.tail v)) := fun v => rfl
  have hMop : IsOrientationPreservingAt M a := by
    refine hg.of_segment hr hc M.continuous.continuousOn fun t ht y hy hseg => hy.2 ?_
    rw [← map_sub, hMv] at hseg
    have h0 := congrFun hseg 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.cons_zero, smul_eq_mul, hga, ha,
      sub_zero, Pi.zero_apply] at h0
    by_contra hya
    by_cases hy0 : y 0 = 0
    · have h1 := congrArg Fin.tail hseg
      change (1 - t) • (Fin.tail (g y) - Fin.tail (g a)) + t • Fin.tail
        (Fin.cons (α := fun _ => ℝ) (s * (y - a) 0) (A (Fin.tail (y - a)))) = 0 at h1
      rw [Fin.tail_cons, (hball y hy.1).1.2 hy0, (hball a (mem_ball_self hr)).1.2 ha] at h1
      have hd : Fin.tail (y - a) = Fin.tail y - Fin.tail a := rfl
      rw [hd] at h1
      set d := Fin.tail y - Fin.tail a
      set u := h (Fin.tail y) - h (Fin.tail a)
      have h2 : A d = -((1 - t) • (u - A d)) := by
        rw [eq_neg_iff_add_eq_zero, ← h1]
        simp [smul_sub, sub_smul]
        abel
      have h3 : ‖A d‖ ≤ K / 2 * ‖d‖ := by
        rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans (hball y hy.1).2
      have h4 : ‖d‖ = 0 := by nlinarith [hKA d, norm_nonneg d]
      refine hya ?_
      have h5 : Fin.tail y = Fin.tail a := sub_eq_zero.1 (norm_eq_zero.1 h4)
      rw [← Fin.cons_self_tail y, ← Fin.cons_self_tail a, h5, hy0, ha]
      exact mem_singleton _
    · have h1 := congrArg (· * (s * y 0)) h0
      simp only [zero_mul] at h1
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (hside y hy.1 hy0).le,
        mul_nonneg ht.1 (mul_self_pos.2 (mul_ne_zero hs hy0)).le, hside y hy.1 hy0,
        mul_self_pos.2 (mul_ne_zero hs hy0)]
  have hdet : 0 < s * A.det := by
    rcases lt_trichotomy (s * A.det) 0 with h' | h' | h'
    · exact absurd hMop (not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg M.hasFDerivAt
        ((det_cons s A M hMv).symm ▸ h'))
    · exact absurd h' (mul_ne_zero hs hA)
    · exact h'
  filter_upwards [ball_mem_nhds a hr] with y hy h0
  have h1 : 0 < s * (g y 0 * y 0) * (s * A.det) := mul_pos (hside y hy h0) hdet
  have h2 : 0 < s * s := mul_self_pos.2 hs
  by_contra hcon
  push Not at hcon
  nlinarith

end IsOrientationPreservingAt

namespace HalfPlane

/-- For a continuous injective map of the closed half plane `0 ≤ y₀` near a boundary point that
keeps boundary and interior, the Jacobian at nearby interior points has the sign of the
derivative along the boundary. -/
theorem eventually_det_mul_pos {h : (Fin 2 → ℝ) → Fin 2 → ℝ} {a : Fin 2 → ℝ} (ha : a 0 = 0)
    {ε : ℝ} (hε : 0 < ε) (hc : ContinuousOn h (ball a ε ∩ {y | 0 ≤ y 0}))
    (hi : InjOn h (ball a ε ∩ {y | 0 ≤ y 0}))
    (hline : ∀ y ∈ ball a ε, y 0 = 0 → h y 0 = 0)
    (hpos : ∀ y ∈ ball a ε, 0 < y 0 → 0 < h y 0) {b : ℝ}
    (hb : HasDerivAt (fun s => h ![0, s] 1) b (a 1)) (hb0 : b ≠ 0) :
    ∀ᶠ q in 𝓝 a, ∀ L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ, 0 < q 0 → HasFDerivAt h L q → L.det ≠ 0 →
      0 < L.det * b := by
  wlog hbp : 0 < b generalizing h b
  · have hbn : b < 0 := lt_of_le_of_ne (not_lt.1 hbp) hb0
    let R : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
      ContinuousLinearMap.pi fun i => (if i = 0 then (1 : ℝ) else -1) • ContinuousLinearMap.proj i
    have hR : ∀ v, R v = ![v 0, -v 1] := fun v => by ext i; fin_cases i <;> simp [R]
    have hRR : ∀ v, R (R v) = v := fun v => by ext i; fin_cases i <;> simp [hR]
    have hRdet : R.det = -1 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
      simp [LinearMap.toMatrix'_apply, hR]
    have key := this (h := R ∘ h) (b := -b) (R.continuous.comp_continuousOn hc)
      (fun y hy z hz hyz => hi hy hz (by simpa [hRR] using congrArg R hyz))
      (fun y hy h0 => by simp [hR, hline y hy h0]) (fun y hy h0 => by simp [hR, hpos y hy h0])
      (by simpa [hR] using hb.fun_neg) (neg_ne_zero.2 hb0) (neg_pos.2 hbn)
    filter_upwards [key] with q hq L hq0 hL hL0
    have hd : (R.comp L).det = -L.det := by
      show LinearMap.det ((R : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) ∘ₗ
        (L : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)) = _
      rw [LinearMap.det_comp]
      change R.det * L.det = _
      rw [hRdet]
      ring
    have := hq (R.comp L) hq0 (R.hasFDerivAt.comp q hL) (by rwa [hd, neg_ne_zero])
    rw [hd] at this
    linarith
  · -- the reflected extension
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => ![|y 0|, y 1]
    have hFc : Continuous F := continuous_pi fun i => by fin_cases i <;> simp [F] <;> fun_prop
    let H : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y =>
      ![if 0 ≤ y 0 then h (F y) 0 else -(h (F y) 0), h (F y) 1]
    have hHeq : ∀ y, 0 ≤ y 0 → H y = h y := fun y hy => by
      have : F y = y := by ext i; fin_cases i <;> simp [F, abs_of_nonneg hy]
      ext i
      fin_cases i <;> simp [H, hy, this]
    have hFmem : ∀ y ∈ ball a ε, F y ∈ ball a ε ∩ {y | 0 ≤ y 0} := fun y hy => by
      refine ⟨?_, by simp [F]⟩
      rw [mem_ball, dist_pi_lt_iff hε] at hy ⊢
      intro i
      fin_cases i
      · simpa [F, ha, Real.dist_eq] using hy 0
      · simpa [F] using hy 1
    have hne : ∀ y ∈ ball a ε, y 0 ≠ 0 → 0 < h (F y) 0 := fun y hy h0 =>
      hpos _ (hFmem y hy).1 (by simpa [F] using h0)
    have hHc : ContinuousOn H (ball a ε) := by
      have h1 : ContinuousOn (h ∘ F) (ball a ε) := hc.comp hFc.continuousOn hFmem
      refine continuousOn_pi.2 fun i => ?_
      fin_cases i
      · intro y hy
        have hu : ContinuousWithinAt (fun z => h (F z) 0) (ball a ε) y :=
          ((continuous_apply 0).comp_continuousOn h1) y hy
        show ContinuousWithinAt (fun z => if 0 ≤ z 0 then h (F z) 0 else -(h (F z) 0)) _ _
        by_cases hy0 : y 0 = 0
        · have hz : h (F y) 0 = 0 := hline _ (hFmem y hy).1 (by simp [F, hy0])
          have hval : (if 0 ≤ y 0 then h (F y) 0 else -(h (F y) 0)) = 0 := by simp [hz]
          rw [ContinuousWithinAt, hval]
          refine squeeze_zero_norm (fun z => ?_)
            (show Tendsto (fun z => ‖h (F z) 0‖) (𝓝[ball a ε] y) (𝓝 0) by
              simpa [hz] using hu.norm.tendsto)
          split_ifs <;> simp
        · rcases lt_or_gt_of_ne hy0 with h0 | h0
          · refine hu.neg.congr_of_eventuallyEq ?_ (by simp [not_le.2 h0])
            filter_upwards [nhdsWithin_le_nhds
              ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds h0))] with z hz
            simp [not_le.2 hz]
          · refine hu.congr_of_eventuallyEq ?_ (by simp [h0.le])
            filter_upwards [nhdsWithin_le_nhds
              ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h0))] with z hz
            simp [hz.le]
      · show ContinuousOn (fun y => h (F y) 1) (ball a ε)
        exact (continuous_apply (1 : Fin 2)).comp_continuousOn h1
    have hHi : InjOn H (ball a ε) := by
      intro y hy z hz hyz
      have h0 := congrFun hyz 0
      have h1 := congrFun hyz 1
      simp only [H, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hsign : ∀ w ∈ ball a ε, 0 ≤ h (F w) 0 := fun w hw => by
        by_cases hw0 : w 0 = 0
        · exact (hline _ (hFmem w hw).1 (by simp [F, hw0])).ge
        · exact (hne w hw hw0).le
      have hF : F y = F z := by
        refine hi (hFmem y hy) (hFmem z hz) ?_
        ext i
        fin_cases i
        · have := hsign y hy
          have := hsign z hz
          show h (F y) 0 = h (F z) 0
          split_ifs at h0 <;> linarith
        · exact h1
      have hy1 : y 1 = z 1 := congrFun hF 1
      have hy0 : |y 0| = |z 0| := congrFun hF 0
      ext i
      fin_cases i
      · rcases abs_eq_abs.1 hy0 with h' | h'
        · exact h'
        · by_contra hyz'
          change ¬ y 0 = z 0 at hyz'
          have hy' : y 0 ≠ 0 := fun e => hyz' (by linarith)
          have := hne y hy hy'
          rw [← hF] at h0
          rcases lt_or_gt_of_ne hy' with e | e
          · rw [if_neg (not_le.2 e), if_pos (by linarith)] at h0
            linarith
          · rw [if_pos e.le, if_neg (by linarith)] at h0
            linarith
      · exact hy1
    have hslope : ∀ᶠ y in 𝓝 a, y 1 ≠ a 1 → 0 < (h ![0, y 1] 1 - h ![0, a 1] 1) * (y 1 - a 1) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hb).eventually (lt_mem_nhds hbp)
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [(continuous_apply (1 : Fin 2)).continuousAt.eventually h1] with y hy hne1
      have := hy hne1
      rw [slope_def_field] at this
      rcases lt_or_gt_of_ne hne1 with e | e
      · rw [div_pos_iff] at this
        rcases this with ⟨u, w⟩ | ⟨u, w⟩ <;> nlinarith
      · rw [div_pos_iff] at this
        rcases this with ⟨u, w⟩ | ⟨u, w⟩ <;> nlinarith
    obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.1
      (hslope.and (ball_mem_nhds a hε))
    have hHa : IsOrientationPreservingAt H a := by
      refine isOrientationPreservingAt_of_segment hr (hHc.mono fun y hy => (hrball y hy).2)
        fun t ht y hy h' => hy.2 ?_
      have hHa0 : H a 0 = 0 := by rw [hHeq a ha.ge]; exact hline a (mem_ball_self hε) ha
      have h0 := congrFun h' 0
      have h1 := congrFun h' 1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, hHa0, ha,
        sub_zero] at h0 h1
      by_contra hya
      by_cases hy0 : y 0 = 0
      · have hF0 : ∀ w : Fin 2 → ℝ, w 0 = 0 → H w 1 = h ![0, w 1] 1 := fun w hw => by
          simp [H, F, hw]
        rw [hF0 y hy0, hF0 a ha] at h1
        have hy1 : y 1 ≠ a 1 := fun e => hya (by ext i; fin_cases i <;> simp [hy0, ha, e])
        have := (hrball y hy.1).1 hy1
        have h2 := congrArg (· * (y 1 - a 1)) h1
        simp only [zero_mul] at h2
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) this.le,
          mul_nonneg ht.1 (mul_self_nonneg (y 1 - a 1)), mul_self_pos.2 (sub_ne_zero.2 hy1)]
      · have := hne y (hrball y hy.1).2 hy0
        have h2 : 0 < H y 0 * y 0 := by
          simp only [H, Matrix.cons_val_zero]
          split_ifs with e
          · exact mul_pos this (lt_of_le_of_ne e (Ne.symm hy0))
          · exact mul_pos_of_neg_of_neg (neg_neg_of_pos this) (not_le.1 e)
        have h3 := congrArg (· * y 0) h0
        simp only [zero_mul] at h3
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) h2.le, mul_nonneg ht.1 (mul_self_nonneg (y 0)),
          mul_self_pos.2 hy0]
    filter_upwards [ball_mem_nhds a (half_pos hε)] with q hq L hq0 hL hL0
    have hqH : IsOrientationPreservingAt H q :=
      hHa.of_injOn (δ := ε / 2) (by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)])
        (by rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)]) hq
    have heq : H =ᶠ[𝓝 q] h := by
      filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hq0)] with y hy
      exact hHeq y hy.le
    refine mul_pos (lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (Ne.symm hL0)) hbp
    exact not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hL hneg (hqH.congr heq)

end HalfPlane
