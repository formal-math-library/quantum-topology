import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Fields that follow points moving on the spheres about the origin

The tangential part of a vector at a point, and a field orthogonal to the point that has finitely
many moving points of the unit sphere among its integral curves.

## Main definitions

* `Canon.tangential p v`: `‖p‖ ^ 2` times the part of `v` orthogonal to `p`.

## Main results

* `Canon.exists_sphereStrandField`: a field that follows moving points on the sphere.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The part of `v` orthogonal to `p`, times `‖p‖ ^ 2`. -/
def tangential (p v : E) : E := ‖p‖ ^ 2 • v - ⟪p, v⟫ • p

/-- The tangential part is orthogonal to the point. -/
lemma inner_tangential (p v : E) : ⟪p, tangential p v⟫ = 0 := by
  simp [tangential, inner_sub_right, real_inner_smul_right]
  ring

/-- At a unit vector the tangential part of an orthogonal vector is that vector. -/
lemma tangential_of_perp {p v : E} (hp : ‖p‖ = 1) (hv : ⟪p, v⟫ = 0) : tangential p v = v := by
  simp [tangential, hp, hv]

/-- Composition of smooth maps with the tangential part is smooth. -/
lemma contDiff_tangential {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => tangential (f x) (g x) :=
  ((hf.norm_sq ℝ).smul hg).sub ((hf.inner ℝ hg).smul hf)

variable {ι : Type*} [Finite ι] {c : ι → ℝ → E}

/-- For finitely many smooth paths on the unit sphere, distinct on `[a, b]`, a field of compact
support, orthogonal to the point and carried within `r` of the paths, has each of them as an
integral curve over `[a, b]`. -/
theorem exists_sphereStrandField (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hc1 : ∀ i z, ‖c i z‖ = 1)
    {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) (hinj : ∀ z ∈ Icc a b, Injective fun i => c i z) :
    ∃ w : E × ℝ → E, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ (∀ p, ⟪p.1, w p⟫ = 0) ∧
      (∀ p, w p ≠ 0 → ∃ i, dist p.1 (c i p.2) < r) ∧
      ∀ i, ∀ z ∈ Icc a b, w (c i z, z) = deriv (c i) z := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ > 0, ∀ i j, i ≠ j → ∀ z ∈ Icc a b, ρ ≤ dist (c i z) (c j z) := by
    rcases isEmpty_or_nonempty {q : ι × ι // q.1 ≠ q.2} with h | h
    · exact ⟨1, one_pos, fun i j hij => (h.false ⟨(i, j), hij⟩).elim⟩
    · have hm : ∀ q : {q : ι × ι // q.1 ≠ q.2}, ∃ z ∈ Icc a b, ∀ z' ∈ Icc a b,
          dist (c q.1.1 z) (c q.1.2 z) ≤ dist (c q.1.1 z') (c q.1.2 z') := fun q =>
        isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
          ((hc q.1.1).continuous.dist (hc q.1.2).continuous).continuousOn
      choose z hz hzm using hm
      obtain ⟨q₀, hq₀⟩ := Finite.exists_min fun q => dist (c q.1.1 (z q)) (c q.1.2 (z q))
      exact ⟨_, dist_pos.2 fun h => q₀.2 (hinj _ (hz q₀) h),
        fun i j hij x hx => (hq₀ ⟨(i, j), hij⟩).trans (hzm ⟨(i, j), hij⟩ x hx)⟩
  have hr' : 0 < min ρ r := lt_min hρ hr
  let χ : ContDiffBump (0 : E) := ⟨min ρ r / 4, min ρ r / 2, by linarith, by linarith⟩
  let κ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2 + 1, (b - a) / 2 + 2, by linarith, by linarith⟩
  let w : E × ℝ → E := fun p =>
    κ p.2 • ∑ i, χ (p.1 - c i p.2) • tangential p.1 (deriv (c i) p.2)
  have hd : ∀ i, ContDiff ℝ ∞ (deriv (c i)) := fun i => contDiff_infty_iff_deriv.1 (hc i) |>.2
  have hw : ContDiff ℝ ∞ w := (κ.contDiff.comp contDiff_snd).smul <| ContDiff.sum fun i _ =>
    (χ.contDiff.comp (contDiff_fst.sub ((hc i).comp contDiff_snd))).smul
      (contDiff_tangential contDiff_fst ((hd i).comp contDiff_snd))
  have hs : HasCompactSupport w := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : E) (1 + r)).prod
      (isCompact_Icc (a := (a + b) / 2 - κ.rOut) (b := (a + b) / 2 + κ.rOut))) fun p hp => ?_
    by_cases hz : p.2 ∈ Icc ((a + b) / 2 - κ.rOut) ((a + b) / 2 + κ.rOut)
    · have hfar : 1 + r < ‖p.1‖ := by
        simpa [mem_prod, hz] using hp
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
      have hn := norm_sub_norm_le p.1 (c i p.2)
      rw [hc1] at hn
      rw [χ.zero_of_le_dist (by
        simp only [dist_zero_right]
        dsimp only [χ]
        linarith [min_le_right ρ r]), zero_smul]
    · simp only [w]
      rw [κ.zero_of_le_dist (by
        rw [Real.dist_eq]
        by_contra h
        exact hz ⟨by linarith [(abs_lt.1 (not_le.1 h)).1],
          by linarith [(abs_lt.1 (not_le.1 h)).2]⟩), zero_smul]
  refine ⟨w, hw, hs, fun p => ?_, fun p hp => ?_, fun i z hz => ?_⟩
  · simp [w, inner_smul_right, inner_sum, inner_tangential]
  · by_contra hne
    simp only [not_exists, not_lt] at hne
    refine hp (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_))
    rw [χ.zero_of_le_dist (by
      rw [dist_zero_right, ← dist_eq_norm]
      dsimp only [χ]
      linarith [hne i, min_le_right ρ r]), zero_smul]
  · simp only [w]
    rw [κ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only [κ] <;> linarith [hz.1, hz.2]), one_smul,
      Finset.sum_eq_single i]
    · have hperp : ⟪c i z, deriv (c i) z⟫ = 0 := by
        have h := (((hc i).differentiable (by simp) z).hasDerivAt).norm_sq
        have h' : (fun u => ‖c i u‖ ^ 2) = fun _ => (1 : ℝ) := funext fun u => by simp [hc1]
        rw [h'] at h
        have h2 := h.unique (hasDerivAt_const z (1 : ℝ))
        linarith
      simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),
        tangential_of_perp (hc1 i z) hperp]
    · intro j _ hj
      rw [χ.zero_of_le_dist (by
        rw [dist_zero_right, ← dist_eq_norm]
        have := hsep i j (Ne.symm hj) z hz
        simp only [χ]; linarith [min_le_left ρ r]), zero_smul]
    · simp

end Canon
