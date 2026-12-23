/-
Small polynomial perturbations of a fixed family of space curves whose shadows are in general
position at the points where the perturbation is switched on.
-/
import Canon.Lemmas.Reidemeister.Smooth.StaticGeneric
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# Small generic perturbations of a fixed family of space curves

The space curves `G i` are pushed horizontally by a polynomial field with coefficients `b`,
damped by functions `θ i` of the parameter: `Reidemeister.Smooth.staticLift`.  The shadow of the
pushed curves is the perturbed family `Reidemeister.Smooth.staticPert` of the shadows.

`Reidemeister.Smooth.exists_small_regular_staticPert_of_lt` chooses the coefficients: along the
whole segment from `0` to the chosen coefficient vector the pushed curves stay close to the given
ones, stay embedded where the given ones are, and their shadows stay in general position where
those of the given ones are; and at the end of the segment the shadows are in general position
at all the parameter points at which the perturbation is switched on.  The first part holds for
all coefficient vectors near zero (`Reidemeister.Smooth.eventually_small_staticLift`) and the
second for almost all of them (`Reidemeister.Smooth.ae_regular_staticPert`).
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter Diagram

noncomputable section

namespace Reidemeister.Smooth

variable {ι : Type*}

/-- The space curves `G i` pushed horizontally by the polynomial field with coefficients `b`,
damped by the functions `θ i`. -/
def staticLift (S D : ℕ) (θ : ι → ℝ → ℝ) (G : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : ι) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  G i t + θ i t • horizLift (pertField S D b (G i t))

/-- The shadow of the horizontal lift of a vector of the plane is the vector. -/
theorem shadowL_horizLift (v : EuclideanSpace ℝ (Fin 2)) : shadowL (horizLift v) = v := by
  ext i
  fin_cases i <;> simp [shadowL, horizLift]

/-- The shadow of the pushed space curves is the perturbed family of the shadows. -/
theorem shadowL_staticLift (S D : ℕ) (θ : ι → ℝ → ℝ) (G : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : ι) (t : ℝ) :
    shadowL (staticLift S D θ G b i t) =
      staticPert S D θ G (fun i t => shadowL (G i t)) b i t := by
  simp only [staticLift, staticPert, map_add, map_smul, shadowL_horizLift]

/-- With zero coefficients the curves are not pushed. -/
theorem staticLift_zero (S D : ℕ) (θ : ι → ℝ → ℝ) (G : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (i : ι) (t : ℝ) : staticLift S D θ G 0 i t = G i t := by
  simp [staticLift, pertField_zero]

/-- Where the damping function vanishes the curves are not pushed. -/
theorem staticLift_of_eq_zero (S D : ℕ) {θ : ι → ℝ → ℝ} (G : ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {i : ι} {t : ℝ} (h : θ i t = 0) :
    staticLift S D θ G b i t = G i t := by
  simp [staticLift, h]

/-- The pushed curves are jointly smooth in the coefficients and the parameter. -/
theorem contDiff_staticLift (S D : ℕ) {θ : ι → ℝ → ℝ} {G : ι → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hG : ∀ i, ContDiff ℝ ∞ (G i)) (i : ι) :
    ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
      staticLift S D θ G z.1 i z.2 := by
  have hGz : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
      G i z.2 := (hG i).comp contDiff_snd
  have hθz : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
      θ i z.2 := (hθ i).comp contDiff_snd
  have h3 := (contDiff_pertField S D).comp (contDiff_fst.prodMk hGz)
  exact hGz.add (hθz.smul (horizLift.contDiff.comp h3))

/-- **Small coefficients.**  Let `G i` be smooth closed space curves of period `1` and `θ i`
smooth damping functions of period `1`.  Suppose that on the closed periodic sets `R i` the
curves `G i` have nonzero velocity and are embedded, and that on the closed periodic sets `P i`
their shadows are in general position.  Then for all coefficient vectors `a` near zero and all
`u` in `[0, 1]` the curves pushed with the coefficients `u • a` are moved by less than `δ`, have
nonzero velocity and are embedded on the sets `R i`, and have shadows in general position on
the sets `P i`. -/
theorem eventually_small_staticLift [Finite ι] (S D : ℕ) {θ : ι → ℝ → ℝ}
    {G : ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hθper : ∀ i, Function.Periodic (θ i) 1)
    (hGper : ∀ i, Function.Periodic (G i) 1) {R P : ι → Set ℝ} (hR : ∀ i, IsClosed (R i))
    (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * 1 ∈ R i) (hP : ∀ i, IsClosed (P i))
    (hPper : ∀ i τ (m : ℤ), τ ∈ P i → τ - m * 1 ∈ P i)
    (hderiv : ∀ i, ∀ τ ∈ R i, deriv (G i) τ ≠ 0)
    (hinj : ∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j, G i σ = G j τ → SameParam 1 i j σ τ)
    (hgen : IsGenericOn 1 (fun i t => shadowL (G i t)) P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i t, ‖θ i t • pertField S D (u • a) (G i t)‖ < δ) ∧
      (∀ i, ∀ τ ∈ R i, deriv (staticLift S D θ G (u • a) i) τ ≠ 0) ∧
      (∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j,
        staticLift S D θ G (u • a) i σ = staticLift S D θ G (u • a) j τ →
          SameParam 1 i j σ τ) ∧
      IsGenericOn 1 (staticPert S D θ G (fun i t => shadowL (G i t)) (u • a)) P := by
  have hh : ∀ i, ContDiff ℝ 1
      fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        staticLift S D θ G z.1 i z.2 := fun i =>
    (contDiff_staticLift S D hθ hG i).of_le (by simp)
  have hhper : ∀ i (a : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      Function.Periodic (fun x => staticLift S D θ G a i x) 1 := fun i a t => by
    simp only [staticLift]
    rw [hGper i t, hθper i t]
  have hg : ∀ i, ContDiff ℝ 1
      fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        staticPert S D θ G (fun i t => shadowL (G i t)) z.1 i z.2 := fun i => by
    have e : (fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        staticPert S D θ G (fun i t => shadowL (G i t)) z.1 i z.2) = fun z =>
        shadowL (staticLift S D θ G z.1 i z.2) :=
      funext fun z => (shadowL_staticLift S D θ G z.1 i z.2).symm
    rw [e]
    exact shadowL.contDiff.comp (hh i)
  have hgper : ∀ i (a : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      Function.Periodic (fun x => staticPert S D θ G (fun i t => shadowL (G i t)) a i x) 1 :=
    fun i a t => by
      simp only [staticPert]
      rw [hGper i t, hθper i t]
  -- the pushed curves are embedded on the sets `R i` for small coefficients
  have hemb := eventually_injective_on (T := 1) one_pos
    (h := fun i (z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) =>
      staticLift S D θ G z.1 i z.2) hh hhper hR hRper
    (a₀ := (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)))
    (fun i τ hτ => by
      have e : (fun x => staticLift S D θ G 0 i x) = G i :=
        funext fun x => staticLift_zero S D θ G i x
      simp only [e]
      exact hderiv i τ hτ)
    (fun i j σ hσ τ hτ hst => by
      simp only [staticLift_zero] at hst
      exact hinj i j σ hσ τ hτ hst)
  -- their shadows are in general position on the sets `P i` for small coefficients
  have hgen' := eventually_isGenericOn (T := 1) one_pos
    (g := fun i (z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) =>
      staticPert S D θ G (fun i t => shadowL (G i t)) z.1 i z.2) hg hgper hP hPper
    (a₀ := (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)))
    (by
      have e : (fun i x => staticPert S D θ G (fun i t => shadowL (G i t)) 0 i x) =
          fun i t => shadowL (G i t) := by
        funext i x
        simp [staticPert, pertField_zero]
      simp only [e]
      exact hgen)
  -- they are moved by less than `δ` for small coefficients
  have hclose : ∀ᶠ a in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      ∀ i t, ‖θ i t • pertField S D a (G i t)‖ < δ := by
    rw [eventually_all]
    intro i
    have hGz : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        G i z.2 := (hG i).continuous.comp continuous_snd
    have hθz : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        θ i z.2 := (hθ i).continuous.comp continuous_snd
    have h3 := (contDiff_pertField S D).continuous.comp (continuous_fst.prodMk hGz)
    have hc : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        θ i z.2 • pertField S D z.1 (G i z.2) := hθz.smul h3
    have h1 := eventually_forall_dist_lt (T := 1) one_pos hc
      (fun a t => by
        simp only
        rw [hGper i t, hθper i t])
      (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) hδ
    filter_upwards [h1] with a ha t
    have k := ha t
    simpa only [pertField_zero, smul_zero, dist_zero_right] using k
  -- a ball of coefficients on which the three properties hold
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hclose.and (hemb.and hgen'))
  filter_upwards [Metric.ball_mem_nhds (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    hε] with a ha u hu
  have hua : dist (u • a) 0 < ε := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    rw [Metric.mem_ball, dist_zero_right] at ha
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) hu.2) ha
  obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := hball hua
  exact ⟨k1, k2, k3, k4⟩

/-- **Small generic coefficients.**  Let `G i` be smooth closed space curves of period `1` and
`θ i` smooth damping functions of period `1`.  Suppose that on the closed periodic sets `R i` of
parameters the curves `G i` have nonzero velocity and are embedded, and that on the closed
periodic sets `P i` their shadows are in general position.  Then for every `δ > 0` there is a
coefficient vector `a`, for polynomial fields with more than `42` separating functionals and of
degree at least `23`, such that for every `u` in `[0, 1]` the curves pushed with the
coefficients `u • a` are moved by less than `δ`, still have nonzero velocity and are embedded on
the sets `R i`, and have shadows in general position on the sets `P i`; and the shadows of the
curves pushed with the coefficients `a` are immersed, cross transversally and have no triple
points at the parameter points at which the damping function and the velocity of the space curve
do not vanish. -/
theorem exists_small_regular_staticPert_of_lt [Finite ι] {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    {θ : ι → ℝ → ℝ} {G : ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hθper : ∀ i, Function.Periodic (θ i) 1)
    (hGper : ∀ i, Function.Periodic (G i) 1) {R P : ι → Set ℝ} (hR : ∀ i, IsClosed (R i))
    (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * 1 ∈ R i) (hP : ∀ i, IsClosed (P i))
    (hPper : ∀ i τ (m : ℤ), τ ∈ P i → τ - m * 1 ∈ P i)
    (hderiv : ∀ i, ∀ τ ∈ R i, deriv (G i) τ ≠ 0)
    (hinj : ∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j, G i σ = G j τ → SameParam 1 i j σ τ)
    (hgen : IsGenericOn 1 (fun i t => shadowL (G i t)) P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2),
      (∀ u ∈ Icc (0 : ℝ) 1,
        (∀ i t, ‖θ i t • pertField S D (u • a) (G i t)‖ < δ) ∧
        (∀ i, ∀ τ ∈ R i, deriv (staticLift S D θ G (u • a) i) τ ≠ 0) ∧
        (∀ i j, ∀ σ ∈ R i, ∀ τ ∈ R j,
          staticLift S D θ G (u • a) i σ = staticLift S D θ G (u • a) j τ →
            SameParam 1 i j σ τ) ∧
        IsGenericOn 1 (staticPert S D θ G (fun i t => shadowL (G i t)) (u • a)) P) ∧
      (∀ i t, θ i t ≠ 0 → deriv (G i) t ≠ 0 →
        deriv (staticPert S D θ G (fun i t => shadowL (G i t)) a i) t ≠ 0) ∧
      (∀ i j s t, θ i s ≠ 0 → θ j t ≠ 0 → deriv (G i) s ≠ 0 → deriv (G j) t ≠ 0 →
        G i s ≠ G j t →
        staticPert S D θ G (fun i t => shadowL (G i t)) a i s =
          staticPert S D θ G (fun i t => shadowL (G i t)) a j t →
        planeDet (deriv (staticPert S D θ G (fun i t => shadowL (G i t)) a i) s)
          (deriv (staticPert S D θ G (fun i t => shadowL (G i t)) a j) t) ≠ 0) ∧
      ∀ i j k s t u, θ i s ≠ 0 → θ j t ≠ 0 → θ k u ≠ 0 → deriv (G i) s ≠ 0 →
        deriv (G j) t ≠ 0 → deriv (G k) u ≠ 0 → G i s ≠ G j t → G j t ≠ G k u →
        G i s ≠ G k u →
        staticPert S D θ G (fun i t => shadowL (G i t)) a i s =
          staticPert S D θ G (fun i t => shadowL (G i t)) a j t →
        staticPert S D θ G (fun i t => shadowL (G i t)) a j t ≠
          staticPert S D θ G (fun i t => shadowL (G i t)) a k u := by
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_and_of_eventually_of_ae Measure.addHaar _
    (eventually_small_staticLift S D hθ hG hθper hGper hR hRper hP hPper hderiv hinj hgen hδ)
    (ae_regular_staticPert hS hD hθ hG (σ := fun i t => shadowL (G i t))
      (fun i => shadowL.contDiff.comp (hG i)) Measure.addHaar)
  exact ⟨a, ha1, ha2, ha3, ha4⟩

end Reidemeister.Smooth
