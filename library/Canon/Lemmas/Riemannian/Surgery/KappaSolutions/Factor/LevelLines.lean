/-
The lines of a splitting by a function and its product boxes.
-/
import Canon.Lemmas.Riemannian.Geodesic.NormalBall
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.PotentialLines

/-!
# Lines of a splitting

Let `φ` split a real factor off the distance, with projection `P`.  In a box in which `φ` is a
constant plus the last coordinate and the curves of the last coordinate have unit speed, `P` does
not depend on the last coordinate, and moving by a fixed amount along the factor is an isometry.

* `Riemannian.proj_eq_of_box`: the projection does not depend on the last coordinate.
* `Riemannian.exists_translation`: the translations along the factor.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- A point is given by its projection and its value. -/
theorem eq_of_proj_eq {X : Type*} [MetricSpace X] {φ : X → ℝ} {P : X → X}
    (hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2) {x y : X}
    (hφ : φ x = φ y) (hP : P x = P y) : x = y :=
  dist_le_zero.1 <| by nlinarith [hsq x y, dist_self (P y), hP ▸ hsq x y, dist_nonneg (x := x) (y := y)]

/-- **Translations along the factor** are isometries. -/
theorem exists_translation {X : Type*} [MetricSpace X] {φ : X → ℝ} {P : X → X}
    (hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, φ y = u ∧ P y = P x) (a : ℝ) :
    ∃ T : X ≃ᵢ X, ∀ x, φ (T x) = φ x + a ∧ P (T x) = P x := by
  choose T hT hTP using fun a x => hsurj x (φ x + a)
  have hinv : ∀ a x, T (-a) (T a x) = x := fun a x =>
    eq_of_proj_eq hsq (by rw [hT, hT]; ring) (by rw [hTP, hTP])
  refine ⟨⟨⟨T a, T (-a), hinv a, fun x => by simpa using hinv (-a) x⟩,
    Isometry.of_dist_eq fun x y => ?_⟩, fun x => ⟨hT a x, hTP a x⟩⟩
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  simp only [hsq (T a x), hsq x y, hT, hTP]
  ring

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Coord.Space (n + 1)) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (Coord.Space (n + 1))
    (fun x : M => TangentSpace (𝓡 (n + 1)) x)}

/-- **In a box the projection does not depend on the last coordinate.** -/
theorem proj_eq_of_box
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x) :=
        ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 (n + 1)) x y = ENNReal.ofReal (dist x y))
    {φ : M → ℝ} {P : M → M}
    (hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2)
    {B : OpenPartialHomeomorph (Coord.Space n × ℝ) M} {c r : ℝ}
    {e : OpenPartialHomeomorph M (Coord.Space (n + 1))}
    (he : e ∈ atlas (Coord.Space (n + 1)) M) (hsrc : B.source = Metric.ball 0 r ×ˢ Ioo (-r) r)
    (hlev : ∀ p ∈ B.source, φ (B p) = c + p.2) (hBe : B.target ⊆ e.source)
    (hs : ContDiffOn ℝ ∞ (e ∘ B) B.source)
    (hunit : ∀ p ∈ B.source, chartMetric g.inner e (e (B p)) (fderiv ℝ (e ∘ B) p (0, 1))
      (fderiv ℝ (e ∘ B) p (0, 1)) = 1)
    {p : Coord.Space n × ℝ} (hp : p ∈ B.source) : P (B p) = P (B (p.1, 0)) := by
  obtain ⟨z, s⟩ := p
  have hp' : z ∈ Metric.ball 0 r ∧ s ∈ Ioo (-r) r := by simpa [hsrc] using hp
  have h0 : (z, (0 : ℝ)) ∈ B.source := by
    rw [hsrc]
    exact ⟨hp'.1, by linarith [hp'.2.1, hp'.2.2], by linarith [hp'.2.1, hp'.2.2]⟩
  set O : Set ℝ := {u | (z, u) ∈ B.source} with hOdef
  have hO : IsOpen O := B.open_source.preimage (continuous_const.prodMk continuous_id)
  have hOc : OrdConnected O := by
    have : O = Ioo (-r) r := by ext u; simp [hOdef, hsrc, hp'.1]
    rw [this]
    exact ordConnected_Ioo
  set γ : ℝ → Coord.Space (n + 1) := fun u => e (B (z, u))
  have hγ : ContDiffOn ℝ 1 γ O :=
    (hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu => hu).of_le (by simp)
  -- the curve of the last coordinate has unit speed
  have hd' : ∀ u ∈ O, deriv γ u = fderiv ℝ (e ∘ B) (z, u) (0, 1) := fun u hu =>
    (HasFDerivAt.comp_hasDerivAt u
      ((hs.contDiffAt (B.open_source.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_const u z).prodMk (hasDerivAt_id u))).deriv
  have hsub : Icc (min 0 s) (max 0 s) ⊆ O := by
    rcases le_total 0 s with h | h <;> simp [h, hOc.out h0 hp, hOc.out hp h0]
  have hle := riemannianEDist_symm_comp_le g he hO hγ min_le_max hsub
    fun u hu => e.map_source (hBe (B.map_source (hsub hu)))
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun u hu => by
    rw [uIcc_of_le min_le_max] at hu
    simp [hd' u (hsub hu), γ, hunit _ (hsub hu)]] at hle
  have hdist : dist (B (z, 0)) (B (z, s)) ≤ |s| := by
    have hend : ∀ u ∈ O, e.symm (γ u) = B (z, u) := fun u hu =>
      e.left_inv (hBe (B.map_source hu))
    rw [hend _ (hsub (left_mem_Icc.2 min_le_max)), hend _ (hsub (right_mem_Icc.2 min_le_max)),
      hd, intervalIntegral.integral_const, smul_eq_mul, mul_one, max_sub_min_eq_abs, sub_zero,
      ENNReal.ofReal_le_ofReal_iff (abs_nonneg s)] at hle
    rcases le_total 0 s with h | h <;> simp [h, dist_comm] at hle ⊢ <;> exact hle
  have h1 := hsq (B (z, 0)) (B (z, s))
  rw [hlev _ h0, hlev _ hp] at h1
  have h2 := pow_le_pow_left₀ dist_nonneg hdist 2
  rw [sq_abs, h1] at h2
  have h3 : dist (P (B (z, 0))) (P (B (z, s))) ^ 2 ≤ 0 := by linarith [h2]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h3 (sq_nonneg _)))).symm

end Riemannian
