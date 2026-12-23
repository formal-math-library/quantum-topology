/-
Paths of spinors without zeros from a spinor near vortices to sections of two line bundles.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreBound
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexLine.PairNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# From a spinor near vortices to sections of line bundles

Near vortices along closed orbits the spinor becomes one without zeros if we add the core of each
vortex. A path of such spinors leads from it to the sum of any section of the line bundle
`v a = a n` that is near the vacuum off the orbits, and any section of `v b = -b n` that is one near
the orbits.

## Main result

* `SeibergWitten.SpinorFlow.exists_path_add`: the path.
-/

open Complex Filter Manifold Set
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface (orbitSpinor norm_orbitSpinor)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- The two line bundles are orthogonal. -/
theorem inner_eq_zero_of_imQ_mul {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {a b : ℍ[ℝ]}
    (ha : imQ v * a = a * imQ n) (hb : imQ v * b = -(b * imQ n)) : ⟪a, b⟫ = 0 := by
  have h {a : ℍ[ℝ]} (ha : imQ v * a = a * imQ n) : ⟪a * imQ n, b⟫ = 0 := by
    have h1 := inner_mul_imQ n a b
    have h2 := inner_imQ_mul v a b
    rw [ha, hb, inner_neg_right, neg_neg] at h2
    linarith
  have h3 := h (a := a * imQ n) (by rw [← mul_assoc, ha])
  rwa [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg, mul_one, inner_neg_left,
    neg_eq_zero] at h3

/-- The path has no zeros near an orbit. -/
theorem path_ne_zero_of_near {D B s θ : ℝ} {z : ℂ} {q a : ℍ[ℝ]} (hq : ‖q - orbitSpinor z‖ ≤ D)
    (hB : 0 ≤ B) (hD : D ^ 2 < ‖z‖ ^ 2 + B ^ 2) (ha : a.re = 0) (hs : s ∈ Icc 0 1)
    (hθ : 1 ≤ (1 + D) * (1 - s) → θ = 0) :
    (1 - s) • (q + (B : ℍ[ℝ])) + s • (θ • a + 1) ≠ 0 := by
  intro h
  have h1 : q.re ^ 2 + (q.imJ - z.re) ^ 2 + (q.imK + z.im) ^ 2 ≤ D ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.re_sub,
      Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub] at h2
    simp only [orbitSpinor, sub_zero, sub_neg_eq_add] at h2
    linarith [sq_nonneg q.imI]
  have h2 := congrArg QuaternionAlgebra.re h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp [ha] at h2 h3 h4
  have h5 : -D ≤ q.re := (abs_le_of_sq_le_sq' (by nlinarith) ((norm_nonneg _).trans hq)).1
  have h6 : 1 ≤ (1 + D) * (1 - s) := by nlinarith [hs.2]
  have h7 : 1 - s ≠ 0 := fun h => by rw [h] at h6; linarith
  have h8 : q.re ≤ -B := by
    have h9 : 0 < 1 - s := (sub_nonneg.2 hs.2).lt_of_ne' h7
    nlinarith [hs.1]
  simp [hθ h6, h7] at h3 h4
  rw [Complex.sq_norm, normSq_apply] at hD
  rw [h3, h4] at h1
  nlinarith

/-- The path has no zeros off the orbits. -/
theorem path_ne_zero_of_far {s θ : ℝ} {u q c a b : ℍ[ℝ]} (hq : 0 < ⟪u, q⟫) (hc : ⟪u, c⟫ = 0)
    (ha : 0 < ⟪u, a⟫) (hb : ⟪u, b⟫ = 0) (hs : s ∈ Icc 0 1) (hθ : 0 ≤ θ) (hθ' : s = 1 → θ = 1) :
    (1 - s) • (q + c) + s • (θ • a + b) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => ⟪u, q⟫) h
  simp only [inner_add_right, inner_smul_right, hc, hb, add_zero, inner_zero_right] at h1
  obtain rfl | hs' := hs.2.eq_or_lt
  · simp [hθ' rfl, ha.ne'] at h1
  · have h2 := mul_pos (sub_pos.2 hs') hq
    have h3 := mul_nonneg hs.1 (mul_nonneg hθ ha.le)
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The spinor of an approximate solution in a tube is near the one of the vortex. -/
theorem exists_norm_sub_orbitSpinor_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}
    [Finite ι] {T : ι → LinearTube e} {κ : ℝ} {q α : ι → ℂ → ℂ}
    {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ∀ i, IsCorrection (T i) κ (q i) (α i) (η i))
    (x : MonopoleFloer.Field Y) (C : ℝ) :
    ∃ D, ∀ ρ, 1 ≤ ρ → ∀ w, IsApproximate T κ q α x η C ρ w → ∀ i p, ‖p.2‖ < (T i).radius / 3 →
      ‖w.2 (T i p) - orbitSpinor (ρ * √(2 * κ) * α i (ρ * p.2))‖ ≤ D := by
  have h1 (i : ι) : ∃ E, ∀ t z, ‖η i t z‖ ≤ E := by
    obtain ⟨c, hc, h2⟩ := (hη i).isDecaying.2
    obtain ⟨E, hE⟩ := h2 0
    refine ⟨|E|, fun t z => ?_⟩
    have h3 := hE (t, z)
    rw [norm_iteratedFDeriv_zero] at h3
    refine h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self E) (Real.exp_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg E) (Real.exp_le_one_iff.2 ?_)))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
  choose E hE using h1
  obtain ⟨E₀, hE₀⟩ := (Set.finite_range E).bddAbove
  refine ⟨C + √(2 * κ) * E₀, fun ρ hρ w hw i p hp => ?_⟩
  have h2 := hw.norm_sub_le i p hp
  have h3 := le_mul_of_one_le_right (norm_nonneg _) hρ |>.trans h2
  have h4 := (WithLp.norm_snd_le _ _).trans h3
  have h5 : (vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2).snd =
      orbitSpinor (ρ * √(2 * κ) * α i (ρ * p.2)) := rfl
  have h6 : ‖(pairValue 0 (η i p.1 (ρ * p.2))).snd‖ ≤ E₀ := by
    refine (norm_pairValue_fst_le _ _).2.1.trans ?_
    rw [PiLp.zero_apply, norm_zero, zero_add]
    exact (PiLp.norm_apply_le _ _).trans ((hE _ _ _).trans (hE₀ (mem_range_self i)))
  rw [WithLp.sub_snd, WithLp.sub_snd, WithLp.smul_snd, h5] at h4
  have h7 := norm_le_norm_add_norm_sub' (w.2 (T i p) - orbitSpinor (ρ * √(2 * κ) * α i (ρ * p.2)))
    (√(2 * κ) • (pairValue 0 (η i p.1 (ρ * p.2))).snd)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h7
  have h8 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (2 * κ))
  have h9 : ‖w.2 (T i p) - orbitSpinor (ρ * √(2 * κ) * α i (ρ * p.2)) -
    √(2 * κ) • (pairValue 0 (η i p.1 (ρ * p.2))).snd‖ ≤ C := h4
  linarith

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} (e : OrientedFrame o)
  {X : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e.toFun}
  {x : MonopoleFloer.Field Y} {κ : ℝ} {d : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- **From a spinor near vortices to sections**: a path without zeros. -/
theorem exists_path_add [Fintype ι] (hX : ∀ y, X y ≠ 0)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : IsVortexSet e.isFrame X v T κ d g η x) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w, IsApproximate T κ (fun i => realConnection (g i))
        (fun i z => z ^ d i * Real.exp (g i z)) x η C ρ w →
      ∀ a b : Y → ℍ[ℝ], Continuous a → Continuous b →
        (∀ y, imQ (v y) * a y = a y * imQ (direction e.isFrame X y)) →
        (∀ y, imQ (v y) * b y = -(b y * imQ (direction e.isFrame X y))) →
        (∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → b (T i p) = 1) →
        (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖a y - x.2 y‖ < 1) →
        ∃ φ : ℝ → Y → ℍ[ℝ], Continuous (fun q : ℝ × Y => φ q.1 q.2) ∧
          (φ 0 = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) ∧
          (∀ y, φ 1 y = a y + b y) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, φ s y ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_norm_sub_orbitSpinor_le h.isCorrection x C
  choose m hm hm' using fun i => ((h.isVortex i).isHolomorphicPair hκ (h.contDiff i) hε).exists_le
  have h0 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  have h1 : Tendsto (fun ρ : ℝ => ρ * √(2 * κ)) atTop atTop := tendsto_id.atTop_mul_const h0
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 (((eventually_ge_atTop 1).and
    (h1.eventually_gt_atTop C)).and (eventually_all.2 fun i => (((tendsto_pow_atTop
      two_ne_zero).comp h1).atTop_mul_const (hm i)).eventually_gt_atTop (D ^ 2)))
  refine ⟨ρ₀, fun ρ hρ w hw a b ha hb hav hbv hb1 hax => ?_⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ := hρ₀ ρ hρ
  let c (y : Y) : ℍ[ℝ] := ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y
  have hc : Continuous c := (continuous_finsetSum _ fun i _ =>
    ((T i).contMDiff_extend_core e.isFrame (h.contDiff i) ρ).continuous).const_smul ε
  have hw' : Continuous w.2 := hw.smooth.2.continuous
  refine ⟨fun s y => (1 - s) • (w.2 y + c y) + s • (max 0 (1 - (1 + D) * (1 - s)) • a y + b y),
    by fun_prop, by simp [c], by simp, fun s hs y => ?_⟩
  by_cases hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)
  · have hyS : y ∉ ⋃ i, (T i).orbit := fun h => by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      refine hy i ⟨p, ?_, rfl⟩
      rw [mem_ofPred_eq, show p.2 = 0 from hp, norm_zero]
      exact div_pos (T i).radius_pos four_pos
    have hn := dotProduct_direction_self e.isFrame X (hX y)
    have hu := h.isVacuum.norm_eq_one y hyS
    have huv := h.isVacuum.imQ_mul y hyS
    have h5 (q : ℍ[ℝ]) (N : ℝ) (hq : ‖q - N • x.2 y‖ < N) : 0 < ⟪x.2 y, q⟫ := by
      have h6 := neg_le_of_abs_le (abs_real_inner_le_norm (x.2 y) (q - N • x.2 y))
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu] at h6
      linarith
    refine path_ne_zero_of_far (u := x.2 y) (h5 _ _ ((hw.norm_vacuum_le y hy).2.trans_lt h3)) ?_
      (h5 _ 1 (by simpa using hax y hy)) (inner_eq_zero_of_imQ_mul hn huv (hbv y)) hs
      (le_max_left _ _) fun hs => by simp [hs]
    rw [inner_smul_right, inner_sum, Finset.sum_eq_zero, mul_zero]
    intro i _
    by_cases hi : y ∈ (T i).image (T i).radius
    · obtain ⟨p, hp, rfl⟩ := hi
      refine inner_eq_zero_of_imQ_mul hn huv ?_
      rw [(T i).extend_apply (fun _ _ => rfl) hp, (h.isAdapted i).field_eq p hp,
        (h.isAdapted i).direction_eq p hp, LinearTube.core]
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · rw [(T i).extend_eq_zero hi, inner_zero_right]
  · push Not at hy
    obtain ⟨i, p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < (T i).radius / 4 := hp
    have hr := (T i).radius_pos
    have h5 : c (T i p) = ((ε * (ρ * √(2 * κ) * Real.exp (g i (ρ * p.2))) : ℝ) : ℍ[ℝ]) := by
      simp only [c]
      rw [sum_extend_apply (F := fun i => (T i).core κ (g i) ρ) hd (fun _ _ => rfl) (by linarith),
        LinearTube.core, (T i).cutoff_eq_one (by linarith), mul_one, ← Quaternion.coe_mul_eq_smul,
        ← Quaternion.coe_mul]
    beta_reduce
    rw [h5, hb1 i p (by linarith)]
    refine path_ne_zero_of_near (hD ρ h2 w hw i p (by linarith)) (by positivity) ?_ ?_ hs
      fun hs => max_eq_left (by linarith)
    · refine (h4 i).trans_le ((mul_le_mul_of_nonneg_left (hm' i (ρ * p.2))
        (sq_nonneg _)).trans_eq ?_)
      rw [← ofReal_mul, ← ofReal_mul, norm_mul ((ρ * √(2 * κ) : ℝ) : ℂ), norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow |ρ * √(2 * κ)|, sq_abs]
      ring
    · have h6 := congrArg QuaternionAlgebra.imI (hav (T i p))
      rw [(h.isAdapted i).field_eq p (by linarith),
        (h.isAdapted i).direction_eq p (by linarith)] at h6
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h6
      linarith

end SeibergWitten.SpinorFlow
