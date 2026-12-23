/-
The length of the solutions near ends with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetComparison
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeLimit
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel

/-!
# Solutions far out in a tube

Far out in a tube with many sheets the length of a solution `P exp g` of the curvature equation is
that of the radial vortex on the core.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.eventually_abs_norm_endSection_sub_le`: the length.
* `SeibergWitten.VortexEnd.IsSheets.eventually_exists_orbitSpinor`: spinors near a solution.
-/

open Complex Filter Manifold MonopoleFloer Polynomial SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Exponentials of powers are small. -/
theorem tendsto_pow_mul_exp_neg_mul_rpow {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (n : ℕ) :
    Tendsto (fun ρ : ℝ => ρ ^ n * Real.exp (-(c * ρ ^ r))) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r⁻¹ * n) c hc).comp
    (tendsto_rpow_atTop hr)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with ρ hρ
  simp [Real.rpow_mul (Real.rpow_nonneg hρ r), Real.rpow_rpow_inv hρ hr.ne']

variable {τ φ S κ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The radial vortices are given by the potentials of the powers. -/
theorem _root_.SeibergWitten.VortexLine.IsRadialVortex.potential_eq {g : ℂ → ℝ}
    (h : IsRadialVortex κ m g) (hκ : 0 < κ) : potential κ (X ^ m) = g :=
  PlaneVortex.potential_eq hκ (monic_X_pow m) h.contDiff (by simpa using h.isVortex)

/-- **Far out in a tube with many sheets** the length of a solution is that of the radial vortex, up
to powers of the width. -/
theorem IsSheets.eventually_abs_norm_endSection_sub_le (ha : IsSheets τ φ S a) (hτ : 0 < τ)
    (hκ : 0 < κ) (S' ε : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ ρ in atTop, ∀ g : ℂ → ℂ → ℝ, IsNearPotential κ ρ τ φ S' ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S' (sheetPolynomial ρ a) g → ∀ b w : ℂ, ρ ^ r ≤ b.re →
        |‖endSection (sheetPolynomial ρ a) g b w‖ -
          ‖w‖ ^ m * Real.exp (potential κ (X ^ m) w)| ≤ δ / ρ ^ n := by
  obtain ⟨S₁, -, h1⟩ := ha.exists_abs_sub_le hτ hκ
  obtain ⟨S₂, C₂, c₂, -, hc₂, h2⟩ := ha.exists_isEndVortex hτ hκ one_pos
  obtain ⟨c₁, C₁, hc₁, h1⟩ := h1 (max ε 1)
  obtain ⟨c₃, C₃, S₃, hc₃, hC₃, -, h3⟩ := ha.exists_norm_le hτ
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  have hK (w : ℂ) : Real.exp (potential κ (X ^ m) w) * (1 + ‖w‖) ^ m ≤ K := by
    simpa using (hK 0 w).2
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ _).trans (hK 0)
  -- the errors
  have e1 : Tendsto (fun ρ : ℝ => |C₁| * (ρ ^ n * Real.exp (-(c₁ * ρ ^ (1 : ℝ)))) +
      |C₂| * (ρ ^ (n + 1) * Real.exp (-(c₂ * ρ ^ r)))) atTop (𝓝 (|C₁| * 0 + |C₂| * 0)) :=
    ((tendsto_pow_mul_exp_neg_mul_rpow one_pos hc₁ n).const_mul _).add
      ((tendsto_pow_mul_exp_neg_mul_rpow hr hc₂ (n + 1)).const_mul _)
  have e2 : Tendsto (fun ρ : ℝ => C₃ * (ρ ^ (n + 1) * Real.exp (-(c₃ * ρ ^ r)))) atTop
      (𝓝 (C₃ * 0)) := (tendsto_pow_mul_exp_neg_mul_rpow hr hc₃ (n + 1)).const_mul _
  simp only [mul_zero, add_zero, Real.rpow_one] at e1 e2
  have hd : 0 < δ / (2 * (K + 1) * (m + 1)) := by positivity
  have hmin {ρ x : ℝ} (hρ : 1 < ρ) (hx : 0 ≤ x) (h : ρ ^ n * x ≤ min 1 (δ / (2 * (K + 1) *
      (m + 1)))) : x ≤ min 1 (δ / ρ ^ n / (2 * (K + 1) * (m + 1))) := by
    have hρ' := one_le_pow₀ hρ.le (n := n)
    obtain ⟨h1, h2⟩ := le_min_iff.1 h
    refine le_min ((le_mul_of_one_le_left hx hρ').trans h1) ?_
    rwa [div_right_comm, le_div_iff₀' (by positivity)]
  filter_upwards [eventually_gt_atTop 1, (tendsto_rpow_atTop hr).eventually_gt_atTop
    (max (max S₁ S₂) (max S₃ S') + 1), e1.eventually_le_const (lt_min one_pos hd),
    e2.eventually_le_const (lt_min one_pos hd)] with ρ hρ hS h4 h5 g hg hgΔ b w hb
  have hρ0 : 0 < ρ := one_pos.trans hρ
  replace h4 := hmin hρ (x := |C₁| * Real.exp (-(c₁ * ρ)) + |C₂| * (ρ * Real.exp (-(c₂ * ρ ^ r))))
    (by positivity) (le_of_eq_of_le (by ring) h4)
  replace h5 := hmin hρ (x := C₃ * (ρ * Real.exp (-(c₃ * ρ ^ r)))) (by positivity)
    (le_of_eq_of_le (by ring) h5)
  replace hd : 0 < δ / ρ ^ n / (2 * (K + 1) * (m + 1)) := by positivity
  generalize δ / ρ ^ n = δ at h4 h5 hd ⊢
  have hS' := lt_sub_iff_add_lt.2 (hS.trans_le hb)
  simp only [max_lt_iff] at hS'
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hS'
  obtain ⟨g₂, hg₂, hg₂Δ, hle⟩ := h2 ρ hρ.le
  -- the distance to the potential
  have h6 : |g b w - potential κ (X ^ m) w| ≤ min 1 (δ / (2 * (K + 1) * (m + 1))) := by
    have hnear {S ε : ℝ} {g : ℂ → ℂ → ℝ} {b w : ℂ}
        (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) (hb : S < b.re) :
        ContDiffAt ℝ 2 (fun p : ℂ × ℂ => g p.1 p.2) (b, w) ∧
          |g b w - potential κ (sheetPolynomial ρ a b) w| ≤ ε := by
      refine ⟨(hg.contDiffOn.contDiffAt ((isOpen_lt continuous_const
        (continuous_re.comp continuous_fst)).mem_nhds hb)).of_le ENat.LEInfty.out, ?_⟩
      have h := hg.norm_le 0 b w zero_le_two hb
      rwa [norm_iteratedFDeriv_zero, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hρ0.ne')] at h
    have h7 := (h1 ρ ρ 0 ![g, g₂] b w hρ.le hρ fun b' w' hb' => ?_).1
    · have h8 := (hle b w (by linarith)).1
      have h9 : Real.exp (-(c₂ * b.re)) ≤ Real.exp (-(c₂ * ρ ^ r)) := by gcongr
      refine (abs_sub_le _ (g₂ b w) _).trans (le_trans (add_le_add (h7.trans ?_) (h8.trans ?_)) h4)
      · rw [zero_add]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      · rw [mul_assoc]
        exact mul_le_mul (le_abs_self _) (by gcongr) (by positivity) (abs_nonneg _)
    · have h8 : ‖b' - b‖ ≤ 1 := by
        have h9 : ρ ^ 2 * ‖b' - b‖ ^ 2 ≤ ρ ^ 2 * 1 := by linarith [sq_nonneg ‖w' - w‖]
        exact (sq_le_one_iff₀ (norm_nonneg _)).1 (le_of_mul_le_mul_left h9 (by positivity))
      have h9 := (abs_le.1 ((abs_re_le_norm (b' - b)).trans h8)).1
      rw [sub_re] at h9
      refine ⟨by linarith, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · obtain ⟨k1, k2⟩ := hnear (w := w') hg (b := b') (by linarith)
        exact ⟨k1, k2.trans (le_max_left _ _), by
          simp [hgΔ b' w' (by linarith)]⟩
      · obtain ⟨k1, k2⟩ := hnear (w := w') hg₂ (b := b') (by linarith)
        exact ⟨k1, k2.trans (le_max_right _ _), by
          simp [hg₂Δ b' w' (by linarith)]⟩
  -- the polynomial
  have h7 (i : Fin m) : ‖(ρ : ℂ) * a i b‖ ≤ C₃ * (ρ * Real.exp (-(c₃ * ρ ^ r))) := by
    have h8 : Real.exp (-(c₃ * b.re)) ≤ Real.exp (-(c₃ * ρ ^ r)) := by gcongr
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((h3 i b (by linarith)).trans (by gcongr)) hρ0.le
  have h5' := h5.trans (min_le_left _ _)
  have h8 : ‖∏ i, (w - ρ * a i b)‖ ≤ (1 + ‖w‖) ^ m := by
    rw [norm_prod]
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (norm_sub_le _ _).trans
      ((add_le_add_right ((h7 i).trans h5') _).trans_eq (add_comm _ _))).trans_eq ?_
    simp
  have h9 := norm_prod_sub_pow_le (w := w) (M := 1 + ‖w‖) (by simp) h7 (by linarith)
  have heval : (sheetPolynomial ρ a b).eval w = ∏ i, (w - ρ * a i b) := by
    simp [sheetPolynomial, eval_prod]
  have h10 := (abs_norm_sub_norm_le _ _).trans h9
  rw [norm_pow] at h10
  have h11 := Real.abs_exp_sub_one_le (h6.trans (min_le_left _ _))
  rw [endSection, heval, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  set D := δ / (2 * (K + 1) * (m + 1)) with hD
  set E := Real.exp (potential κ (X ^ m) w)
  set A := ‖∏ i, (w - ρ * a i b)‖
  have h12 : A * Real.exp (g b w) - ‖w‖ ^ m * E =
      A * E * (Real.exp (g b w - potential κ (X ^ m) w) - 1) + (A - ‖w‖ ^ m) * E := by
    have : Real.exp (g b w) = E * Real.exp (g b w - potential κ (X ^ m) w) := by
      rw [← Real.exp_add, add_sub_cancel]
    rw [this]
    ring
  have hE : 0 < E := Real.exp_pos _
  have h13 : A * E ≤ K :=
    (mul_comm A E).trans_le ((mul_le_mul_of_nonneg_left h8 hE.le).trans (hK w))
  have h14 : |A - ‖w‖ ^ m| * E ≤ m * D * K := by
    refine (mul_le_mul_of_nonneg_right (h10.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h5.trans (min_le_right _ _)) m.cast_nonneg) (by positivity)))
      hE.le).trans ?_
    rw [mul_assoc, mul_comm _ E]
    exact mul_le_mul_of_nonneg_left (hK w) (by positivity)
  have h15 : D * (2 * (K + 1) * (m + 1)) = δ := div_mul_cancel₀ _ (by positivity)
  rw [h12]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (A * E), abs_mul (A - _) E, abs_of_nonneg (by positivity : 0 ≤ A * E), abs_of_pos hE]
  have h16 := mul_le_mul h13 (h11.trans (mul_le_mul_of_nonneg_left (h6.trans (min_le_right _ _))
    zero_le_two)) (abs_nonneg _) hK0
  nlinarith [mul_nonneg hd.le hK0, mul_nonneg hd.le (m.cast_nonneg (α := ℝ))]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {ς ν : ℝ}

/-- **Fields near a solution in a tube** have the length of the radial vortex far out. -/
theorem IsSheets.eventually_exists_orbitSpinor (hT : T.IsAdapted he u v b₀) (hκ : 0 < κ)
    (hς : ς = 1 ∨ ς = -1) (ha : IsSheets T.period (ς * ν * T.period) S a) {g₀ : ℂ → ℝ}
    (hg₀ : IsRadialVortex κ m g₀) (S' ε : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (n : ℕ) :
    ∀ᶠ ρ in atTop, ∀ g : ℂ → ℂ → ℝ,
      IsNearPotential κ ρ T.period (ς * ν * T.period) S' ε (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S' (sheetPolynomial ρ a) g → ∀ {d K : ℝ} {R : Set (ℝ × ℝ × ℂ)}
        {A φ : ℝ → Y → ℍ[ℝ]}, IsNearTubeField he u T κ ν ρ d K R
          (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ →
        ∀ (t : ℝ) (p : ℝ × ℂ), ρ ^ r ≤ t → (ς * t, p) ∈ R → ‖p.2‖ < T.radius → ∃ z : ℂ,
          |‖z‖ - (ρ * ‖p.2‖) ^ m * Real.exp (g₀ (ρ * p.2))| ≤ δ / ρ ^ n ∧
            ‖φ (ς * t) (T p) - (ρ * √(2 * κ)) • orbitSpinor z‖ ≤ d := by
  filter_upwards [ha.eventually_abs_norm_endSection_sub_le T.period_pos hκ S' ε hr hδ n,
    eventually_gt_atTop 0] with ρ h1 hρ g hg hgΔ d K R A φ h t p ht hR hp
  obtain ⟨k, θ, -, -, -, -, h⟩ := h
  have h2 (x y : ℝ) : ‖exp (x * y * I)‖ = 1 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  set b : ℂ := ς * ⟨ς * t, p.1⟩ with hb
  set w : ℂ := ρ * exp (-(ν * p.1 * I)) * p.2 with hw
  have hb' : b.re = t := by
    rw [hb, re_ofReal_mul, ← mul_assoc, show ς * ς = 1 by obtain rfl | rfl := hς <;> norm_num,
      one_mul]
  have hw' : ‖w‖ = ρ * ‖p.2‖ := by
    rw [hw, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hρ.le, exp_neg, norm_inv, h2,
      inv_one, mul_one]
  refine ⟨exp (θ (ς * t) (T p) * I) * (exp (k * p.1 * I) *
    endSection (sheetPolynomial ρ a) g b w), ?_, ((h _ _ hR).2).trans' ?_⟩
  · have h3 := h1 g hg hgΔ b w (ht.trans_eq hb'.symm)
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, h2, one_mul]
    rwa [hg₀.potential_eq hκ, hg₀.eq_of_norm_eq w (ρ * p.2) (by
      rw [hw', norm_mul, norm_real, Real.norm_of_nonneg hρ.le]), hw'] at h3
  · refine le_of_eq (congrArg (fun q => ‖_ - q‖) ?_)
    rw [tubeSpinor, hT.direction_eq p hp, smul_orbitSpinor, smul_orbitSpinor,
      spinorSMul_orbitSpinor, mul_left_comm]
    rfl

end SeibergWitten.VortexEnd
