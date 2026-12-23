/-
The spectral flow from vortices along closed orbits to large spinors without zeros.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.SmoothFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.ApproximateCore
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.PairEstimate

/-!
# From vortices to large spinors

At a solution near vortices along closed orbits the spinor vanishes near the orbits. A small
multiple of the second section of each vortex removes the zeros. The spectral flow of the extended
Hessians from the solution to all large multiples of the new spinor is minus the sum of the
Conley-Zehnder indices of the orbits.

## Main result

* `SeibergWitten.SpinorFlow.exists_flow_smul`
-/

open Complex Filter Manifold Manifold3 MonopoleFloer Set SpectralFlow
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.SpinorFlow

section Approximate

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}
  {T : ι → LinearTube e} {κ : ℝ} {q α : ι → ℂ → ℂ} {x : MonopoleFloer.Field Y}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {δ : ℝ}

private theorem pairValue_sub (x y : EuclideanSpace ℂ (Fin 2)) :
    pairValue x y - pairValue x 0 = pairValue 0 y := by
  refine (map_sub pairEquiv (x, y) (x, 0)).symm.trans ?_
  rw [Prod.mk_sub_mk, sub_self, sub_zero]
  rfl

private theorem norm_pairValue_zero (y : EuclideanSpace ℂ (Fin 2)) : ‖pairValue 0 y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pairValue_sq, norm_zero,
    zero_pow two_ne_zero, zero_add]

private theorem norm_snd_pairValue_sq (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖(pairValue x y).snd‖ ^ 2 = ‖x 1‖ ^ 2 + ‖y 1‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Complex.sq_norm, Complex.normSq_apply, pairValue_components]
  ring

/-- In small tubes an approximate solution is close to the vortices. -/
private theorem eventually_norm_sub_le [Finite ι] (hq : ∀ i, ∃ B, ∀ z, ‖q i z‖ ≤ B)
    (hη : ∀ i, IsDecaying (η i)) (hδ : 0 < δ) (C R : ℝ) :
    ∀ᶠ ρ : ℝ in atTop, ∀ w, IsApproximate T κ q α x η C ρ w → ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ →
      ‖extendedSection (0, w) (T i p) -
        pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0‖ ≤ δ * ρ := by
  suffices h : ∀ i, ∀ᶠ ρ : ℝ in atTop, ∀ w, IsApproximate T κ q α x η C ρ w →
      ∀ p : ℝ × ℂ, ‖p.2‖ < R / ρ → ‖extendedSection (0, w) (T i p) -
        pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0‖ ≤ δ * ρ from
    (eventually_all.2 h).mono fun ρ h w hw i => h i w hw
  intro i
  obtain ⟨B, hB⟩ := hq i
  obtain ⟨N, hN⟩ := (T i).exists_norm_le
  obtain ⟨-, c, hc, hc'⟩ := hη i
  obtain ⟨E, hE⟩ := hc' 0
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hN0 := (norm_nonneg _).trans (hN 0).2
  set K := |C| + (2 * B * N * |R| + N) + √(2 * κ) * |E|
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (K / δ),
    eventually_gt_atTop (|R| / ((T i).radius / 3))] with ρ hρ1 hρK hρR w hw p hp
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ1
  have hr : 0 < (T i).radius / 3 := by linarith [(T i).radius_pos]
  rw [div_lt_iff₀ hr] at hρR
  rw [div_le_iff₀ hδ] at hρK
  have h1 := hw.norm_sub_le i p (hp.trans_le ((div_le_iff₀ hρ).2 (by linarith [le_abs_self R])))
  have hz : ‖p.2‖ ≤ |R| / ρ := hp.le.trans (by gcongr; exact le_abs_self R)
  have h2 : ‖vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
      pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0‖ ≤ 2 * B * N * |R| + N := by
    rw [vortexSection, pairValue_sub, norm_pairValue_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (norm_nonneg _), norm_mul, norm_I,
      one_mul, norm_real]
    refine (norm_add_le _ _).trans (add_le_add ((abs_re_le_norm _).trans ?_) ?_)
    · rw [norm_mul, RCLike.norm_conj, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hρ.le) (norm_flow_le (hN p.1).1
        (hN p.1).2 hz) (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    · rw [norm_div, Real.norm_ofNat]
      exact (half_le_self (norm_nonneg _)).trans (hN p.1).1
  have h3 : ‖√(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2))‖ ≤ √(2 * κ) * |E| := by
    rw [norm_smul, norm_pairValue_zero, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have h4 := hE (p.1, ρ * p.2)
    rw [norm_iteratedFDeriv_zero] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_right (le_abs_self E) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg E) (Real.exp_le_one_iff.2 ?_)))
    have := norm_nonneg (ρ * p.2 : ℂ)
    nlinarith
  have h5 := norm_add₃_le (a := extendedSection (0, w) (T i p) -
    vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
      √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2)))
    (b := vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
      pairValue !₂[ρ * q i (ρ * p.2), ρ * √(2 * κ) * α i (ρ * p.2)] 0)
    (c := √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2)))
  have h6 := (le_mul_of_one_le_right (norm_nonneg _) hρ1).trans (h1.trans (le_abs_self C))
  refine (congrArg norm (by abel)).trans_le (h5.trans ?_)
  linarith

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The distance from the model pairs grows at most like the multiples of the spinor. -/
private theorem norm_smul_sub_le (a : Y → Fin 3 → ℝ) (φ : Y → ℍ[ℝ]) (y : Y) (z α β : ℂ) {s : ℝ}
    (hs : 1 ≤ s) : ‖extendedSection (0, a, s • φ) y - pairValue !₂[z, s * α] !₂[0, s * β]‖ ≤
      s * ‖extendedSection (0, a, φ) y - pairValue !₂[z, α] !₂[0, β]‖ := by
  have h1 : (extendedSection (0, a, s • φ) y - pairValue !₂[z, s * α] !₂[0, s * β]).snd =
      s • (extendedSection (0, a, φ) y - pairValue !₂[z, α] !₂[0, β]).snd := by
    have h0 : (pairValue !₂[z, s * α] !₂[0, s * β]).snd =
        s • (pairValue !₂[z, α] !₂[0, β]).snd := by ext <;> simp [pairValue_components]
    exact (congrArg (s • φ y - ·) h0).trans (smul_sub s (φ y) _).symm
  have h2 : (extendedSection (0, a, s • φ) y - pairValue !₂[z, s * α] !₂[0, s * β]).fst =
      (extendedSection (0, a, φ) y - pairValue !₂[z, α] !₂[0, β]).fst := rfl
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, h1, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_add]
  gcongr
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs)

/-- In small tubes an approximate solution with the cores of its vortices is near pairs without
zeros. -/
private theorem eventually_norm_sub_pairValue_le [Fintype ι] {d : ι → ℕ} {g : ι → ℂ → ℝ} {ε : ℝ}
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hq : ∀ i, ∃ B, ∀ z, ‖realConnection (g i) z‖ ≤ B) (hη : ∀ i, IsDecaying (η i)) (hδ : 0 < δ)
    (C R : ℝ) : ∀ᶠ ρ : ℝ in atTop, ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w → ∀ φ : Y → ℍ[ℝ],
      (φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) → ∀ i, ∀ p : ℝ × ℂ,
        ‖p.2‖ < R / ρ → ‖extendedSection (0, w.1, φ) (T i p) -
          pairValue !₂[ρ * realConnection (g i) (ρ * p.2),
            ρ * √(2 * κ) * ((ρ * p.2) ^ d i * Real.exp (g i (ρ * p.2)))]
            !₂[0, ρ * √(2 * κ) * (ε * Real.exp (g i (ρ * p.2)))]‖ ≤ δ * ρ := by
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i =>
    eventually_gt_atTop (R / ((T i).radius / 3)), eventually_norm_sub_le (T := T)
      (κ := κ) (x := x) (η := η) (α := fun i z => z ^ d i * Real.exp (g i z)) hq hη hδ C R]
        with ρ hρ a0 a1 w hw φ hφ i p hp
  have hr : 0 < (T i).radius / 3 := by linarith [(T i).radius_pos]
  have hp' : ‖p.2‖ < (T i).radius / 3 := hp.trans ((div_lt_comm₀ hr hρ).1 (a0 i))
  have b1 : √(2 * κ) • pairValue 0 ((ε * ρ * (T i).cutoff p.2) •
      !₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)]) =
        pairValue 0 !₂[0, ρ * √(2 * κ) * (ε * Real.exp (g i (ρ * p.2)))] := by
    have b2 (y : EuclideanSpace ℂ (Fin 2)) :
        √(2 * κ) • pairValue 0 y = pairValue 0 (√(2 * κ) • y) :=
      (map_smul pairEquiv (√(2 * κ)) ((0 : EuclideanSpace ℂ (Fin 2)), y)).symm.trans
        (congrArg (fun x => pairValue x (√(2 * κ) • y)) (smul_zero _))
    rw [(T i).cutoff_eq_one hp'.le, b2]
    congr 1
    ext k
    fin_cases k
    · simp
    · simp
      ring
  rw [extendedSection_add_core hd hφ (by linarith), b1,
    ← pairValue_sub !₂[ρ * realConnection (g i) (ρ * p.2),
      ρ * √(2 * κ) * ((ρ * p.2) ^ d i * Real.exp (g i (ρ * p.2)))]]
  refine (congrArg norm ?_).trans_le (a1 w hw i p hp)
  abel

end Approximate

variable (D : SliceDatum) {c : MonopoleFloer.Field D.Slice} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube D.frame} {v b : D.Slice → Fin 3 → ℝ} {κ : ℝ} {d : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field D.Slice}
  {Φ : ι → ℝ → ℂ →L[ℝ] ℂ}

/-- **From vortices to large spinors without zeros.** -/
theorem exists_flow_smul (hq : D.perturbation = fun _ => c)
    (hT : ∀ i, (T i).IsAdapted D.isLocalFrameOn D.field v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hr : ∀ i z w, ‖z‖ = ‖w‖ → g i z = g i w)
    (h : ∀ i, IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z))
    (hη : ∀ i, IsCorrection (T i) κ (realConnection (g i)) (fun z => z ^ d i * Real.exp (g i z))
      (η i)) (hell : ∀ i, d i ≤ 1 ∨ (T i).shear = 0 ∧ ∃ ν, ∀ t, (T i).rotation t = ν)
    (hΦ0 : ∀ i, Φ i 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ i t z, HasDerivAt (fun s => Φ i s z)
      (VortexLine.flow ((T i).rotation t) ((T i).shear t) (Φ i t z)) t)
    (hN : ∀ i, ∀ k ∈ Finset.Icc 1 (d i), ∀ z, Φ i (k * (T i).period) z = z → z = 0) (C : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w → ∀ φ : D.Slice → ℍ[ℝ],
      (φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) →
        (∀ y, φ y ≠ 0) ∧ ∀ s : ℝ, 1 ≤ s → D.flow w (w.1, s • φ) =
          -∑ i, ∑ k ∈ Finset.Icc 1 (d i), conleyZehnderIndex (Φ i) (k * (T i).period) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨ε₁, hε₁, h10⟩ :=
    exists_flow_add_core D (x := x) hq hT hd hκ hg hr h hη hell hΦ0 hΦ hN C
  obtain ⟨ε₂, hε₂, hA⟩ :=
    exists_eventually_le_norm (x := x) (η := η) D.isLocalFrameOn hκ hg h C
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' => ?_⟩
  obtain ⟨ρ₁, h10⟩ := h10 ε hε (hε'.trans (min_le_left _ _))
  have hp := fun i => (h i).isHolomorphicPair hκ (hg i) hε
  obtain ⟨ε₃, R₁, hε₃, h9⟩ :=
    exists_le_sliceOperator_of_isHolomorphicPair hT hd hκ hp hn D.field_ne_zero
  choose m hm hm' using fun i => (hp i).exists_le
  obtain ⟨μ, hμ, hμm⟩ : ∃ μ, 0 < μ ∧ ∀ i, μ ≤ m i :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (eventually_all.2 fun i =>
      nhdsWithin_le_nhds (eventually_le_nhds (hm i)))).exists
  obtain ⟨δ, hδ, hδε, hδμ⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε₃ ∧ δ < √(2 * κ) * √μ :=
    ⟨min ε₃ (√(2 * κ) * √μ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt
      (half_lt_self (by positivity))⟩
  obtain ⟨R, hA, hR⟩ := ((hA δ hδ).and (eventually_ge_atTop R₁)).exists
  obtain ⟨c', ρ₂, hc', h9⟩ := h9 R hR
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂, eventually_gt_atTop 0, hA,
    eventually_norm_sub_pairValue_le (d := d) (κ := κ) (x := x) (ε := ε) hd
      (fun i => (hp i).exists_norm_le.imp fun B hB z => (hB z).1) (fun i => (hη i).isDecaying) hδ C
      (2 * R)] with ρ hρ1 hρ2 hρ hA h1 w hw φ hφ
  obtain ⟨hs, h2⟩ := hA w hw ε hε.le (hε'.trans (min_le_right _ _)) φ hφ
  replace h1 := h1 w hw φ hφ
  have hφs (s : ℝ) : IsSmoothField (w.1, s • φ) :=
    ⟨hw.smooth.1, (contDiff_const_smul s).comp_contMDiff hs⟩
  have key (s : ℝ) (hs1 : 1 ≤ s) (V) :
      c' * (s * ρ) * ‖V‖ ≤ ‖sliceOperator hn isSmoothMap_zero (hφs s) V‖ := by
    refine h9 ρ s hρ2 hs1 _ _ V (fun i p hp => ?_) fun y hy => ?_
    · have b1 := (norm_smul_sub_le w.1 φ (T i p) (ρ * realConnection (g i) (ρ * p.2))
        (ρ * √(2 * κ) * ((ρ * p.2) ^ d i * Real.exp (g i (ρ * p.2))))
          (ρ * √(2 * κ) * (ε * Real.exp (g i (ρ * p.2)))) hs1).trans
            (mul_le_mul_of_nonneg_left (h1 i p hp) (by positivity))
      simp only [← mul_assoc] at b1 ⊢
      refine b1.trans ?_
      rw [mul_comm s]
      gcongr
    · obtain ⟨b1, b2, b3⟩ := h2 y hy
      refine ⟨?_, b2.trans (mul_le_mul hδε (le_mul_of_one_le_left hρ.le hs1) hρ.le hε₃.le),
        fun k => ?_⟩
      · refine le_of_le_of_eq ?_ (norm_smul s (φ y)).symm
        rw [Real.norm_of_nonneg (by positivity), mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left b1 (by positivity)
      · have b4 := frameDeriv_clm_apply D.frame k (s • ContinuousLinearMap.id ℝ ℍ[ℝ])
          (hs.mdifferentiableAt (x := y) (by simp))
        refine (congrArg norm b4).trans_le ((norm_smul s _).trans_le ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (b3 k) (zero_le_one.trans hs1)).trans ?_
        have b5 : 0 ≤ s * ρ ^ 2 := by positivity
        have b6 := mul_le_mul hδε (le_mul_of_one_le_left b5 hs1) b5 hε₃.le
        linarith
  refine ⟨fun y hy => ?_, fun s hs1 => ?_⟩
  · by_cases hy' : ∀ i, y ∉ (T i).image (R / ρ)
    · have b1 := (h2 y hy').1
      rw [hy, norm_zero] at b1
      have : 0 < ρ * √(2 * κ) / 2 := by positivity
      linarith
    · push Not at hy'
      obtain ⟨i, p, hp : ‖p.2‖ < R / ρ, rfl⟩ := hy'
      have hR0 := (div_pos_iff_of_pos_right hρ).1 ((norm_nonneg _).trans_lt hp)
      have b1 := (WithLp.norm_snd_le _ _).trans
        (h1 i p (hp.trans_le (div_le_div_of_nonneg_right (by linarith) hρ.le)))
      have b2 := norm_snd_pairValue_sq !₂[ρ * realConnection (g i) (ρ * p.2),
        ρ * √(2 * κ) * ((ρ * p.2) ^ d i * Real.exp (g i (ρ * p.2)))]
          !₂[0, ρ * √(2 * κ) * (ε * Real.exp (g i (ρ * p.2)))]
      rw [show (extendedSection (0, w.1, φ) (T i p) - _).snd = φ (T i p) - _ from rfl, hy, zero_sub,
        norm_neg] at b1
      have b3 := b2.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) b1 2)
      have b4 : ‖(ρ * √(2 * κ) : ℂ)‖ = ρ * √(2 * κ) := by
        rw [← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul (ρ * √(2 * κ) : ℂ), b4,
        mul_pow (ρ * √(2 * κ)), ← mul_add] at b3
      have b5 : (√(2 * κ) * √μ * ρ) ^ 2 ≤ (δ * ρ) ^ 2 := by
        refine le_trans ?_ ((mul_le_mul_of_nonneg_left ((hμm i).trans (hm' i _))
          (by positivity)).trans b3)
        rw [mul_pow, mul_pow, Real.sq_sqrt hμ.le]
        exact le_of_eq (by ring)
      exact hδμ.not_ge
        (le_of_mul_le_mul_right ((sq_le_sq₀ (by positivity) (by positivity)).1 b5) hρ)
  · have b0 (t : ℝ) : AffineMap.lineMap (w.1, φ) (w.1, s • φ) t =
        (w.1, (AffineMap.lineMap 1 s t : ℝ) • φ) := by
      simp only [AffineMap.lineMap_apply_module]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst]
        module
      · simp only [Prod.snd_add, Prod.smul_snd]
        module
    have b1 (t : ℝ) : IsSmoothField (AffineMap.lineMap (w.1, φ) (w.1, s • φ) t) := b0 t ▸ hφs _
    have b2 := D.isSpectralFlow_flow hq (x := (w.1, φ)) (y := (w.1, s • φ))
      ⟨hw.smooth.1, hs⟩ (hφs s) b1
    have b3 := b2.eq_zero_of_forall_eigenspace_zero fun t ht => by
      have c1 := (convex_Ici (1 : ℝ)).lineMap_mem self_mem_Ici hs1 ht
      have c2 : ∀ x (hx : IsSmoothField x), x = (w.1, (AffineMap.lineMap 1 s t : ℝ) • φ) →
          ∀ V, sliceOperator hn isSmoothMap_zero hx V = 0 → V = 0 := by
        rintro _ hx rfl V hV
        have c3 := key _ c1 V
        rw [hV, norm_zero] at c3
        exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right c3
          (mul_pos hc' (mul_pos (zero_lt_one.trans_le c1) hρ)))
      rw [eigenspace_toPMap, Module.End.eigenspace_zero, LinearMap.ker_eq_bot']
      exact c2 _ (b1 t) (b0 t)
    have b4 := h10 ρ hρ1 w hw
    rw [← hφ] at b4
    rw [← SliceDatum.flow_add hw.smooth (y := (w.1, φ)) ⟨hw.smooth.1, hs⟩ (hφs s), b3, add_zero, b4]

end SeibergWitten.SpinorFlow
