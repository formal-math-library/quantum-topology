/-
The zeros of paths near sheets in the tube of a closed orbit, from winding numbers.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetRoots

/-!
# Zeros near sheets, from winding numbers

In the tube of a closed orbit several sheets are given, which are equal or apart from each other. If
the part of a path along the field is small only near the sheets, then its winding numbers on all
circles in the fibres are determined by those on one small circle about each sheet.

## Main result

* `SeibergWitten.VortexPosition.hasRootsNear_tubeSection`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Manifold Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (imQ_mul_orbitSpinor norm_orbitSpinor orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0)

include hdir hn hT

/-- **The number of zeros** of a path on a disc in a fibre of the tube is a winding number. -/
theorem exists_isDiscCount_tubeSection {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) {R : ℝ} (hR0 : 0 < R) (hR : R < T.radius) :
    ∃ C G, IsDiscCount (smallSet he u (fun _ => ![1, 0, 0]) z) C ∧
      ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G ∧
      (∀ c x : ℂ, ‖x‖ ≤ R → (G (c, x) ∈ smallSet he u (fun _ => ![1, 0, 0]) z ↔
        ‖tubeSection he u T ν z (c, x)‖ ^ 2 < 3 / 4)) ∧
      ∀ (c y : ℂ) (s : ℝ), 0 ≤ s → closedBall y s ⊆ closedBall 0 R →
        (∀ x, ‖x - y‖ = s → 3 / 4 ≤ ‖tubeSection he u T ν z (c, x)‖ ^ 2) →
          HasWinding (fun t => tubeSection he u T ν z (c, y + s * exp (2 * Real.pi * t * I))) 1
            (C fun ζ => G (c, y + s * ζ)) := by
  have hv1 (y : Y) : (fun _ => ![1, 0, 0] : Y → Fin 3 → ℝ) y ⬝ᵥ ![1, 0, 0] = 1 := by simp
  obtain ⟨τ, hτ⟩ := exists_isWindingForm (he := he) (u := u) (v := fun _ => ![1, 0, 0]) hdir hn
    contMDiff_const hz
  obtain ⟨C, hC, -, hCw⟩ := hτ.exists_isDiscCount hdir hn contMDiff_const hv1 hz
  obtain ⟨G, hG, hGR⟩ := T.exists_contMDiff_eq_flatBox ν hR0 hR
  have hmem (c x : ℂ) (hx : ‖x‖ ≤ R) : G (c, x) ∈ smallSet he u (fun _ => ![1, 0, 0]) z ↔
      ‖tubeSection he u T ν z (c, x)‖ ^ 2 < 3 / 4 := by
    rw [tubeSection, norm_lineCoordinate_flatBox hn hv1 hT z (c := (c, x)) (hx.trans_lt hR),
      (hGR _ _ hx).self_of_nhds]
    rfl
  refine ⟨C, G, hC, hG, hmem, fun c y s hs hy hb => ?_⟩
  have hy1 {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) : ‖y + s * ζ‖ ≤ R := by
    refine mem_closedBall_zero_iff.1 (hy ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hζ
  have h1 := hCw (fun ζ => G (c, y + s * ζ)) (orbitSpinor 1) (hG.comp (contDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff) (fun ζ hζ h => ?_)
      fun ζ hζ => ?_
  · have h2 (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ ≤ 1 := by
      exact_mod_cast (norm_exp_ofReal_mul_I (2 * Real.pi * t)).le
    simp only [(hGR _ _ (hy1 (h2 _))).self_of_nhds] at h1
    exact h1
  · refine (hb _ ?_).not_gt ((hmem _ _ (hy1 hζ.le)).1 h)
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hs, hζ, mul_one]
  · have h2 := (LinearTube.norm_exp_mul_snd ν (c, y + s * ζ)).trans_lt ((hy1 hζ).trans_lt hR)
    rw [(hGR _ _ (hy1 hζ)).self_of_nhds, LinearTube.flatBox, hT.direction_eq (_, _) h2]
    exact alphaPart_ne_zero_of_near (by simp) (by simp) (by simp) (by simp [norm_orbitSpinor])
      (imQ_mul_orbitSpinor 1) (by simp) (by simp)

/-- **Winding numbers add up**: on a large circle we see the zeros on smaller discs. -/
theorem exists_hasWinding_tubeSection {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) {ι : Type*} [Fintype ι] {y : ι → ℂ} {c : ℂ} {s R : ℝ}
    (hs : 0 < s) (hR : R ∈ Ioo 0 T.radius) (hy : ∀ i, ‖y i‖ + s < R)
    (hsep : Pairwise fun i j => 2 * s < ‖y i - y j‖) (hZ : ∀ x, ‖x‖ ≤ R →
      ‖tubeSection he u T ν z (c, x)‖ ^ 2 < 3 / 4 → ∃ i, ‖x - y i‖ < s) :
    ∃ m : ι → ℤ, (∀ i, HasWinding (fun t => tubeSection he u T ν z
      (c, y i + s * exp (2 * Real.pi * t * I))) 1 (m i)) ∧
      HasWinding (fun t => tubeSection he u T ν z (c, R * exp (2 * Real.pi * t * I))) 1
        (∑ i, m i) := by
  classical
  obtain ⟨C, G, hC, hG, hmem, hw⟩ := exists_isDiscCount_tubeSection hdir hn hT (ν := ν) hz hR.1 hR.2
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.1.ne'
  have hR1 : 0 < R⁻¹ := inv_pos.2 hR.1
  refine ⟨fun i => C fun ζ => G (c, y i + s * ζ), fun i => hw c (y i) s hs.le
    (closedBall_subset_closedBall' (by linarith [hy i, dist_zero_right (y i)])) fun x hx =>
      not_lt.1 fun h => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hZ x (by linarith [hy i, norm_le_norm_add_norm_sub' x (y i)]) h
    by_cases hij : i = j
    · exact hj.ne (hij ▸ hx)
    · have h1 := norm_sub_le (x - y j) (x - y i)
      rw [sub_sub_sub_cancel_left] at h1
      linarith [hsep hij]
  · let f (i : ι) : ℂ × ℝ := (R⁻¹ * y i, R⁻¹ * s)
    have hf : Function.Injective f := fun i j h => by
      by_contra hij
      have h1 := mul_left_cancel₀ (by simpa using hR0) (congrArg Prod.fst h)
      have h2 := hsep hij
      simp only [h1, sub_self, norm_zero] at h2
      linarith
    have hd (i : ι) (x : ℂ) : ‖x - (f i).1‖ = R⁻¹ * ‖R * x - y i‖ := by
      rw [← Real.norm_of_nonneg hR1.le, ← norm_real, ← norm_mul, mul_sub, ofReal_inv,
        inv_mul_cancel_left₀ hR0, ← ofReal_inv]
    have h1 (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖R * x‖ ≤ R := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hR.1.le]
      exact mul_le_of_le_one_right hR.1.le hx
    have h2 := hC.eq_sum (fun ζ => G (c, R * ζ)) (Finset.univ.image f) (hG.comp
      (contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff) ?_ ?_ fun x hx h => ?_
    · have h3 := hw c 0 R hR.1.le subset_rfl fun x hx => not_lt.1 fun h => ?_
      · simp only [zero_add] at h3
        rw [h2, Finset.sum_image hf.injOn] at h3
        have h4 (i : ι) : (fun ζ : ℂ => G (c, R * ((f i).1 + (f i).2 * ζ))) =
            fun ζ => G (c, y i + s * ζ) := by
          funext ζ
          simp only [f]
          push_cast
          field_simp
        simpa only [h4] using h3
      · rw [sub_zero] at hx
        obtain ⟨i, hi⟩ := hZ x hx.le h
        linarith [hy i, norm_le_norm_add_norm_sub' x (y i)]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      refine fun i => ⟨mul_pos hR1 hs, closedBall_subset_ball' ?_⟩
      rw [dist_zero_right, ← norm_neg, ← zero_sub, hd, mul_zero, zero_sub, norm_neg, ← mul_add,
        inv_mul_lt_iff₀ hR.1, mul_one, add_comm]
      exact hy i
    · rw [Finset.coe_image, Finset.coe_univ, image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      refine closedBall_disjoint_closedBall ?_
      have h2 : R * (f i).1 = y i := by simp [f, hR0]
      rw [dist_eq_norm, hd, h2, ← mul_add, ← two_mul]
      exact mul_lt_mul_of_pos_left (hsep fun h => hij (h ▸ rfl)) hR1
    · obtain ⟨i, hi⟩ := hZ _ (h1 x hx) ((hmem c _ (h1 x hx)).1 h)
      refine ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [mem_ball, dist_eq_norm, hd]
      exact mul_lt_mul_of_pos_left hi hR1

open Classical in
/-- **The zeros near sheets**, from winding numbers at one point of each sheet. -/
theorem hasRootsNear_tubeSection {z : ℝ → MonopoleFloer.Field Y}
    (hz : MonopoleFloer.IsSmoothFamily z) {N : ℕ} {B : Fin N → ℂ → ℂ} {Ω : Set ℂ} (hΩ : Convex ℝ Ω)
    (hB : ∀ i, ∀ c ∈ Ω, ContDiffAt ℝ ∞ (B i) c) {R ε : ℝ} (hR : R < T.radius) (hε : 0 < ε)
    (hBR : ∀ i, ∀ c ∈ Ω, ‖B i c‖ + ε ≤ R)
    (hsep : ∀ i j, (∀ c ∈ Ω, B i c = B j c) ∨ ∀ c ∈ Ω, 4 * ε ≤ ‖B i c - B j c‖)
    (hZ : ∀ c ∈ Ω, ∀ x, ‖x‖ ≤ R → ‖tubeSection he u T ν z (c, x)‖ ^ 2 < 3 / 4 →
      ∃ i, ‖x - B i c‖ < ε)
    (h₀ : ∀ i, ∃ c ∈ Ω, HasWinding (fun t => tubeSection he u T ν z
      (c, B i c + ε * exp (2 * Real.pi * t * I))) 1 ({j | B j c = B i c} : Finset (Fin N)).card) :
    ∀ c ∈ Ω, HasRootsNear (fun x => tubeSection he u T ν z (c, x)) R ε (B · c) := by
  obtain hR0 | hR0 := le_or_gt R 0
  · intro c hc
    rw [HasRootsNear, ball_eq_empty.2 hR0]
    exact ⟨by simp, fun y s hs h => absurd (h (mem_closedBall_self hs.le)) (notMem_empty y)⟩
  obtain ⟨C, G, hC, hG, hmem, hw⟩ := exists_isDiscCount_tubeSection hdir hn hT (ν := ν) hz hR0 hR
  refine fun c hc => ⟨fun x hx h => ?_, fun y s hs hys hy => ?_⟩
  · obtain ⟨i, hi⟩ := hZ c hc x (mem_ball_zero_iff.1 hx).le (by
      beta_reduce at h
      rw [h]
      norm_num)
    exact ⟨i, hi.le⟩
  · have h1 := hC.eq_card hG hΩ hB hε hBR hsep (fun b hb x hx h => hZ b hb x hx ((hmem b x hx).1 h))
      (fun i => ?_) hc hs (hys.trans ball_subset_closedBall) hy
    · rw [← h1]
      refine hw c y s hs.le (hys.trans ball_subset_closedBall) fun x hx => not_lt.1 fun h => ?_
      obtain ⟨i, hi⟩ := hZ c hc x (mem_ball_zero_iff.1 (hys (mem_closedBall.2
        ((dist_eq_norm x y).trans_le hx.le)))).le h
      have h2 := abs_norm_sub_norm_le (B i c - y) (x - y)
      rw [sub_sub_sub_cancel_right, hx, norm_sub_rev _ x] at h2
      exact (hy i).not_ge (h2.trans hi.le)
    · obtain ⟨b, hb, h⟩ := h₀ i
      refine ⟨b, hb, HasWinding.unique (hw b _ ε hε.le (closedBall_subset_closedBall' ?_)
        fun x hx => not_lt.1 fun h => ?_) h⟩
      · rw [dist_zero_right, add_comm]
        exact hBR i b hb
      · obtain ⟨j, hj⟩ := hZ b hb x
          (by linarith [hBR i b hb, norm_le_norm_add_norm_sub' x (B i b)]) h
        obtain h1 | h1 := hsep i j
        · exact (h1 b hb ▸ hx).not_lt hj
        · have h2 := norm_sub_le (x - B j b) (x - B i b)
          rw [sub_sub_sub_cancel_left] at h2
          linarith [h1 b hb]

end SeibergWitten.VortexPosition
